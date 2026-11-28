module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_5_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram342_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram382_run0 : Option (Grid 11) := box36653_5_gram382_run0Rows.map Grid.ofRows
private theorem box36653_5_gram382_run0_eq : (box36653_5_gram342_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram382_run0 := by decide +kernel

private theorem box36653_5_gram382_run : box36653_5_gram342_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram382_run0 :=
  box36653_5_gram382_run0_eq

private def box36653_5_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram382_run0 0 0 0 8 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram382_left : Option (Grid 11) := box36653_5_gram382_leftRows.map Grid.ofRows
private theorem box36653_5_gram382_left_eq : splitChild? row36653Orientation.signs box36653_5_gram382_run0 0 0 0 8 (145725307807677) false = box36653_5_gram382_left := by decide +kernel

private def box36653_5_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram382_run0 0 0 0 8 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram382_right : Option (Grid 11) := box36653_5_gram382_rightRows.map Grid.ofRows
private theorem box36653_5_gram382_right_eq : splitChild? row36653Orientation.signs box36653_5_gram382_run0 0 0 0 8 (145725307807677) true = box36653_5_gram382_right := by decide +kernel

private theorem box36653_5_gram383_run : box36653_5_gram382_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram382_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram382_left

private def box36653_5_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram382_left 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram383_left : Option (Grid 11) := box36653_5_gram383_leftRows.map Grid.ofRows
private theorem box36653_5_gram383_left_eq : splitChild? row36653Orientation.signs box36653_5_gram382_left 0 0 5 8 (-43582074770383) false = box36653_5_gram383_left := by decide +kernel

private def box36653_5_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram382_left 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram383_right : Option (Grid 11) := box36653_5_gram383_rightRows.map Grid.ofRows
private theorem box36653_5_gram383_right_eq : splitChild? row36653Orientation.signs box36653_5_gram382_left 0 0 5 8 (-43582074770383) true = box36653_5_gram383_right := by decide +kernel

private theorem box36653_5_gram384_run : box36653_5_gram383_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram383_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram383_left

private def box36653_5_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram383_left 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram384_left : Option (Grid 11) := box36653_5_gram384_leftRows.map Grid.ofRows
private theorem box36653_5_gram384_left_eq : splitChild? row36653Orientation.signs box36653_5_gram383_left 0 0 0 5 (171261116067000) false = box36653_5_gram384_left := by decide +kernel

private def box36653_5_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram383_left 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram384_right : Option (Grid 11) := box36653_5_gram384_rightRows.map Grid.ofRows
private theorem box36653_5_gram384_right_eq : splitChild? row36653Orientation.signs box36653_5_gram383_left 0 0 0 5 (171261116067000) true = box36653_5_gram384_right := by decide +kernel

private def box36653_5_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram384_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram385_run0 : Option (Grid 11) := box36653_5_gram385_run0Rows.map Grid.ofRows
private theorem box36653_5_gram385_run0_eq : (box36653_5_gram384_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram385_run0 := by decide +kernel

private theorem box36653_5_gram385_run : box36653_5_gram384_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram385_run0 :=
  box36653_5_gram385_run0_eq

private def box36653_5_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram385_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram385_left : Option (Grid 11) := box36653_5_gram385_leftRows.map Grid.ofRows
private theorem box36653_5_gram385_left_eq : splitChild? row36653Orientation.signs box36653_5_gram385_run0 0 0 0 8 (120189499548353) false = box36653_5_gram385_left := by decide +kernel

private def box36653_5_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram385_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram385_right : Option (Grid 11) := box36653_5_gram385_rightRows.map Grid.ofRows
private theorem box36653_5_gram385_right_eq : splitChild? row36653Orientation.signs box36653_5_gram385_run0 0 0 0 8 (120189499548353) true = box36653_5_gram385_right := by decide +kernel

private theorem box36653_5_gram386_run : box36653_5_gram385_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram385_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram385_left

private def box36653_5_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram385_left 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram386_left : Option (Grid 11) := box36653_5_gram386_leftRows.map Grid.ofRows
private theorem box36653_5_gram386_left_eq : splitChild? row36653Orientation.signs box36653_5_gram385_left 0 0 5 8 (-69117883029707) false = box36653_5_gram386_left := by decide +kernel

private def box36653_5_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram385_left 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram386_right : Option (Grid 11) := box36653_5_gram386_rightRows.map Grid.ofRows
private theorem box36653_5_gram386_right_eq : splitChild? row36653Orientation.signs box36653_5_gram385_left 0 0 5 8 (-69117883029707) true = box36653_5_gram386_right := by decide +kernel

private def box36653_5_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram386_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram387_run0 : Option (Grid 11) := box36653_5_gram387_run0Rows.map Grid.ofRows
private theorem box36653_5_gram387_run0_eq : (box36653_5_gram386_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram387_run0 := by decide +kernel

private theorem box36653_5_gram387_run : box36653_5_gram386_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram387_run0 :=
  box36653_5_gram387_run0_eq

private def box36653_5_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram387_run0 0 0 0 5 (158493211937338) false).map Grid.toRows)
private def box36653_5_gram387_left : Option (Grid 11) := box36653_5_gram387_leftRows.map Grid.ofRows
private theorem box36653_5_gram387_left_eq : splitChild? row36653Orientation.signs box36653_5_gram387_run0 0 0 0 5 (158493211937338) false = box36653_5_gram387_left := by decide +kernel

private def box36653_5_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram387_run0 0 0 0 5 (158493211937338) true).map Grid.toRows)
private def box36653_5_gram387_right : Option (Grid 11) := box36653_5_gram387_rightRows.map Grid.ofRows
private theorem box36653_5_gram387_right_eq : splitChild? row36653Orientation.signs box36653_5_gram387_run0 0 0 0 5 (158493211937338) true = box36653_5_gram387_right := by decide +kernel

private def box36653_5_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram387_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250))).map Grid.toRows)
private def box36653_5_gram388_run0 : Option (Grid 11) := box36653_5_gram388_run0Rows.map Grid.ofRows
private theorem box36653_5_gram388_run0_eq : (box36653_5_gram387_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250)) = box36653_5_gram388_run0 := by decide +kernel

private theorem box36653_5_gram388_run : box36653_5_gram387_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250) = box36653_5_gram388_run0 :=
  box36653_5_gram388_run0_eq

def box36653_5_gram388 : Tree 11 := .close 8 0xa083a340a085a0524380a28540518250
private theorem box36653_5_gram388_checked : box36653_5_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram387_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram388_run (by decide +kernel)

private def box36653_5_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram387_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405153104210318081502150))).map Grid.toRows)
private def box36653_5_gram389_run0 : Option (Grid 11) := box36653_5_gram389_run0Rows.map Grid.ofRows
private theorem box36653_5_gram389_run0_eq : (box36653_5_gram387_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405153104210318081502150)) = box36653_5_gram389_run0 := by decide +kernel

private def box36653_5_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram389_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram389_run8 : Option (Grid 11) := box36653_5_gram389_run8Rows.map Grid.ofRows
private theorem box36653_5_gram389_run8_eq : (box36653_5_gram389_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram389_run8 := by decide +kernel

private theorem box36653_5_gram389_run : box36653_5_gram387_right.bind (run row36653Orientation.signs 9 0x53a8a3844380405153104210318081502150) = box36653_5_gram389_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844380405153104210318081502150 box36653_5_gram389_run0_eq (box36653_5_gram389_run8_eq)

private def box36653_5_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram389_run8 0 0 0 8 (107421595418691) false).map Grid.toRows)
private def box36653_5_gram389_left : Option (Grid 11) := box36653_5_gram389_leftRows.map Grid.ofRows
private theorem box36653_5_gram389_left_eq : splitChild? row36653Orientation.signs box36653_5_gram389_run8 0 0 0 8 (107421595418691) false = box36653_5_gram389_left := by decide +kernel

private def box36653_5_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram389_run8 0 0 0 8 (107421595418691) true).map Grid.toRows)
private def box36653_5_gram389_right : Option (Grid 11) := box36653_5_gram389_rightRows.map Grid.ofRows
private theorem box36653_5_gram389_right_eq : splitChild? row36653Orientation.signs box36653_5_gram389_run8 0 0 0 8 (107421595418691) true = box36653_5_gram389_right := by decide +kernel

private def box36653_5_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram389_left.bind (run row36653Orientation.signs 8 0x4251543143214380321053a84286a384546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_5_gram390_run0 : Option (Grid 11) := box36653_5_gram390_run0Rows.map Grid.ofRows
private theorem box36653_5_gram390_run0_eq : (box36653_5_gram389_left.bind (run row36653Orientation.signs 8 0x4251543143214380321053a84286a384546364536582408153804380318082508150)) = box36653_5_gram390_run0 := by decide +kernel

private def box36653_5_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram390_run0.bind (run row36653Orientation.signs 8 0x4251543143214380321053a84286a3845463))).map Grid.toRows)
private def box36653_5_gram390_run8 : Option (Grid 11) := box36653_5_gram390_run8Rows.map Grid.ofRows
private theorem box36653_5_gram390_run8_eq : (box36653_5_gram390_run0.bind (run row36653Orientation.signs 8 0x4251543143214380321053a84286a3845463)) = box36653_5_gram390_run8 := by decide +kernel

private def box36653_5_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram390_run8.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_5_gram390_run16 : Option (Grid 11) := box36653_5_gram390_run16Rows.map Grid.ofRows
private theorem box36653_5_gram390_run16_eq : (box36653_5_gram390_run8.bind (run row36653Orientation.signs 1 0x4251)) = box36653_5_gram390_run16 := by decide +kernel

private theorem box36653_5_gram390_run : box36653_5_gram389_left.bind (run row36653Orientation.signs 17 0x4251543143214380321053a84286a384546364536582408153804380318082508150) = box36653_5_gram390_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x4251543143214380321053a84286a384546364536582408153804380318082508150 box36653_5_gram390_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x4251543143214380321053a84286a3845463 box36653_5_gram390_run8_eq (box36653_5_gram390_run16_eq))

def box36653_5_gram390 : Tree 11 := .close 17 0x4251543143214380321053a84286a384546364536582408153804380318082508150
private theorem box36653_5_gram390_checked : box36653_5_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram389_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram390_run (by decide +kernel)

private def box36653_5_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram389_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315480538031808150))).map Grid.toRows)
private def box36653_5_gram391_run0 : Option (Grid 11) := box36653_5_gram391_run0Rows.map Grid.ofRows
private theorem box36653_5_gram391_run0_eq : (box36653_5_gram389_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315480538031808150)) = box36653_5_gram391_run0 := by decide +kernel

private theorem box36653_5_gram391_run : box36653_5_gram389_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315480538031808150) = box36653_5_gram391_run0 :=
  box36653_5_gram391_run0_eq

def box36653_5_gram391 : Tree 11 := .close 8 0x853053a8a35454315480538031808150
private theorem box36653_5_gram391_checked : box36653_5_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram389_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram391_run (by decide +kernel)

def box36653_5_gram389 : Tree 11 := .split 9 0x53a8a3844380405153104210318081502150 0 8 (107421595418691) box36653_5_gram390 box36653_5_gram391
private theorem box36653_5_gram389_checked : box36653_5_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram387_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram389_run box36653_5_gram389_left_eq box36653_5_gram389_right_eq box36653_5_gram390_checked box36653_5_gram391_checked

def box36653_5_gram387 : Tree 11 := .split 1 0xa083 0 5 (158493211937338) box36653_5_gram388 box36653_5_gram389
private theorem box36653_5_gram387_checked : box36653_5_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram386_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram387_run box36653_5_gram387_left_eq box36653_5_gram387_right_eq box36653_5_gram388_checked box36653_5_gram389_checked

private def box36653_5_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram386_right.bind (run row36653Orientation.signs 4 0xa083a38443804051))).map Grid.toRows)
private def box36653_5_gram392_run0 : Option (Grid 11) := box36653_5_gram392_run0Rows.map Grid.ofRows
private theorem box36653_5_gram392_run0_eq : (box36653_5_gram386_right.bind (run row36653Orientation.signs 4 0xa083a38443804051)) = box36653_5_gram392_run0 := by decide +kernel

private theorem box36653_5_gram392_run : box36653_5_gram386_right.bind (run row36653Orientation.signs 4 0xa083a38443804051) = box36653_5_gram392_run0 :=
  box36653_5_gram392_run0_eq

private def box36653_5_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram392_run0 0 0 5 8 (-56349978900045) false).map Grid.toRows)
private def box36653_5_gram392_left : Option (Grid 11) := box36653_5_gram392_leftRows.map Grid.ofRows
private theorem box36653_5_gram392_left_eq : splitChild? row36653Orientation.signs box36653_5_gram392_run0 0 0 5 8 (-56349978900045) false = box36653_5_gram392_left := by decide +kernel

private def box36653_5_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram392_run0 0 0 5 8 (-56349978900045) true).map Grid.toRows)
private def box36653_5_gram392_right : Option (Grid 11) := box36653_5_gram392_rightRows.map Grid.ofRows
private theorem box36653_5_gram392_right_eq : splitChild? row36653Orientation.signs box36653_5_gram392_run0 0 0 5 8 (-56349978900045) true = box36653_5_gram392_right := by decide +kernel

private def box36653_5_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram392_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_5_gram393_run0 : Option (Grid 11) := box36653_5_gram393_run0Rows.map Grid.ofRows
private theorem box36653_5_gram393_run0_eq : (box36653_5_gram392_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_5_gram393_run0 := by decide +kernel

private theorem box36653_5_gram393_run : box36653_5_gram392_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_5_gram393_run0 :=
  box36653_5_gram393_run0_eq

def box36653_5_gram393 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_5_gram393_checked : box36653_5_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram392_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram393_run (by decide +kernel)

private def box36653_5_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram392_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_5_gram394_run0 : Option (Grid 11) := box36653_5_gram394_run0Rows.map Grid.ofRows
private theorem box36653_5_gram394_run0_eq : (box36653_5_gram392_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_5_gram394_run0 := by decide +kernel

private theorem box36653_5_gram394_run : box36653_5_gram392_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_5_gram394_run0 :=
  box36653_5_gram394_run0_eq

def box36653_5_gram394 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_5_gram394_checked : box36653_5_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram392_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram394_run (by decide +kernel)

def box36653_5_gram392 : Tree 11 := .split 4 0xa083a38443804051 5 8 (-56349978900045) box36653_5_gram393 box36653_5_gram394
private theorem box36653_5_gram392_checked : box36653_5_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram386_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram392_run box36653_5_gram392_left_eq box36653_5_gram392_right_eq box36653_5_gram393_checked box36653_5_gram394_checked

def box36653_5_gram386 : Tree 11 := .split 0 0x0 5 8 (-69117883029707) box36653_5_gram387 box36653_5_gram392
private theorem box36653_5_gram386_checked : box36653_5_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram385_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram386_run box36653_5_gram386_left_eq box36653_5_gram386_right_eq box36653_5_gram387_checked box36653_5_gram392_checked

private def box36653_5_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram385_right.bind (run row36653Orientation.signs 8 0xa384a6434380405154104051541040515320321040833180))).map Grid.toRows)
private def box36653_5_gram395_run0 : Option (Grid 11) := box36653_5_gram395_run0Rows.map Grid.ofRows
private theorem box36653_5_gram395_run0_eq : (box36653_5_gram385_right.bind (run row36653Orientation.signs 8 0xa384a6434380405154104051541040515320321040833180)) = box36653_5_gram395_run0 := by decide +kernel

private def box36653_5_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram395_run0.bind (run row36653Orientation.signs 4 0xa384a64343804051))).map Grid.toRows)
private def box36653_5_gram395_run8 : Option (Grid 11) := box36653_5_gram395_run8Rows.map Grid.ofRows
private theorem box36653_5_gram395_run8_eq : (box36653_5_gram395_run0.bind (run row36653Orientation.signs 4 0xa384a64343804051)) = box36653_5_gram395_run8 := by decide +kernel

private theorem box36653_5_gram395_run : box36653_5_gram385_right.bind (run row36653Orientation.signs 12 0xa384a6434380405154104051541040515320321040833180) = box36653_5_gram395_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa384a6434380405154104051541040515320321040833180 box36653_5_gram395_run0_eq (box36653_5_gram395_run8_eq)

private def box36653_5_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram395_run8 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram395_left : Option (Grid 11) := box36653_5_gram395_leftRows.map Grid.ofRows
private theorem box36653_5_gram395_left_eq : splitChild? row36653Orientation.signs box36653_5_gram395_run8 0 0 5 8 (-69117883029707) false = box36653_5_gram395_left := by decide +kernel

private def box36653_5_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram395_run8 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram395_right : Option (Grid 11) := box36653_5_gram395_rightRows.map Grid.ofRows
private theorem box36653_5_gram395_right_eq : splitChild? row36653Orientation.signs box36653_5_gram395_run8 0 0 5 8 (-69117883029707) true = box36653_5_gram395_right := by decide +kernel

private def box36653_5_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram395_left.bind (run row36653Orientation.signs 8 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a35454634063a64365436052438053606520541053a8a354406360524051543165a853a8))).map Grid.toRows)
private def box36653_5_gram396_run0 : Option (Grid 11) := box36653_5_gram396_run0Rows.map Grid.ofRows
private theorem box36653_5_gram396_run0_eq : (box36653_5_gram395_left.bind (run row36653Orientation.signs 8 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a35454634063a64365436052438053606520541053a8a354406360524051543165a853a8)) = box36653_5_gram396_run0 := by decide +kernel

private def box36653_5_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram396_run0.bind (run row36653Orientation.signs 8 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a35454634063a643654360524380536065205410))).map Grid.toRows)
private def box36653_5_gram396_run8 : Option (Grid 11) := box36653_5_gram396_run8Rows.map Grid.ofRows
private theorem box36653_5_gram396_run8_eq : (box36653_5_gram396_run0.bind (run row36653Orientation.signs 8 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a35454634063a643654360524380536065205410)) = box36653_5_gram396_run8 := by decide +kernel

private def box36653_5_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram396_run8.bind (run row36653Orientation.signs 8 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a3545463))).map Grid.toRows)
private def box36653_5_gram396_run16 : Option (Grid 11) := box36653_5_gram396_run16Rows.map Grid.ofRows
private theorem box36653_5_gram396_run16_eq : (box36653_5_gram396_run8.bind (run row36653Orientation.signs 8 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a3545463)) = box36653_5_gram396_run16 := by decide +kernel

private def box36653_5_gram396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram396_run16.bind (run row36653Orientation.signs 8 0x105454634063605265323251405154314380536032603150))).map Grid.toRows)
private def box36653_5_gram396_run24 : Option (Grid 11) := box36653_5_gram396_run24Rows.map Grid.ofRows
private theorem box36653_5_gram396_run24_eq : (box36653_5_gram396_run16.bind (run row36653Orientation.signs 8 0x105454634063605265323251405154314380536032603150)) = box36653_5_gram396_run24 := by decide +kernel

private def box36653_5_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram396_run24.bind (run row36653Orientation.signs 4 0x1054546340636052))).map Grid.toRows)
private def box36653_5_gram396_run32 : Option (Grid 11) := box36653_5_gram396_run32Rows.map Grid.ofRows
private theorem box36653_5_gram396_run32_eq : (box36653_5_gram396_run24.bind (run row36653Orientation.signs 4 0x1054546340636052)) = box36653_5_gram396_run32 := by decide +kernel

private theorem box36653_5_gram396_run : box36653_5_gram395_left.bind (run row36653Orientation.signs 36 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a35454634063a64365436052438053606520541053a8a354406360524051543165a853a8) = box36653_5_gram396_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a35454634063a64365436052438053606520541053a8a354406360524051543165a853a8 box36653_5_gram396_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a35454634063a643654360524380536065205410 box36653_5_gram396_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a3545463 box36653_5_gram396_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x105454634063605265323251405154314380536032603150 box36653_5_gram396_run24_eq (box36653_5_gram396_run32_eq))))

def box36653_5_gram396 : Tree 11 := .close 36 0x1054546340636052653232514051543143805360326031506530652063a853a8a685a385a35454634063a64365436052438053606520541053a8a354406360524051543165a853a8
private theorem box36653_5_gram396_checked : box36653_5_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram395_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram396_run (by decide +kernel)

private def box36653_5_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram395_right.bind (run row36653Orientation.signs 8 0x20a5a285a08582656584a054a08350836453543182503150853053a8a3854385a354543153a85380))).map Grid.toRows)
private def box36653_5_gram397_run0 : Option (Grid 11) := box36653_5_gram397_run0Rows.map Grid.ofRows
private theorem box36653_5_gram397_run0_eq : (box36653_5_gram395_right.bind (run row36653Orientation.signs 8 0x20a5a285a08582656584a054a08350836453543182503150853053a8a3854385a354543153a85380)) = box36653_5_gram397_run0 := by decide +kernel

private def box36653_5_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram397_run0.bind (run row36653Orientation.signs 8 0x20a5a285a08582656584a054a08350836453543182503150))).map Grid.toRows)
private def box36653_5_gram397_run8 : Option (Grid 11) := box36653_5_gram397_run8Rows.map Grid.ofRows
private theorem box36653_5_gram397_run8_eq : (box36653_5_gram397_run0.bind (run row36653Orientation.signs 8 0x20a5a285a08582656584a054a08350836453543182503150)) = box36653_5_gram397_run8 := by decide +kernel

private def box36653_5_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram397_run8.bind (run row36653Orientation.signs 4 0x20a5a285a0858265))).map Grid.toRows)
private def box36653_5_gram397_run16 : Option (Grid 11) := box36653_5_gram397_run16Rows.map Grid.ofRows
private theorem box36653_5_gram397_run16_eq : (box36653_5_gram397_run8.bind (run row36653Orientation.signs 4 0x20a5a285a0858265)) = box36653_5_gram397_run16 := by decide +kernel

private theorem box36653_5_gram397_run : box36653_5_gram395_right.bind (run row36653Orientation.signs 20 0x20a5a285a08582656584a054a08350836453543182503150853053a8a3854385a354543153a85380) = box36653_5_gram397_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x20a5a285a08582656584a054a08350836453543182503150853053a8a3854385a354543153a85380 box36653_5_gram397_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x20a5a285a08582656584a054a08350836453543182503150 box36653_5_gram397_run8_eq (box36653_5_gram397_run16_eq))

def box36653_5_gram397 : Tree 11 := .close 20 0x20a5a285a08582656584a054a08350836453543182503150853053a8a3854385a354543153a85380
private theorem box36653_5_gram397_checked : box36653_5_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram395_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram397_run (by decide +kernel)

def box36653_5_gram395 : Tree 11 := .split 12 0xa384a6434380405154104051541040515320321040833180 5 8 (-69117883029707) box36653_5_gram396 box36653_5_gram397
private theorem box36653_5_gram395_checked : box36653_5_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram385_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram395_run box36653_5_gram395_left_eq box36653_5_gram395_right_eq box36653_5_gram396_checked box36653_5_gram397_checked

def box36653_5_gram385 : Tree 11 := .split 1 0x2150 0 8 (120189499548353) box36653_5_gram386 box36653_5_gram395
private theorem box36653_5_gram385_checked : box36653_5_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram384_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram385_run box36653_5_gram385_left_eq box36653_5_gram385_right_eq box36653_5_gram386_checked box36653_5_gram395_checked

private def box36653_5_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram384_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram398_run0 : Option (Grid 11) := box36653_5_gram398_run0Rows.map Grid.ofRows
private theorem box36653_5_gram398_run0_eq : (box36653_5_gram384_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram398_run0 := by decide +kernel

private theorem box36653_5_gram398_run : box36653_5_gram384_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram398_run0 :=
  box36653_5_gram398_run0_eq

private def box36653_5_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram398_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram398_left : Option (Grid 11) := box36653_5_gram398_leftRows.map Grid.ofRows
private theorem box36653_5_gram398_left_eq : splitChild? row36653Orientation.signs box36653_5_gram398_run0 0 0 0 8 (120189499548353) false = box36653_5_gram398_left := by decide +kernel

private def box36653_5_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram398_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram398_right : Option (Grid 11) := box36653_5_gram398_rightRows.map Grid.ofRows
private theorem box36653_5_gram398_right_eq : splitChild? row36653Orientation.signs box36653_5_gram398_run0 0 0 0 8 (120189499548353) true = box36653_5_gram398_right := by decide +kernel

private theorem box36653_5_gram399_run : box36653_5_gram398_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram398_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram398_left

private def box36653_5_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram398_left 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram399_left : Option (Grid 11) := box36653_5_gram399_leftRows.map Grid.ofRows
private theorem box36653_5_gram399_left_eq : splitChild? row36653Orientation.signs box36653_5_gram398_left 0 0 5 8 (-69117883029707) false = box36653_5_gram399_left := by decide +kernel

private def box36653_5_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram398_left 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram399_right : Option (Grid 11) := box36653_5_gram399_rightRows.map Grid.ofRows
private theorem box36653_5_gram399_right_eq : splitChild? row36653Orientation.signs box36653_5_gram398_left 0 0 5 8 (-69117883029707) true = box36653_5_gram399_right := by decide +kernel

private theorem box36653_5_gram400_run : box36653_5_gram399_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram399_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram399_left

private def box36653_5_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram399_left 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram400_left : Option (Grid 11) := box36653_5_gram400_leftRows.map Grid.ofRows
private theorem box36653_5_gram400_left_eq : splitChild? row36653Orientation.signs box36653_5_gram399_left 0 0 0 5 (184029020196662) false = box36653_5_gram400_left := by decide +kernel

private def box36653_5_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram399_left 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram400_right : Option (Grid 11) := box36653_5_gram400_rightRows.map Grid.ofRows
private theorem box36653_5_gram400_right_eq : splitChild? row36653Orientation.signs box36653_5_gram399_left 0 0 0 5 (184029020196662) true = box36653_5_gram400_right := by decide +kernel

private def box36653_5_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram400_left.bind (run row36653Orientation.signs 8 0x53206120405161846483603254a1438042103210a1854051318081502150))).map Grid.toRows)
private def box36653_5_gram401_run0 : Option (Grid 11) := box36653_5_gram401_run0Rows.map Grid.ofRows
private theorem box36653_5_gram401_run0_eq : (box36653_5_gram400_left.bind (run row36653Orientation.signs 8 0x53206120405161846483603254a1438042103210a1854051318081502150)) = box36653_5_gram401_run0 := by decide +kernel

private def box36653_5_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram401_run0.bind (run row36653Orientation.signs 7 0x53206120405161846483603254a1))).map Grid.toRows)
private def box36653_5_gram401_run8 : Option (Grid 11) := box36653_5_gram401_run8Rows.map Grid.ofRows
private theorem box36653_5_gram401_run8_eq : (box36653_5_gram401_run0.bind (run row36653Orientation.signs 7 0x53206120405161846483603254a1)) = box36653_5_gram401_run8 := by decide +kernel

private theorem box36653_5_gram401_run : box36653_5_gram400_left.bind (run row36653Orientation.signs 15 0x53206120405161846483603254a1438042103210a1854051318081502150) = box36653_5_gram401_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53206120405161846483603254a1438042103210a1854051318081502150 box36653_5_gram401_run0_eq (box36653_5_gram401_run8_eq)

private def box36653_5_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram401_run8 0 0 0 8 (107421595418691) false).map Grid.toRows)
private def box36653_5_gram401_left : Option (Grid 11) := box36653_5_gram401_leftRows.map Grid.ofRows
private theorem box36653_5_gram401_left_eq : splitChild? row36653Orientation.signs box36653_5_gram401_run8 0 0 0 8 (107421595418691) false = box36653_5_gram401_left := by decide +kernel

private def box36653_5_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram401_run8 0 0 0 8 (107421595418691) true).map Grid.toRows)
private def box36653_5_gram401_right : Option (Grid 11) := box36653_5_gram401_rightRows.map Grid.ofRows
private theorem box36653_5_gram401_right_eq : splitChild? row36653Orientation.signs box36653_5_gram401_run8 0 0 0 8 (107421595418691) true = box36653_5_gram401_right := by decide +kernel

private def box36653_5_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram401_left.bind (run row36653Orientation.signs 8 0x5042403240513241543142314321438053a84286a3844081643153804380318082508150))).map Grid.toRows)
private def box36653_5_gram402_run0 : Option (Grid 11) := box36653_5_gram402_run0Rows.map Grid.ofRows
private theorem box36653_5_gram402_run0_eq : (box36653_5_gram401_left.bind (run row36653Orientation.signs 8 0x5042403240513241543142314321438053a84286a3844081643153804380318082508150)) = box36653_5_gram402_run0 := by decide +kernel

private def box36653_5_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram402_run0.bind (run row36653Orientation.signs 8 0x5042403240513241543142314321438053a84286))).map Grid.toRows)
private def box36653_5_gram402_run8 : Option (Grid 11) := box36653_5_gram402_run8Rows.map Grid.ofRows
private theorem box36653_5_gram402_run8_eq : (box36653_5_gram402_run0.bind (run row36653Orientation.signs 8 0x5042403240513241543142314321438053a84286)) = box36653_5_gram402_run8 := by decide +kernel

private def box36653_5_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram402_run8.bind (run row36653Orientation.signs 2 0x50424032))).map Grid.toRows)
private def box36653_5_gram402_run16 : Option (Grid 11) := box36653_5_gram402_run16Rows.map Grid.ofRows
private theorem box36653_5_gram402_run16_eq : (box36653_5_gram402_run8.bind (run row36653Orientation.signs 2 0x50424032)) = box36653_5_gram402_run16 := by decide +kernel

private theorem box36653_5_gram402_run : box36653_5_gram401_left.bind (run row36653Orientation.signs 18 0x5042403240513241543142314321438053a84286a3844081643153804380318082508150) = box36653_5_gram402_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x5042403240513241543142314321438053a84286a3844081643153804380318082508150 box36653_5_gram402_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5042403240513241543142314321438053a84286 box36653_5_gram402_run8_eq (box36653_5_gram402_run16_eq))

def box36653_5_gram402 : Tree 11 := .close 18 0x5042403240513241543142314321438053a84286a3844081643153804380318082508150
private theorem box36653_5_gram402_checked : box36653_5_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram401_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram402_run (by decide +kernel)

private def box36653_5_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram401_right.bind (run row36653Orientation.signs 8 0x50424251405154214286643154314231548053804380318082508150))).map Grid.toRows)
private def box36653_5_gram403_run0 : Option (Grid 11) := box36653_5_gram403_run0Rows.map Grid.ofRows
private theorem box36653_5_gram403_run0_eq : (box36653_5_gram401_right.bind (run row36653Orientation.signs 8 0x50424251405154214286643154314231548053804380318082508150)) = box36653_5_gram403_run0 := by decide +kernel

private def box36653_5_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram403_run0.bind (run row36653Orientation.signs 6 0x504242514051542142866431))).map Grid.toRows)
private def box36653_5_gram403_run8 : Option (Grid 11) := box36653_5_gram403_run8Rows.map Grid.ofRows
private theorem box36653_5_gram403_run8_eq : (box36653_5_gram403_run0.bind (run row36653Orientation.signs 6 0x504242514051542142866431)) = box36653_5_gram403_run8 := by decide +kernel

private theorem box36653_5_gram403_run : box36653_5_gram401_right.bind (run row36653Orientation.signs 14 0x50424251405154214286643154314231548053804380318082508150) = box36653_5_gram403_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x50424251405154214286643154314231548053804380318082508150 box36653_5_gram403_run0_eq (box36653_5_gram403_run8_eq)

def box36653_5_gram403 : Tree 11 := .close 14 0x50424251405154214286643154314231548053804380318082508150
private theorem box36653_5_gram403_checked : box36653_5_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram401_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram403_run (by decide +kernel)

def box36653_5_gram401 : Tree 11 := .split 15 0x53206120405161846483603254a1438042103210a1854051318081502150 0 8 (107421595418691) box36653_5_gram402 box36653_5_gram403
private theorem box36653_5_gram401_checked : box36653_5_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram400_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram401_run box36653_5_gram401_left_eq box36653_5_gram401_right_eq box36653_5_gram402_checked box36653_5_gram403_checked

private def box36653_5_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram400_right.bind (run row36653Orientation.signs 8 0x53206120312032104051318081502150))).map Grid.toRows)
private def box36653_5_gram404_run0 : Option (Grid 11) := box36653_5_gram404_run0Rows.map Grid.ofRows
private theorem box36653_5_gram404_run0_eq : (box36653_5_gram400_right.bind (run row36653Orientation.signs 8 0x53206120312032104051318081502150)) = box36653_5_gram404_run0 := by decide +kernel

private theorem box36653_5_gram404_run : box36653_5_gram400_right.bind (run row36653Orientation.signs 8 0x53206120312032104051318081502150) = box36653_5_gram404_run0 :=
  box36653_5_gram404_run0_eq

private def box36653_5_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram404_run0 0 0 0 8 (107421595418691) false).map Grid.toRows)
private def box36653_5_gram404_left : Option (Grid 11) := box36653_5_gram404_leftRows.map Grid.ofRows
private theorem box36653_5_gram404_left_eq : splitChild? row36653Orientation.signs box36653_5_gram404_run0 0 0 0 8 (107421595418691) false = box36653_5_gram404_left := by decide +kernel

private def box36653_5_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram404_run0 0 0 0 8 (107421595418691) true).map Grid.toRows)
private def box36653_5_gram404_right : Option (Grid 11) := box36653_5_gram404_rightRows.map Grid.ofRows
private theorem box36653_5_gram404_right_eq : splitChild? row36653Orientation.signs box36653_5_gram404_run0 0 0 0 8 (107421595418691) true = box36653_5_gram404_right := by decide +kernel

private def box36653_5_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram404_left.bind (run row36653Orientation.signs 8 0x408640636453605240516531543153a86184a3546453543154805380438031808150))).map Grid.toRows)
private def box36653_5_gram405_run0 : Option (Grid 11) := box36653_5_gram405_run0Rows.map Grid.ofRows
private theorem box36653_5_gram405_run0_eq : (box36653_5_gram404_left.bind (run row36653Orientation.signs 8 0x408640636453605240516531543153a86184a3546453543154805380438031808150)) = box36653_5_gram405_run0 := by decide +kernel

private def box36653_5_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram405_run0.bind (run row36653Orientation.signs 8 0x408640636453605240516531543153a86184))).map Grid.toRows)
private def box36653_5_gram405_run8 : Option (Grid 11) := box36653_5_gram405_run8Rows.map Grid.ofRows
private theorem box36653_5_gram405_run8_eq : (box36653_5_gram405_run0.bind (run row36653Orientation.signs 8 0x408640636453605240516531543153a86184)) = box36653_5_gram405_run8 := by decide +kernel

private def box36653_5_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram405_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_5_gram405_run16 : Option (Grid 11) := box36653_5_gram405_run16Rows.map Grid.ofRows
private theorem box36653_5_gram405_run16_eq : (box36653_5_gram405_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_5_gram405_run16 := by decide +kernel

private theorem box36653_5_gram405_run : box36653_5_gram404_left.bind (run row36653Orientation.signs 17 0x408640636453605240516531543153a86184a3546453543154805380438031808150) = box36653_5_gram405_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x408640636453605240516531543153a86184a3546453543154805380438031808150 box36653_5_gram405_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x408640636453605240516531543153a86184 box36653_5_gram405_run8_eq (box36653_5_gram405_run16_eq))

def box36653_5_gram405 : Tree 11 := .close 17 0x408640636453605240516531543153a86184a3546453543154805380438031808150
private theorem box36653_5_gram405_checked : box36653_5_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram404_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram405_run (by decide +kernel)

private def box36653_5_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram404_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321053a84085a3546543605240515431658053804380318081508130))).map Grid.toRows)
private def box36653_5_gram406_run0 : Option (Grid 11) := box36653_5_gram406_run0Rows.map Grid.ofRows
private theorem box36653_5_gram406_run0_eq : (box36653_5_gram404_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321053a84085a3546543605240515431658053804380318081508130)) = box36653_5_gram406_run0 := by decide +kernel

private def box36653_5_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram406_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321053a84085a35465436052))).map Grid.toRows)
private def box36653_5_gram406_run8 : Option (Grid 11) := box36653_5_gram406_run8Rows.map Grid.ofRows
private theorem box36653_5_gram406_run8_eq : (box36653_5_gram406_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321053a84085a35465436052)) = box36653_5_gram406_run8 := by decide +kernel

private def box36653_5_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram406_run8.bind (run row36653Orientation.signs 8 0x40866084406364536052405154314380))).map Grid.toRows)
private def box36653_5_gram406_run16 : Option (Grid 11) := box36653_5_gram406_run16Rows.map Grid.ofRows
private theorem box36653_5_gram406_run16_eq : (box36653_5_gram406_run8.bind (run row36653Orientation.signs 8 0x40866084406364536052405154314380)) = box36653_5_gram406_run16 := by decide +kernel

private theorem box36653_5_gram406_run : box36653_5_gram404_right.bind (run row36653Orientation.signs 24 0x4086608440636453605240515431438065205320321053a84085a3546543605240515431658053804380318081508130) = box36653_5_gram406_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x4086608440636453605240515431438065205320321053a84085a3546543605240515431658053804380318081508130 box36653_5_gram406_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4086608440636453605240515431438065205320321053a84085a35465436052 box36653_5_gram406_run8_eq (box36653_5_gram406_run16_eq))

def box36653_5_gram406 : Tree 11 := .close 24 0x4086608440636453605240515431438065205320321053a84085a3546543605240515431658053804380318081508130
private theorem box36653_5_gram406_checked : box36653_5_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram404_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram406_run (by decide +kernel)

def box36653_5_gram404 : Tree 11 := .split 8 0x53206120312032104051318081502150 0 8 (107421595418691) box36653_5_gram405 box36653_5_gram406
private theorem box36653_5_gram404_checked : box36653_5_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram400_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram404_run box36653_5_gram404_left_eq box36653_5_gram404_right_eq box36653_5_gram405_checked box36653_5_gram406_checked

def box36653_5_gram400 : Tree 11 := .split 0 0x0 0 5 (184029020196662) box36653_5_gram401 box36653_5_gram404
private theorem box36653_5_gram400_checked : box36653_5_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram399_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram400_run box36653_5_gram400_left_eq box36653_5_gram400_right_eq box36653_5_gram401_checked box36653_5_gram404_checked

private def box36653_5_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram399_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_5_gram407_run0 : Option (Grid 11) := box36653_5_gram407_run0Rows.map Grid.ofRows
private theorem box36653_5_gram407_run0_eq : (box36653_5_gram399_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_5_gram407_run0 := by decide +kernel

private theorem box36653_5_gram407_run : box36653_5_gram399_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_5_gram407_run0 :=
  box36653_5_gram407_run0_eq

private def box36653_5_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram407_run0 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram407_left : Option (Grid 11) := box36653_5_gram407_leftRows.map Grid.ofRows
private theorem box36653_5_gram407_left_eq : splitChild? row36653Orientation.signs box36653_5_gram407_run0 0 0 0 5 (184029020196662) false = box36653_5_gram407_left := by decide +kernel

private def box36653_5_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram407_run0 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram407_right : Option (Grid 11) := box36653_5_gram407_rightRows.map Grid.ofRows
private theorem box36653_5_gram407_right_eq : splitChild? row36653Orientation.signs box36653_5_gram407_run0 0 0 0 5 (184029020196662) true = box36653_5_gram407_right := by decide +kernel

private def box36653_5_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram407_left.bind (run row36653Orientation.signs 8 0x53a8a38454a143804210a1854081815021505310))).map Grid.toRows)
private def box36653_5_gram408_run0 : Option (Grid 11) := box36653_5_gram408_run0Rows.map Grid.ofRows
private theorem box36653_5_gram408_run0_eq : (box36653_5_gram407_left.bind (run row36653Orientation.signs 8 0x53a8a38454a143804210a1854081815021505310)) = box36653_5_gram408_run0 := by decide +kernel

private def box36653_5_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram408_run0.bind (run row36653Orientation.signs 2 0x53a8a384))).map Grid.toRows)
private def box36653_5_gram408_run8 : Option (Grid 11) := box36653_5_gram408_run8Rows.map Grid.ofRows
private theorem box36653_5_gram408_run8_eq : (box36653_5_gram408_run0.bind (run row36653Orientation.signs 2 0x53a8a384)) = box36653_5_gram408_run8 := by decide +kernel

private theorem box36653_5_gram408_run : box36653_5_gram407_left.bind (run row36653Orientation.signs 10 0x53a8a38454a143804210a1854081815021505310) = box36653_5_gram408_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a38454a143804210a1854081815021505310 box36653_5_gram408_run0_eq (box36653_5_gram408_run8_eq)

private def box36653_5_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram408_run8 0 0 5 8 (-56349978900045) false).map Grid.toRows)
private def box36653_5_gram408_left : Option (Grid 11) := box36653_5_gram408_leftRows.map Grid.ofRows
private theorem box36653_5_gram408_left_eq : splitChild? row36653Orientation.signs box36653_5_gram408_run8 0 0 5 8 (-56349978900045) false = box36653_5_gram408_left := by decide +kernel

private def box36653_5_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram408_run8 0 0 5 8 (-56349978900045) true).map Grid.toRows)
private def box36653_5_gram408_right : Option (Grid 11) := box36653_5_gram408_rightRows.map Grid.ofRows
private theorem box36653_5_gram408_right_eq : splitChild? row36653Orientation.signs box36653_5_gram408_run8 0 0 5 8 (-56349978900045) true = box36653_5_gram408_right := by decide +kernel

private def box36653_5_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram408_left.bind (run row36653Orientation.signs 8 0x21a5a28521a4a184a142814242a18241a4214286a285a185645365824231538031808250))).map Grid.toRows)
private def box36653_5_gram409_run0 : Option (Grid 11) := box36653_5_gram409_run0Rows.map Grid.ofRows
private theorem box36653_5_gram409_run0_eq : (box36653_5_gram408_left.bind (run row36653Orientation.signs 8 0x21a5a28521a4a184a142814242a18241a4214286a285a185645365824231538031808250)) = box36653_5_gram409_run0 := by decide +kernel

private def box36653_5_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram409_run0.bind (run row36653Orientation.signs 8 0x21a5a28521a4a184a142814242a18241a4214286))).map Grid.toRows)
private def box36653_5_gram409_run8 : Option (Grid 11) := box36653_5_gram409_run8Rows.map Grid.ofRows
private theorem box36653_5_gram409_run8_eq : (box36653_5_gram409_run0.bind (run row36653Orientation.signs 8 0x21a5a28521a4a184a142814242a18241a4214286)) = box36653_5_gram409_run8 := by decide +kernel

private def box36653_5_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram409_run8.bind (run row36653Orientation.signs 2 0x21a5a285))).map Grid.toRows)
private def box36653_5_gram409_run16 : Option (Grid 11) := box36653_5_gram409_run16Rows.map Grid.ofRows
private theorem box36653_5_gram409_run16_eq : (box36653_5_gram409_run8.bind (run row36653Orientation.signs 2 0x21a5a285)) = box36653_5_gram409_run16 := by decide +kernel

private theorem box36653_5_gram409_run : box36653_5_gram408_left.bind (run row36653Orientation.signs 18 0x21a5a28521a4a184a142814242a18241a4214286a285a185645365824231538031808250) = box36653_5_gram409_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x21a5a28521a4a184a142814242a18241a4214286a285a185645365824231538031808250 box36653_5_gram409_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x21a5a28521a4a184a142814242a18241a4214286 box36653_5_gram409_run8_eq (box36653_5_gram409_run16_eq))

def box36653_5_gram409 : Tree 11 := .close 18 0x21a5a28521a4a184a142814242a18241a4214286a285a185645365824231538031808250
private theorem box36653_5_gram409_checked : box36653_5_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram408_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram409_run (by decide +kernel)

private def box36653_5_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram408_right.bind (run row36653Orientation.signs 8 0x504254a142a140514231a42154204286a285a1855463645365824081538082508150))).map Grid.toRows)
private def box36653_5_gram410_run0 : Option (Grid 11) := box36653_5_gram410_run0Rows.map Grid.ofRows
private theorem box36653_5_gram410_run0_eq : (box36653_5_gram408_right.bind (run row36653Orientation.signs 8 0x504254a142a140514231a42154204286a285a1855463645365824081538082508150)) = box36653_5_gram410_run0 := by decide +kernel

private def box36653_5_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram410_run0.bind (run row36653Orientation.signs 8 0x504254a142a140514231a42154204286a285))).map Grid.toRows)
private def box36653_5_gram410_run8 : Option (Grid 11) := box36653_5_gram410_run8Rows.map Grid.ofRows
private theorem box36653_5_gram410_run8_eq : (box36653_5_gram410_run0.bind (run row36653Orientation.signs 8 0x504254a142a140514231a42154204286a285)) = box36653_5_gram410_run8 := by decide +kernel

private def box36653_5_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram410_run8.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_5_gram410_run16 : Option (Grid 11) := box36653_5_gram410_run16Rows.map Grid.ofRows
private theorem box36653_5_gram410_run16_eq : (box36653_5_gram410_run8.bind (run row36653Orientation.signs 1 0x5042)) = box36653_5_gram410_run16 := by decide +kernel

private theorem box36653_5_gram410_run : box36653_5_gram408_right.bind (run row36653Orientation.signs 17 0x504254a142a140514231a42154204286a285a1855463645365824081538082508150) = box36653_5_gram410_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x504254a142a140514231a42154204286a285a1855463645365824081538082508150 box36653_5_gram410_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x504254a142a140514231a42154204286a285 box36653_5_gram410_run8_eq (box36653_5_gram410_run16_eq))

def box36653_5_gram410 : Tree 11 := .close 17 0x504254a142a140514231a42154204286a285a1855463645365824081538082508150
private theorem box36653_5_gram410_checked : box36653_5_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram408_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram410_run (by decide +kernel)

def box36653_5_gram408 : Tree 11 := .split 10 0x53a8a38454a143804210a1854081815021505310 5 8 (-56349978900045) box36653_5_gram409 box36653_5_gram410
private theorem box36653_5_gram408_checked : box36653_5_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram407_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram408_run box36653_5_gram408_left_eq box36653_5_gram408_right_eq box36653_5_gram409_checked box36653_5_gram410_checked

private def box36653_5_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram407_right.bind (run row36653Orientation.signs 7 0x4380405154a1a185815021505310))).map Grid.toRows)
private def box36653_5_gram411_run0 : Option (Grid 11) := box36653_5_gram411_run0Rows.map Grid.ofRows
private theorem box36653_5_gram411_run0_eq : (box36653_5_gram407_right.bind (run row36653Orientation.signs 7 0x4380405154a1a185815021505310)) = box36653_5_gram411_run0 := by decide +kernel

private theorem box36653_5_gram411_run : box36653_5_gram407_right.bind (run row36653Orientation.signs 7 0x4380405154a1a185815021505310) = box36653_5_gram411_run0 :=
  box36653_5_gram411_run0_eq

private def box36653_5_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram411_run0 0 0 5 8 (-56349978900045) false).map Grid.toRows)
private def box36653_5_gram411_left : Option (Grid 11) := box36653_5_gram411_leftRows.map Grid.ofRows
private theorem box36653_5_gram411_left_eq : splitChild? row36653Orientation.signs box36653_5_gram411_run0 0 0 5 8 (-56349978900045) false = box36653_5_gram411_left := by decide +kernel

private def box36653_5_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram411_run0 0 0 5 8 (-56349978900045) true).map Grid.toRows)
private def box36653_5_gram411_right : Option (Grid 11) := box36653_5_gram411_rightRows.map Grid.ofRows
private theorem box36653_5_gram411_right_eq : splitChild? row36653Orientation.signs box36653_5_gram411_run0 0 0 5 8 (-56349978900045) true = box36653_5_gram411_right := by decide +kernel

private def box36653_5_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram411_left.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_5_gram412_run0 : Option (Grid 11) := box36653_5_gram412_run0Rows.map Grid.ofRows
private theorem box36653_5_gram412_run0_eq : (box36653_5_gram411_left.bind (run row36653Orientation.signs 1 0x4210)) = box36653_5_gram412_run0 := by decide +kernel

private theorem box36653_5_gram412_run : box36653_5_gram411_left.bind (run row36653Orientation.signs 1 0x4210) = box36653_5_gram412_run0 :=
  box36653_5_gram412_run0_eq

private def box36653_5_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram412_run0 0 0 0 8 (107421595418691) false).map Grid.toRows)
private def box36653_5_gram412_left : Option (Grid 11) := box36653_5_gram412_leftRows.map Grid.ofRows
private theorem box36653_5_gram412_left_eq : splitChild? row36653Orientation.signs box36653_5_gram412_run0 0 0 0 8 (107421595418691) false = box36653_5_gram412_left := by decide +kernel

private def box36653_5_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram412_run0 0 0 0 8 (107421595418691) true).map Grid.toRows)
private def box36653_5_gram412_right : Option (Grid 11) := box36653_5_gram412_rightRows.map Grid.ofRows
private theorem box36653_5_gram412_right_eq : splitChild? row36653Orientation.signs box36653_5_gram412_run0 0 0 0 8 (107421595418691) true = box36653_5_gram412_right := by decide +kernel

private def box36653_5_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram412_left.bind (run row36653Orientation.signs 8 0x421021a64286a685a285408582656584618454636453654365824081543153804380318082508150))).map Grid.toRows)
private def box36653_5_gram413_run0 : Option (Grid 11) := box36653_5_gram413_run0Rows.map Grid.ofRows
private theorem box36653_5_gram413_run0_eq : (box36653_5_gram412_left.bind (run row36653Orientation.signs 8 0x421021a64286a685a285408582656584618454636453654365824081543153804380318082508150)) = box36653_5_gram413_run0 := by decide +kernel

private def box36653_5_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram413_run0.bind (run row36653Orientation.signs 8 0x421021a64286a685a2854085826565846184546364536543))).map Grid.toRows)
private def box36653_5_gram413_run8 : Option (Grid 11) := box36653_5_gram413_run8Rows.map Grid.ofRows
private theorem box36653_5_gram413_run8_eq : (box36653_5_gram413_run0.bind (run row36653Orientation.signs 8 0x421021a64286a685a2854085826565846184546364536543)) = box36653_5_gram413_run8 := by decide +kernel

private def box36653_5_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram413_run8.bind (run row36653Orientation.signs 4 0x421021a64286a685))).map Grid.toRows)
private def box36653_5_gram413_run16 : Option (Grid 11) := box36653_5_gram413_run16Rows.map Grid.ofRows
private theorem box36653_5_gram413_run16_eq : (box36653_5_gram413_run8.bind (run row36653Orientation.signs 4 0x421021a64286a685)) = box36653_5_gram413_run16 := by decide +kernel

private theorem box36653_5_gram413_run : box36653_5_gram412_left.bind (run row36653Orientation.signs 20 0x421021a64286a685a285408582656584618454636453654365824081543153804380318082508150) = box36653_5_gram413_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x421021a64286a685a285408582656584618454636453654365824081543153804380318082508150 box36653_5_gram413_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x421021a64286a685a2854085826565846184546364536543 box36653_5_gram413_run8_eq (box36653_5_gram413_run16_eq))

def box36653_5_gram413 : Tree 11 := .close 20 0x421021a64286a685a285408582656584618454636453654365824081543153804380318082508150
private theorem box36653_5_gram413_checked : box36653_5_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram412_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram413_run (by decide +kernel)

private def box36653_5_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram412_right.bind (run row36653Orientation.signs 8 0xa4204286a285a085826565845463645365824051543153804380318082508150))).map Grid.toRows)
private def box36653_5_gram414_run0 : Option (Grid 11) := box36653_5_gram414_run0Rows.map Grid.ofRows
private theorem box36653_5_gram414_run0_eq : (box36653_5_gram412_right.bind (run row36653Orientation.signs 8 0xa4204286a285a085826565845463645365824051543153804380318082508150)) = box36653_5_gram414_run0 := by decide +kernel

private def box36653_5_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram414_run0.bind (run row36653Orientation.signs 8 0xa4204286a285a0858265658454636453))).map Grid.toRows)
private def box36653_5_gram414_run8 : Option (Grid 11) := box36653_5_gram414_run8Rows.map Grid.ofRows
private theorem box36653_5_gram414_run8_eq : (box36653_5_gram414_run0.bind (run row36653Orientation.signs 8 0xa4204286a285a0858265658454636453)) = box36653_5_gram414_run8 := by decide +kernel

private theorem box36653_5_gram414_run : box36653_5_gram412_right.bind (run row36653Orientation.signs 16 0xa4204286a285a085826565845463645365824051543153804380318082508150) = box36653_5_gram414_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa4204286a285a085826565845463645365824051543153804380318082508150 box36653_5_gram414_run0_eq (box36653_5_gram414_run8_eq)

def box36653_5_gram414 : Tree 11 := .close 16 0xa4204286a285a085826565845463645365824051543153804380318082508150
private theorem box36653_5_gram414_checked : box36653_5_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram412_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram414_run (by decide +kernel)

def box36653_5_gram412 : Tree 11 := .split 1 0x4210 0 8 (107421595418691) box36653_5_gram413 box36653_5_gram414
private theorem box36653_5_gram412_checked : box36653_5_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram411_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram412_run box36653_5_gram412_left_eq box36653_5_gram412_right_eq box36653_5_gram413_checked box36653_5_gram414_checked

private def box36653_5_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram411_right.bind (run row36653Orientation.signs 8 0xa152a14242a1a241a4214286a2856453658282414231438042104286a1856453658240815380318082508150))).map Grid.toRows)
private def box36653_5_gram415_run0 : Option (Grid 11) := box36653_5_gram415_run0Rows.map Grid.ofRows
private theorem box36653_5_gram415_run0_eq : (box36653_5_gram411_right.bind (run row36653Orientation.signs 8 0xa152a14242a1a241a4214286a2856453658282414231438042104286a1856453658240815380318082508150)) = box36653_5_gram415_run0 := by decide +kernel

private def box36653_5_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram415_run0.bind (run row36653Orientation.signs 8 0xa152a14242a1a241a4214286a2856453658282414231438042104286))).map Grid.toRows)
private def box36653_5_gram415_run8 : Option (Grid 11) := box36653_5_gram415_run8Rows.map Grid.ofRows
private theorem box36653_5_gram415_run8_eq : (box36653_5_gram415_run0.bind (run row36653Orientation.signs 8 0xa152a14242a1a241a4214286a2856453658282414231438042104286)) = box36653_5_gram415_run8 := by decide +kernel

private def box36653_5_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram415_run8.bind (run row36653Orientation.signs 6 0xa152a14242a1a241a4214286))).map Grid.toRows)
private def box36653_5_gram415_run16 : Option (Grid 11) := box36653_5_gram415_run16Rows.map Grid.ofRows
private theorem box36653_5_gram415_run16_eq : (box36653_5_gram415_run8.bind (run row36653Orientation.signs 6 0xa152a14242a1a241a4214286)) = box36653_5_gram415_run16 := by decide +kernel

private theorem box36653_5_gram415_run : box36653_5_gram411_right.bind (run row36653Orientation.signs 22 0xa152a14242a1a241a4214286a2856453658282414231438042104286a1856453658240815380318082508150) = box36653_5_gram415_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa152a14242a1a241a4214286a2856453658282414231438042104286a1856453658240815380318082508150 box36653_5_gram415_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa152a14242a1a241a4214286a2856453658282414231438042104286 box36653_5_gram415_run8_eq (box36653_5_gram415_run16_eq))

def box36653_5_gram415 : Tree 11 := .close 22 0xa152a14242a1a241a4214286a2856453658282414231438042104286a1856453658240815380318082508150
private theorem box36653_5_gram415_checked : box36653_5_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram411_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram415_run (by decide +kernel)

def box36653_5_gram411 : Tree 11 := .split 7 0x4380405154a1a185815021505310 5 8 (-56349978900045) box36653_5_gram412 box36653_5_gram415
private theorem box36653_5_gram411_checked : box36653_5_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram407_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram411_run box36653_5_gram411_left_eq box36653_5_gram411_right_eq box36653_5_gram412_checked box36653_5_gram415_checked

def box36653_5_gram407 : Tree 11 := .split 2 0x31808150 0 5 (184029020196662) box36653_5_gram408 box36653_5_gram411
private theorem box36653_5_gram407_checked : box36653_5_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram399_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram407_run box36653_5_gram407_left_eq box36653_5_gram407_right_eq box36653_5_gram408_checked box36653_5_gram411_checked

def box36653_5_gram399 : Tree 11 := .split 0 0x0 5 8 (-69117883029707) box36653_5_gram400 box36653_5_gram407
private theorem box36653_5_gram399_checked : box36653_5_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram398_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram399_run box36653_5_gram399_left_eq box36653_5_gram399_right_eq box36653_5_gram400_checked box36653_5_gram407_checked

private def box36653_5_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram398_right.bind (run row36653Orientation.signs 8 0x40515431532053a8a38443805410405154104051321040833180))).map Grid.toRows)
private def box36653_5_gram416_run0 : Option (Grid 11) := box36653_5_gram416_run0Rows.map Grid.ofRows
private theorem box36653_5_gram416_run0_eq : (box36653_5_gram398_right.bind (run row36653Orientation.signs 8 0x40515431532053a8a38443805410405154104051321040833180)) = box36653_5_gram416_run0 := by decide +kernel

private def box36653_5_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram416_run0.bind (run row36653Orientation.signs 5 0x40515431532053a8a384))).map Grid.toRows)
private def box36653_5_gram416_run8 : Option (Grid 11) := box36653_5_gram416_run8Rows.map Grid.ofRows
private theorem box36653_5_gram416_run8_eq : (box36653_5_gram416_run0.bind (run row36653Orientation.signs 5 0x40515431532053a8a384)) = box36653_5_gram416_run8 := by decide +kernel

private theorem box36653_5_gram416_run : box36653_5_gram398_right.bind (run row36653Orientation.signs 13 0x40515431532053a8a38443805410405154104051321040833180) = box36653_5_gram416_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x40515431532053a8a38443805410405154104051321040833180 box36653_5_gram416_run0_eq (box36653_5_gram416_run8_eq)

private def box36653_5_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram416_run8 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram416_left : Option (Grid 11) := box36653_5_gram416_leftRows.map Grid.ofRows
private theorem box36653_5_gram416_left_eq : splitChild? row36653Orientation.signs box36653_5_gram416_run8 0 0 5 8 (-69117883029707) false = box36653_5_gram416_left := by decide +kernel

private def box36653_5_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram416_run8 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram416_right : Option (Grid 11) := box36653_5_gram416_rightRows.map Grid.ofRows
private theorem box36653_5_gram416_right_eq : splitChild? row36653Orientation.signs box36653_5_gram416_run8 0 0 5 8 (-69117883029707) true = box36653_5_gram416_right := by decide +kernel

private def box36653_5_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram416_left.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a354406360524051543165205320321065a853a8a64360526580438031808150))).map Grid.toRows)
private def box36653_5_gram417_run0 : Option (Grid 11) := box36653_5_gram417_run0Rows.map Grid.ofRows
private theorem box36653_5_gram417_run0_eq : (box36653_5_gram416_left.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a354406360524051543165205320321065a853a8a64360526580438031808150)) = box36653_5_gram417_run0 := by decide +kernel

private def box36653_5_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram417_run0.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a3544063605240515431652053203210))).map Grid.toRows)
private def box36653_5_gram417_run8 : Option (Grid 11) := box36653_5_gram417_run8Rows.map Grid.ofRows
private theorem box36653_5_gram417_run8_eq : (box36653_5_gram417_run0.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a3544063605240515431652053203210)) = box36653_5_gram417_run8 := by decide +kernel

private def box36653_5_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram417_run8.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8))).map Grid.toRows)
private def box36653_5_gram417_run16 : Option (Grid 11) := box36653_5_gram417_run16Rows.map Grid.ofRows
private theorem box36653_5_gram417_run16_eq : (box36653_5_gram417_run8.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8)) = box36653_5_gram417_run16 := by decide +kernel

private theorem box36653_5_gram417_run : box36653_5_gram416_left.bind (run row36653Orientation.signs 24 0x504154634063605243805360652053a8a354406360524051543165205320321065a853a8a64360526580438031808150) = box36653_5_gram417_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x504154634063605243805360652053a8a354406360524051543165205320321065a853a8a64360526580438031808150 box36653_5_gram417_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x504154634063605243805360652053a8a3544063605240515431652053203210 box36653_5_gram417_run8_eq (box36653_5_gram417_run16_eq))

def box36653_5_gram417 : Tree 11 := .close 24 0x504154634063605243805360652053a8a354406360524051543165205320321065a853a8a64360526580438031808150
private theorem box36653_5_gram417_checked : box36653_5_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram416_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram417_run (by decide +kernel)

private def box36653_5_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram416_right.bind (run row36653Orientation.signs 8 0x504154866485658440636453605254314380652053a8a354406365436052405154314380652053a8a354654360524051543153a8a38465434380))).map Grid.toRows)
private def box36653_5_gram418_run0 : Option (Grid 11) := box36653_5_gram418_run0Rows.map Grid.ofRows
private theorem box36653_5_gram418_run0_eq : (box36653_5_gram416_right.bind (run row36653Orientation.signs 8 0x504154866485658440636453605254314380652053a8a354406365436052405154314380652053a8a354654360524051543153a8a38465434380)) = box36653_5_gram418_run0 := by decide +kernel

private def box36653_5_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram418_run0.bind (run row36653Orientation.signs 8 0x504154866485658440636453605254314380652053a8a354406365436052405154314380652053a8a354))).map Grid.toRows)
private def box36653_5_gram418_run8 : Option (Grid 11) := box36653_5_gram418_run8Rows.map Grid.ofRows
private theorem box36653_5_gram418_run8_eq : (box36653_5_gram418_run0.bind (run row36653Orientation.signs 8 0x504154866485658440636453605254314380652053a8a354406365436052405154314380652053a8a354)) = box36653_5_gram418_run8 := by decide +kernel

private def box36653_5_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram418_run8.bind (run row36653Orientation.signs 8 0x504154866485658440636453605254314380652053a8a3544063))).map Grid.toRows)
private def box36653_5_gram418_run16 : Option (Grid 11) := box36653_5_gram418_run16Rows.map Grid.ofRows
private theorem box36653_5_gram418_run16_eq : (box36653_5_gram418_run8.bind (run row36653Orientation.signs 8 0x504154866485658440636453605254314380652053a8a3544063)) = box36653_5_gram418_run16 := by decide +kernel

private def box36653_5_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram418_run16.bind (run row36653Orientation.signs 5 0x50415486648565844063))).map Grid.toRows)
private def box36653_5_gram418_run24 : Option (Grid 11) := box36653_5_gram418_run24Rows.map Grid.ofRows
private theorem box36653_5_gram418_run24_eq : (box36653_5_gram418_run16.bind (run row36653Orientation.signs 5 0x50415486648565844063)) = box36653_5_gram418_run24 := by decide +kernel

private theorem box36653_5_gram418_run : box36653_5_gram416_right.bind (run row36653Orientation.signs 29 0x504154866485658440636453605254314380652053a8a354406365436052405154314380652053a8a354654360524051543153a8a38465434380) = box36653_5_gram418_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x504154866485658440636453605254314380652053a8a354406365436052405154314380652053a8a354654360524051543153a8a38465434380 box36653_5_gram418_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x504154866485658440636453605254314380652053a8a354406365436052405154314380652053a8a354 box36653_5_gram418_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x504154866485658440636453605254314380652053a8a3544063 box36653_5_gram418_run16_eq (box36653_5_gram418_run24_eq)))

def box36653_5_gram418 : Tree 11 := .close 29 0x504154866485658440636453605254314380652053a8a354406365436052405154314380652053a8a354654360524051543153a8a38465434380
private theorem box36653_5_gram418_checked : box36653_5_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram416_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram418_run (by decide +kernel)

def box36653_5_gram416 : Tree 11 := .split 13 0x40515431532053a8a38443805410405154104051321040833180 5 8 (-69117883029707) box36653_5_gram417 box36653_5_gram418
private theorem box36653_5_gram416_checked : box36653_5_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram398_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram416_run box36653_5_gram416_left_eq box36653_5_gram416_right_eq box36653_5_gram417_checked box36653_5_gram418_checked

def box36653_5_gram398 : Tree 11 := .split 1 0x2150 0 8 (120189499548353) box36653_5_gram399 box36653_5_gram416
private theorem box36653_5_gram398_checked : box36653_5_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram384_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram398_run box36653_5_gram398_left_eq box36653_5_gram398_right_eq box36653_5_gram399_checked box36653_5_gram416_checked

def box36653_5_gram384 : Tree 11 := .split 0 0x0 0 5 (171261116067000) box36653_5_gram385 box36653_5_gram398
private theorem box36653_5_gram384_checked : box36653_5_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram383_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram384_run box36653_5_gram384_left_eq box36653_5_gram384_right_eq box36653_5_gram385_checked box36653_5_gram398_checked

private def box36653_5_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram383_right.bind (run row36653Orientation.signs 2 0x405154a8))).map Grid.toRows)
private def box36653_5_gram419_run0 : Option (Grid 11) := box36653_5_gram419_run0Rows.map Grid.ofRows
private theorem box36653_5_gram419_run0_eq : (box36653_5_gram383_right.bind (run row36653Orientation.signs 2 0x405154a8)) = box36653_5_gram419_run0 := by decide +kernel

private theorem box36653_5_gram419_run : box36653_5_gram383_right.bind (run row36653Orientation.signs 2 0x405154a8) = box36653_5_gram419_run0 :=
  box36653_5_gram419_run0_eq

private def box36653_5_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram419_run0 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram419_left : Option (Grid 11) := box36653_5_gram419_leftRows.map Grid.ofRows
private theorem box36653_5_gram419_left_eq : splitChild? row36653Orientation.signs box36653_5_gram419_run0 0 0 0 5 (171261116067000) false = box36653_5_gram419_left := by decide +kernel

private def box36653_5_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram419_run0 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram419_right : Option (Grid 11) := box36653_5_gram419_rightRows.map Grid.ofRows
private theorem box36653_5_gram419_right_eq : splitChild? row36653Orientation.signs box36653_5_gram419_run0 0 0 0 5 (171261116067000) true = box36653_5_gram419_right := by decide +kernel

private def box36653_5_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram419_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_5_gram420_run0 : Option (Grid 11) := box36653_5_gram420_run0Rows.map Grid.ofRows
private theorem box36653_5_gram420_run0_eq : (box36653_5_gram419_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_5_gram420_run0 := by decide +kernel

private theorem box36653_5_gram420_run : box36653_5_gram419_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_5_gram420_run0 :=
  box36653_5_gram420_run0_eq

private def box36653_5_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram420_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram420_left : Option (Grid 11) := box36653_5_gram420_leftRows.map Grid.ofRows
private theorem box36653_5_gram420_left_eq : splitChild? row36653Orientation.signs box36653_5_gram420_run0 0 0 0 8 (120189499548353) false = box36653_5_gram420_left := by decide +kernel

private def box36653_5_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram420_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram420_right : Option (Grid 11) := box36653_5_gram420_rightRows.map Grid.ofRows
private theorem box36653_5_gram420_right_eq : splitChild? row36653Orientation.signs box36653_5_gram420_run0 0 0 0 8 (120189499548353) true = box36653_5_gram420_right := by decide +kernel

private def box36653_5_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram420_left.bind (run row36653Orientation.signs 8 0x632132406184643261324051423154a032404286a08364313260a3406120618464836043a05243804210a28540515480318082508150))).map Grid.toRows)
private def box36653_5_gram421_run0 : Option (Grid 11) := box36653_5_gram421_run0Rows.map Grid.ofRows
private theorem box36653_5_gram421_run0_eq : (box36653_5_gram420_left.bind (run row36653Orientation.signs 8 0x632132406184643261324051423154a032404286a08364313260a3406120618464836043a05243804210a28540515480318082508150)) = box36653_5_gram421_run0 := by decide +kernel

private def box36653_5_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram421_run0.bind (run row36653Orientation.signs 8 0x632132406184643261324051423154a032404286a08364313260a3406120618464836043a052))).map Grid.toRows)
private def box36653_5_gram421_run8 : Option (Grid 11) := box36653_5_gram421_run8Rows.map Grid.ofRows
private theorem box36653_5_gram421_run8_eq : (box36653_5_gram421_run0.bind (run row36653Orientation.signs 8 0x632132406184643261324051423154a032404286a08364313260a3406120618464836043a052)) = box36653_5_gram421_run8 := by decide +kernel

private def box36653_5_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram421_run8.bind (run row36653Orientation.signs 8 0x632132406184643261324051423154a032404286a083))).map Grid.toRows)
private def box36653_5_gram421_run16 : Option (Grid 11) := box36653_5_gram421_run16Rows.map Grid.ofRows
private theorem box36653_5_gram421_run16_eq : (box36653_5_gram421_run8.bind (run row36653Orientation.signs 8 0x632132406184643261324051423154a032404286a083)) = box36653_5_gram421_run16 := by decide +kernel

private def box36653_5_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram421_run16.bind (run row36653Orientation.signs 3 0x632132406184))).map Grid.toRows)
private def box36653_5_gram421_run24 : Option (Grid 11) := box36653_5_gram421_run24Rows.map Grid.ofRows
private theorem box36653_5_gram421_run24_eq : (box36653_5_gram421_run16.bind (run row36653Orientation.signs 3 0x632132406184)) = box36653_5_gram421_run24 := by decide +kernel

private theorem box36653_5_gram421_run : box36653_5_gram420_left.bind (run row36653Orientation.signs 27 0x632132406184643261324051423154a032404286a08364313260a3406120618464836043a05243804210a28540515480318082508150) = box36653_5_gram421_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x632132406184643261324051423154a032404286a08364313260a3406120618464836043a05243804210a28540515480318082508150 box36653_5_gram421_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x632132406184643261324051423154a032404286a08364313260a3406120618464836043a052 box36653_5_gram421_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x632132406184643261324051423154a032404286a083 box36653_5_gram421_run16_eq (box36653_5_gram421_run24_eq)))

def box36653_5_gram421 : Tree 11 := .close 27 0x632132406184643261324051423154a032404286a08364313260a3406120618464836043a05243804210a28540515480318082508150
private theorem box36653_5_gram421_checked : box36653_5_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram420_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram421_run (by decide +kernel)

private def box36653_5_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram420_right.bind (run row36653Orientation.signs 8 0x50415480406360526510438561436052532065104385654361436582603232613260823053206120438560323261532061206032326161436431541061846431438040515380612054105310618464836083408343803180825081508140))).map Grid.toRows)
private def box36653_5_gram422_run0 : Option (Grid 11) := box36653_5_gram422_run0Rows.map Grid.ofRows
private theorem box36653_5_gram422_run0_eq : (box36653_5_gram420_right.bind (run row36653Orientation.signs 8 0x50415480406360526510438561436052532065104385654361436582603232613260823053206120438560323261532061206032326161436431541061846431438040515380612054105310618464836083408343803180825081508140)) = box36653_5_gram422_run0 := by decide +kernel

private def box36653_5_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram422_run0.bind (run row36653Orientation.signs 8 0x504154804063605265104385614360525320651043856543614365826032326132608230532061204385603232615320612060323261614364315410618464314380405153806120541053106184))).map Grid.toRows)
private def box36653_5_gram422_run8 : Option (Grid 11) := box36653_5_gram422_run8Rows.map Grid.ofRows
private theorem box36653_5_gram422_run8_eq : (box36653_5_gram422_run0.bind (run row36653Orientation.signs 8 0x504154804063605265104385614360525320651043856543614365826032326132608230532061204385603232615320612060323261614364315410618464314380405153806120541053106184)) = box36653_5_gram422_run8 := by decide +kernel

private def box36653_5_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram422_run8.bind (run row36653Orientation.signs 8 0x5041548040636052651043856143605253206510438565436143658260323261326082305320612043856032326153206120603232616143643154106184))).map Grid.toRows)
private def box36653_5_gram422_run16 : Option (Grid 11) := box36653_5_gram422_run16Rows.map Grid.ofRows
private theorem box36653_5_gram422_run16_eq : (box36653_5_gram422_run8.bind (run row36653Orientation.signs 8 0x5041548040636052651043856143605253206510438565436143658260323261326082305320612043856032326153206120603232616143643154106184)) = box36653_5_gram422_run16 := by decide +kernel

private def box36653_5_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram422_run16.bind (run row36653Orientation.signs 8 0x50415480406360526510438561436052532065104385654361436582603232613260823053206120438560323261))).map Grid.toRows)
private def box36653_5_gram422_run24 : Option (Grid 11) := box36653_5_gram422_run24Rows.map Grid.ofRows
private theorem box36653_5_gram422_run24_eq : (box36653_5_gram422_run16.bind (run row36653Orientation.signs 8 0x50415480406360526510438561436052532065104385654361436582603232613260823053206120438560323261)) = box36653_5_gram422_run24 := by decide +kernel

private def box36653_5_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram422_run24.bind (run row36653Orientation.signs 8 0x504154804063605265104385614360525320651043856543614365826032))).map Grid.toRows)
private def box36653_5_gram422_run32 : Option (Grid 11) := box36653_5_gram422_run32Rows.map Grid.ofRows
private theorem box36653_5_gram422_run32_eq : (box36653_5_gram422_run24.bind (run row36653Orientation.signs 8 0x504154804063605265104385614360525320651043856543614365826032)) = box36653_5_gram422_run32 := by decide +kernel

private def box36653_5_gram422_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram422_run32.bind (run row36653Orientation.signs 7 0x5041548040636052651043856143))).map Grid.toRows)
private def box36653_5_gram422_run40 : Option (Grid 11) := box36653_5_gram422_run40Rows.map Grid.ofRows
private theorem box36653_5_gram422_run40_eq : (box36653_5_gram422_run32.bind (run row36653Orientation.signs 7 0x5041548040636052651043856143)) = box36653_5_gram422_run40 := by decide +kernel

private theorem box36653_5_gram422_run : box36653_5_gram420_right.bind (run row36653Orientation.signs 47 0x50415480406360526510438561436052532065104385654361436582603232613260823053206120438560323261532061206032326161436431541061846431438040515380612054105310618464836083408343803180825081508140) = box36653_5_gram422_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x50415480406360526510438561436052532065104385654361436582603232613260823053206120438560323261532061206032326161436431541061846431438040515380612054105310618464836083408343803180825081508140 box36653_5_gram422_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x504154804063605265104385614360525320651043856543614365826032326132608230532061204385603232615320612060323261614364315410618464314380405153806120541053106184 box36653_5_gram422_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x5041548040636052651043856143605253206510438565436143658260323261326082305320612043856032326153206120603232616143643154106184 box36653_5_gram422_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x50415480406360526510438561436052532065104385654361436582603232613260823053206120438560323261 box36653_5_gram422_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x504154804063605265104385614360525320651043856543614365826032 box36653_5_gram422_run32_eq (box36653_5_gram422_run40_eq)))))

def box36653_5_gram422 : Tree 11 := .close 47 0x50415480406360526510438561436052532065104385654361436582603232613260823053206120438560323261532061206032326161436431541061846431438040515380612054105310618464836083408343803180825081508140
private theorem box36653_5_gram422_checked : box36653_5_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram420_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram422_run (by decide +kernel)

def box36653_5_gram420 : Tree 11 := .split 2 0x40512150 0 8 (120189499548353) box36653_5_gram421 box36653_5_gram422
private theorem box36653_5_gram420_checked : box36653_5_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram419_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram420_run box36653_5_gram420_left_eq box36653_5_gram420_right_eq box36653_5_gram421_checked box36653_5_gram422_checked

private def box36653_5_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram419_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram423_run0 : Option (Grid 11) := box36653_5_gram423_run0Rows.map Grid.ofRows
private theorem box36653_5_gram423_run0_eq : (box36653_5_gram419_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram423_run0 := by decide +kernel

private theorem box36653_5_gram423_run : box36653_5_gram419_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram423_run0 :=
  box36653_5_gram423_run0_eq

private def box36653_5_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram423_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram423_left : Option (Grid 11) := box36653_5_gram423_leftRows.map Grid.ofRows
private theorem box36653_5_gram423_left_eq : splitChild? row36653Orientation.signs box36653_5_gram423_run0 0 0 0 8 (120189499548353) false = box36653_5_gram423_left := by decide +kernel

private def box36653_5_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram423_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram423_right : Option (Grid 11) := box36653_5_gram423_rightRows.map Grid.ofRows
private theorem box36653_5_gram423_right_eq : splitChild? row36653Orientation.signs box36653_5_gram423_run0 0 0 0 8 (120189499548353) true = box36653_5_gram423_right := by decide +kernel

private def box36653_5_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram423_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_5_gram424_run0 : Option (Grid 11) := box36653_5_gram424_run0Rows.map Grid.ofRows
private theorem box36653_5_gram424_run0_eq : (box36653_5_gram423_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_5_gram424_run0 := by decide +kernel

private theorem box36653_5_gram424_run : box36653_5_gram423_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_5_gram424_run0 :=
  box36653_5_gram424_run0_eq

private def box36653_5_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram424_run0 0 0 5 8 (-18046266511060) false).map Grid.toRows)
private def box36653_5_gram424_left : Option (Grid 11) := box36653_5_gram424_leftRows.map Grid.ofRows
private theorem box36653_5_gram424_left_eq : splitChild? row36653Orientation.signs box36653_5_gram424_run0 0 0 5 8 (-18046266511060) false = box36653_5_gram424_left := by decide +kernel

private def box36653_5_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram424_run0 0 0 5 8 (-18046266511060) true).map Grid.toRows)
private def box36653_5_gram424_right : Option (Grid 11) := box36653_5_gram424_rightRows.map Grid.ofRows
private theorem box36653_5_gram424_right_eq : splitChild? row36653Orientation.signs box36653_5_gram424_run0 0 0 5 8 (-18046266511060) true = box36653_5_gram424_right := by decide +kernel

private def box36653_5_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram424_left.bind (run row36653Orientation.signs 7 0x53a8a38443804210405154a1a185))).map Grid.toRows)
private def box36653_5_gram425_run0 : Option (Grid 11) := box36653_5_gram425_run0Rows.map Grid.ofRows
private theorem box36653_5_gram425_run0_eq : (box36653_5_gram424_left.bind (run row36653Orientation.signs 7 0x53a8a38443804210405154a1a185)) = box36653_5_gram425_run0 := by decide +kernel

private theorem box36653_5_gram425_run : box36653_5_gram424_left.bind (run row36653Orientation.signs 7 0x53a8a38443804210405154a1a185) = box36653_5_gram425_run0 :=
  box36653_5_gram425_run0_eq

private def box36653_5_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram425_run0 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram425_left : Option (Grid 11) := box36653_5_gram425_leftRows.map Grid.ofRows
private theorem box36653_5_gram425_left_eq : splitChild? row36653Orientation.signs box36653_5_gram425_run0 0 0 0 5 (184029020196662) false = box36653_5_gram425_left := by decide +kernel

private def box36653_5_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram425_run0 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram425_right : Option (Grid 11) := box36653_5_gram425_rightRows.map Grid.ofRows
private theorem box36653_5_gram425_right_eq : splitChild? row36653Orientation.signs box36653_5_gram425_run0 0 0 0 5 (184029020196662) true = box36653_5_gram425_right := by decide +kernel

private def box36653_5_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram425_left.bind (run row36653Orientation.signs 8 0x43214380324032104286438564536582408153803180825081502150))).map Grid.toRows)
private def box36653_5_gram426_run0 : Option (Grid 11) := box36653_5_gram426_run0Rows.map Grid.ofRows
private theorem box36653_5_gram426_run0_eq : (box36653_5_gram425_left.bind (run row36653Orientation.signs 8 0x43214380324032104286438564536582408153803180825081502150)) = box36653_5_gram426_run0 := by decide +kernel

private def box36653_5_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram426_run0.bind (run row36653Orientation.signs 6 0x432143803240321042864385))).map Grid.toRows)
private def box36653_5_gram426_run8 : Option (Grid 11) := box36653_5_gram426_run8Rows.map Grid.ofRows
private theorem box36653_5_gram426_run8_eq : (box36653_5_gram426_run0.bind (run row36653Orientation.signs 6 0x432143803240321042864385)) = box36653_5_gram426_run8 := by decide +kernel

private theorem box36653_5_gram426_run : box36653_5_gram425_left.bind (run row36653Orientation.signs 14 0x43214380324032104286438564536582408153803180825081502150) = box36653_5_gram426_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x43214380324032104286438564536582408153803180825081502150 box36653_5_gram426_run0_eq (box36653_5_gram426_run8_eq)

def box36653_5_gram426 : Tree 11 := .close 14 0x43214380324032104286438564536582408153803180825081502150
private theorem box36653_5_gram426_checked : box36653_5_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram425_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram426_run (by decide +kernel)

private def box36653_5_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram425_right.bind (run row36653Orientation.signs 8 0x432132404286328531656184645365828241428664536582408142315380825081502150))).map Grid.toRows)
private def box36653_5_gram427_run0 : Option (Grid 11) := box36653_5_gram427_run0Rows.map Grid.ofRows
private theorem box36653_5_gram427_run0_eq : (box36653_5_gram425_right.bind (run row36653Orientation.signs 8 0x432132404286328531656184645365828241428664536582408142315380825081502150)) = box36653_5_gram427_run0 := by decide +kernel

private def box36653_5_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram427_run0.bind (run row36653Orientation.signs 8 0x4321324042863285316561846453658282414286))).map Grid.toRows)
private def box36653_5_gram427_run8 : Option (Grid 11) := box36653_5_gram427_run8Rows.map Grid.ofRows
private theorem box36653_5_gram427_run8_eq : (box36653_5_gram427_run0.bind (run row36653Orientation.signs 8 0x4321324042863285316561846453658282414286)) = box36653_5_gram427_run8 := by decide +kernel

private def box36653_5_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram427_run8.bind (run row36653Orientation.signs 2 0x43213240))).map Grid.toRows)
private def box36653_5_gram427_run16 : Option (Grid 11) := box36653_5_gram427_run16Rows.map Grid.ofRows
private theorem box36653_5_gram427_run16_eq : (box36653_5_gram427_run8.bind (run row36653Orientation.signs 2 0x43213240)) = box36653_5_gram427_run16 := by decide +kernel

private theorem box36653_5_gram427_run : box36653_5_gram425_right.bind (run row36653Orientation.signs 18 0x432132404286328531656184645365828241428664536582408142315380825081502150) = box36653_5_gram427_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x432132404286328531656184645365828241428664536582408142315380825081502150 box36653_5_gram427_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4321324042863285316561846453658282414286 box36653_5_gram427_run8_eq (box36653_5_gram427_run16_eq))

def box36653_5_gram427 : Tree 11 := .close 18 0x432132404286328531656184645365828241428664536582408142315380825081502150
private theorem box36653_5_gram427_checked : box36653_5_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram425_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram427_run (by decide +kernel)

def box36653_5_gram425 : Tree 11 := .split 7 0x53a8a38443804210405154a1a185 0 5 (184029020196662) box36653_5_gram426 box36653_5_gram427
private theorem box36653_5_gram425_checked : box36653_5_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram424_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram425_run box36653_5_gram425_left_eq box36653_5_gram425_right_eq box36653_5_gram426_checked box36653_5_gram427_checked

private def box36653_5_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram424_right.bind (run row36653Orientation.signs 8 0x63213240612042104286618464536043605254a14051438054a882a5a18565824051548053808250))).map Grid.toRows)
private def box36653_5_gram428_run0 : Option (Grid 11) := box36653_5_gram428_run0Rows.map Grid.ofRows
private theorem box36653_5_gram428_run0_eq : (box36653_5_gram424_right.bind (run row36653Orientation.signs 8 0x63213240612042104286618464536043605254a14051438054a882a5a18565824051548053808250)) = box36653_5_gram428_run0 := by decide +kernel

private def box36653_5_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram428_run0.bind (run row36653Orientation.signs 8 0x63213240612042104286618464536043605254a140514380))).map Grid.toRows)
private def box36653_5_gram428_run8 : Option (Grid 11) := box36653_5_gram428_run8Rows.map Grid.ofRows
private theorem box36653_5_gram428_run8_eq : (box36653_5_gram428_run0.bind (run row36653Orientation.signs 8 0x63213240612042104286618464536043605254a140514380)) = box36653_5_gram428_run8 := by decide +kernel

private def box36653_5_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram428_run8.bind (run row36653Orientation.signs 4 0x6321324061204210))).map Grid.toRows)
private def box36653_5_gram428_run16 : Option (Grid 11) := box36653_5_gram428_run16Rows.map Grid.ofRows
private theorem box36653_5_gram428_run16_eq : (box36653_5_gram428_run8.bind (run row36653Orientation.signs 4 0x6321324061204210)) = box36653_5_gram428_run16 := by decide +kernel

private theorem box36653_5_gram428_run : box36653_5_gram424_right.bind (run row36653Orientation.signs 20 0x63213240612042104286618464536043605254a14051438054a882a5a18565824051548053808250) = box36653_5_gram428_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x63213240612042104286618464536043605254a14051438054a882a5a18565824051548053808250 box36653_5_gram428_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x63213240612042104286618464536043605254a140514380 box36653_5_gram428_run8_eq (box36653_5_gram428_run16_eq))

def box36653_5_gram428 : Tree 11 := .close 20 0x63213240612042104286618464536043605254a14051438054a882a5a18565824051548053808250
private theorem box36653_5_gram428_checked : box36653_5_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram424_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram428_run (by decide +kernel)

def box36653_5_gram424 : Tree 11 := .split 3 0x531031808150 5 8 (-18046266511060) box36653_5_gram425 box36653_5_gram428
private theorem box36653_5_gram424_checked : box36653_5_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram423_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram424_run box36653_5_gram424_left_eq box36653_5_gram424_right_eq box36653_5_gram425_checked box36653_5_gram428_checked

private def box36653_5_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram423_right.bind (run row36653Orientation.signs 8 0x50415460652040636543604360524051438064306520541065844063605240514380643065205410658440636052643065205410654360524051438054106543405143805410658240515380823053205410321040833180))).map Grid.toRows)
private def box36653_5_gram429_run0 : Option (Grid 11) := box36653_5_gram429_run0Rows.map Grid.ofRows
private theorem box36653_5_gram429_run0_eq : (box36653_5_gram423_right.bind (run row36653Orientation.signs 8 0x50415460652040636543604360524051438064306520541065844063605240514380643065205410658440636052643065205410654360524051438054106543405143805410658240515380823053205410321040833180)) = box36653_5_gram429_run0 := by decide +kernel

private def box36653_5_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram429_run0.bind (run row36653Orientation.signs 8 0x504154606520406365436043605240514380643065205410658440636052405143806430652054106584406360526430652054106543605240514380541065434051438054106582))).map Grid.toRows)
private def box36653_5_gram429_run8 : Option (Grid 11) := box36653_5_gram429_run8Rows.map Grid.ofRows
private theorem box36653_5_gram429_run8_eq : (box36653_5_gram429_run0.bind (run row36653Orientation.signs 8 0x504154606520406365436043605240514380643065205410658440636052405143806430652054106584406360526430652054106543605240514380541065434051438054106582)) = box36653_5_gram429_run8 := by decide +kernel

private def box36653_5_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram429_run8.bind (run row36653Orientation.signs 8 0x5041546065204063654360436052405143806430652054106584406360524051438064306520541065844063605264306520541065436052))).map Grid.toRows)
private def box36653_5_gram429_run16 : Option (Grid 11) := box36653_5_gram429_run16Rows.map Grid.ofRows
private theorem box36653_5_gram429_run16_eq : (box36653_5_gram429_run8.bind (run row36653Orientation.signs 8 0x5041546065204063654360436052405143806430652054106584406360524051438064306520541065844063605264306520541065436052)) = box36653_5_gram429_run16 := by decide +kernel

private def box36653_5_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram429_run16.bind (run row36653Orientation.signs 8 0x50415460652040636543604360524051438064306520541065844063605240514380643065205410))).map Grid.toRows)
private def box36653_5_gram429_run24 : Option (Grid 11) := box36653_5_gram429_run24Rows.map Grid.ofRows
private theorem box36653_5_gram429_run24_eq : (box36653_5_gram429_run16.bind (run row36653Orientation.signs 8 0x50415460652040636543604360524051438064306520541065844063605240514380643065205410)) = box36653_5_gram429_run24 := by decide +kernel

private def box36653_5_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram429_run24.bind (run row36653Orientation.signs 8 0x504154606520406365436043605240514380643065205410))).map Grid.toRows)
private def box36653_5_gram429_run32 : Option (Grid 11) := box36653_5_gram429_run32Rows.map Grid.ofRows
private theorem box36653_5_gram429_run32_eq : (box36653_5_gram429_run24.bind (run row36653Orientation.signs 8 0x504154606520406365436043605240514380643065205410)) = box36653_5_gram429_run32 := by decide +kernel

private def box36653_5_gram429_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram429_run32.bind (run row36653Orientation.signs 4 0x5041546065204063))).map Grid.toRows)
private def box36653_5_gram429_run40 : Option (Grid 11) := box36653_5_gram429_run40Rows.map Grid.ofRows
private theorem box36653_5_gram429_run40_eq : (box36653_5_gram429_run32.bind (run row36653Orientation.signs 4 0x5041546065204063)) = box36653_5_gram429_run40 := by decide +kernel

private theorem box36653_5_gram429_run : box36653_5_gram423_right.bind (run row36653Orientation.signs 44 0x50415460652040636543604360524051438064306520541065844063605240514380643065205410658440636052643065205410654360524051438054106543405143805410658240515380823053205410321040833180) = box36653_5_gram429_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x50415460652040636543604360524051438064306520541065844063605240514380643065205410658440636052643065205410654360524051438054106543405143805410658240515380823053205410321040833180 box36653_5_gram429_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x504154606520406365436043605240514380643065205410658440636052405143806430652054106584406360526430652054106543605240514380541065434051438054106582 box36653_5_gram429_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x5041546065204063654360436052405143806430652054106584406360524051438064306520541065844063605264306520541065436052 box36653_5_gram429_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x50415460652040636543604360524051438064306520541065844063605240514380643065205410 box36653_5_gram429_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x504154606520406365436043605240514380643065205410 box36653_5_gram429_run32_eq (box36653_5_gram429_run40_eq)))))

def box36653_5_gram429 : Tree 11 := .close 44 0x50415460652040636543604360524051438064306520541065844063605240514380643065205410658440636052643065205410654360524051438054106543405143805410658240515380823053205410321040833180
private theorem box36653_5_gram429_checked : box36653_5_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram423_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram429_run (by decide +kernel)

def box36653_5_gram423 : Tree 11 := .split 1 0x2150 0 8 (120189499548353) box36653_5_gram424 box36653_5_gram429
private theorem box36653_5_gram423_checked : box36653_5_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram419_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram423_run box36653_5_gram423_left_eq box36653_5_gram423_right_eq box36653_5_gram424_checked box36653_5_gram429_checked

def box36653_5_gram419 : Tree 11 := .split 2 0x405154a8 0 5 (171261116067000) box36653_5_gram420 box36653_5_gram423
private theorem box36653_5_gram419_checked : box36653_5_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram383_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram419_run box36653_5_gram419_left_eq box36653_5_gram419_right_eq box36653_5_gram420_checked box36653_5_gram423_checked

def box36653_5_gram383 : Tree 11 := .split 0 0x0 5 8 (-43582074770383) box36653_5_gram384 box36653_5_gram419
private theorem box36653_5_gram383_checked : box36653_5_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram382_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram383_run box36653_5_gram383_left_eq box36653_5_gram383_right_eq box36653_5_gram384_checked box36653_5_gram419_checked

private def box36653_5_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram382_right.bind (run row36653Orientation.signs 8 0x40834380408340514380532054104083405160838130))).map Grid.toRows)
private def box36653_5_gram430_run0 : Option (Grid 11) := box36653_5_gram430_run0Rows.map Grid.ofRows
private theorem box36653_5_gram430_run0_eq : (box36653_5_gram382_right.bind (run row36653Orientation.signs 8 0x40834380408340514380532054104083405160838130)) = box36653_5_gram430_run0 := by decide +kernel

private def box36653_5_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram430_run0.bind (run row36653Orientation.signs 3 0x408343804083))).map Grid.toRows)
private def box36653_5_gram430_run8 : Option (Grid 11) := box36653_5_gram430_run8Rows.map Grid.ofRows
private theorem box36653_5_gram430_run8_eq : (box36653_5_gram430_run0.bind (run row36653Orientation.signs 3 0x408343804083)) = box36653_5_gram430_run8 := by decide +kernel

private theorem box36653_5_gram430_run : box36653_5_gram382_right.bind (run row36653Orientation.signs 11 0x40834380408340514380532054104083405160838130) = box36653_5_gram430_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40834380408340514380532054104083405160838130 box36653_5_gram430_run0_eq (box36653_5_gram430_run8_eq)

private def box36653_5_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram430_run8 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram430_left : Option (Grid 11) := box36653_5_gram430_leftRows.map Grid.ofRows
private theorem box36653_5_gram430_left_eq : splitChild? row36653Orientation.signs box36653_5_gram430_run8 0 0 5 8 (-43582074770383) false = box36653_5_gram430_left := by decide +kernel

private def box36653_5_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram430_run8 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram430_right : Option (Grid 11) := box36653_5_gram430_rightRows.map Grid.ofRows
private theorem box36653_5_gram430_right_eq : splitChild? row36653Orientation.signs box36653_5_gram430_run8 0 0 5 8 (-43582074770383) true = box36653_5_gram430_right := by decide +kernel

private theorem box36653_5_gram431_run : box36653_5_gram430_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram430_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram430_left

private def box36653_5_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram430_left 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram431_left : Option (Grid 11) := box36653_5_gram431_leftRows.map Grid.ofRows
private theorem box36653_5_gram431_left_eq : splitChild? row36653Orientation.signs box36653_5_gram430_left 0 0 0 5 (171261116067000) false = box36653_5_gram431_left := by decide +kernel

private def box36653_5_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram430_left 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram431_right : Option (Grid 11) := box36653_5_gram431_rightRows.map Grid.ofRows
private theorem box36653_5_gram431_right_eq : splitChild? row36653Orientation.signs box36653_5_gram430_left 0 0 0 5 (171261116067000) true = box36653_5_gram431_right := by decide +kernel

private def box36653_5_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram431_left.bind (run row36653Orientation.signs 8 0x61846052643065206543605253606520654360525360652065436052536065206052654353a8a3544380408340515340541053a8a3844380405121505410))).map Grid.toRows)
private def box36653_5_gram432_run0 : Option (Grid 11) := box36653_5_gram432_run0Rows.map Grid.ofRows
private theorem box36653_5_gram432_run0_eq : (box36653_5_gram431_left.bind (run row36653Orientation.signs 8 0x61846052643065206543605253606520654360525360652065436052536065206052654353a8a3544380408340515340541053a8a3844380405121505410)) = box36653_5_gram432_run0 := by decide +kernel

private def box36653_5_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram432_run0.bind (run row36653Orientation.signs 8 0x61846052643065206543605253606520654360525360652065436052536065206052654353a8a354438040834051))).map Grid.toRows)
private def box36653_5_gram432_run8 : Option (Grid 11) := box36653_5_gram432_run8Rows.map Grid.ofRows
private theorem box36653_5_gram432_run8_eq : (box36653_5_gram432_run0.bind (run row36653Orientation.signs 8 0x61846052643065206543605253606520654360525360652065436052536065206052654353a8a354438040834051)) = box36653_5_gram432_run8 := by decide +kernel

private def box36653_5_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram432_run8.bind (run row36653Orientation.signs 8 0x618460526430652065436052536065206543605253606520654360525360))).map Grid.toRows)
private def box36653_5_gram432_run16 : Option (Grid 11) := box36653_5_gram432_run16Rows.map Grid.ofRows
private theorem box36653_5_gram432_run16_eq : (box36653_5_gram432_run8.bind (run row36653Orientation.signs 8 0x618460526430652065436052536065206543605253606520654360525360)) = box36653_5_gram432_run16 := by decide +kernel

private def box36653_5_gram432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram432_run16.bind (run row36653Orientation.signs 7 0x6184605264306520654360525360))).map Grid.toRows)
private def box36653_5_gram432_run24 : Option (Grid 11) := box36653_5_gram432_run24Rows.map Grid.ofRows
private theorem box36653_5_gram432_run24_eq : (box36653_5_gram432_run16.bind (run row36653Orientation.signs 7 0x6184605264306520654360525360)) = box36653_5_gram432_run24 := by decide +kernel

private theorem box36653_5_gram432_run : box36653_5_gram431_left.bind (run row36653Orientation.signs 31 0x61846052643065206543605253606520654360525360652065436052536065206052654353a8a3544380408340515340541053a8a3844380405121505410) = box36653_5_gram432_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x61846052643065206543605253606520654360525360652065436052536065206052654353a8a3544380408340515340541053a8a3844380405121505410 box36653_5_gram432_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x61846052643065206543605253606520654360525360652065436052536065206052654353a8a354438040834051 box36653_5_gram432_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x618460526430652065436052536065206543605253606520654360525360 box36653_5_gram432_run16_eq (box36653_5_gram432_run24_eq)))

private def box36653_5_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram432_run24 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram432_left : Option (Grid 11) := box36653_5_gram432_leftRows.map Grid.ofRows
private theorem box36653_5_gram432_left_eq : splitChild? row36653Orientation.signs box36653_5_gram432_run24 0 0 0 8 (171261116067000) false = box36653_5_gram432_left := by decide +kernel

private def box36653_5_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram432_run24 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram432_right : Option (Grid 11) := box36653_5_gram432_rightRows.map Grid.ofRows
private theorem box36653_5_gram432_right_eq : splitChild? row36653Orientation.signs box36653_5_gram432_run24 0 0 0 8 (171261116067000) true = box36653_5_gram432_right := by decide +kernel

private def box36653_5_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram432_left.bind (run row36653Orientation.signs 8 0x604360524051653154314380316054634063614343803180536065206120))).map Grid.toRows)
private def box36653_5_gram433_run0 : Option (Grid 11) := box36653_5_gram433_run0Rows.map Grid.ofRows
private theorem box36653_5_gram433_run0_eq : (box36653_5_gram432_left.bind (run row36653Orientation.signs 8 0x604360524051653154314380316054634063614343803180536065206120)) = box36653_5_gram433_run0 := by decide +kernel

private def box36653_5_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram433_run0.bind (run row36653Orientation.signs 7 0x6043605240516531543143803160))).map Grid.toRows)
private def box36653_5_gram433_run8 : Option (Grid 11) := box36653_5_gram433_run8Rows.map Grid.ofRows
private theorem box36653_5_gram433_run8_eq : (box36653_5_gram433_run0.bind (run row36653Orientation.signs 7 0x6043605240516531543143803160)) = box36653_5_gram433_run8 := by decide +kernel

private theorem box36653_5_gram433_run : box36653_5_gram432_left.bind (run row36653Orientation.signs 15 0x604360524051653154314380316054634063614343803180536065206120) = box36653_5_gram433_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x604360524051653154314380316054634063614343803180536065206120 box36653_5_gram433_run0_eq (box36653_5_gram433_run8_eq)

def box36653_5_gram433 : Tree 11 := .close 15 0x604360524051653154314380316054634063614343803180536065206120
private theorem box36653_5_gram433_checked : box36653_5_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram432_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram433_run (by decide +kernel)

private def box36653_5_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram432_right.bind (run row36653Orientation.signs 8 0x634143603160612061436052405154316580438031808130))).map Grid.toRows)
private def box36653_5_gram434_run0 : Option (Grid 11) := box36653_5_gram434_run0Rows.map Grid.ofRows
private theorem box36653_5_gram434_run0_eq : (box36653_5_gram432_right.bind (run row36653Orientation.signs 8 0x634143603160612061436052405154316580438031808130)) = box36653_5_gram434_run0 := by decide +kernel

private def box36653_5_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram434_run0.bind (run row36653Orientation.signs 4 0x6341436031606120))).map Grid.toRows)
private def box36653_5_gram434_run8 : Option (Grid 11) := box36653_5_gram434_run8Rows.map Grid.ofRows
private theorem box36653_5_gram434_run8_eq : (box36653_5_gram434_run0.bind (run row36653Orientation.signs 4 0x6341436031606120)) = box36653_5_gram434_run8 := by decide +kernel

private theorem box36653_5_gram434_run : box36653_5_gram432_right.bind (run row36653Orientation.signs 12 0x634143603160612061436052405154316580438031808130) = box36653_5_gram434_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x634143603160612061436052405154316580438031808130 box36653_5_gram434_run0_eq (box36653_5_gram434_run8_eq)

def box36653_5_gram434 : Tree 11 := .close 12 0x634143603160612061436052405154316580438031808130
private theorem box36653_5_gram434_checked : box36653_5_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram432_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram434_run (by decide +kernel)

def box36653_5_gram432 : Tree 11 := .split 31 0x61846052643065206543605253606520654360525360652065436052536065206052654353a8a3544380408340515340541053a8a3844380405121505410 0 8 (171261116067000) box36653_5_gram433 box36653_5_gram434
private theorem box36653_5_gram432_checked : box36653_5_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram431_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram432_run box36653_5_gram432_left_eq box36653_5_gram432_right_eq box36653_5_gram433_checked box36653_5_gram434_checked

private def box36653_5_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram431_right.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520541053a84083605240514380a34065205410a084a05460524051658021505410))).map Grid.toRows)
private def box36653_5_gram435_run0 : Option (Grid 11) := box36653_5_gram435_run0Rows.map Grid.ofRows
private theorem box36653_5_gram435_run0_eq : (box36653_5_gram431_right.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520541053a84083605240514380a34065205410a084a05460524051658021505410)) = box36653_5_gram435_run0 := by decide +kernel

private def box36653_5_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram435_run0.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520541053a84083605240514380a3406520))).map Grid.toRows)
private def box36653_5_gram435_run8 : Option (Grid 11) := box36653_5_gram435_run8Rows.map Grid.ofRows
private theorem box36653_5_gram435_run8_eq : (box36653_5_gram435_run0.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520541053a84083605240514380a3406520)) = box36653_5_gram435_run8 := by decide +kernel

private def box36653_5_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram435_run8.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520))).map Grid.toRows)
private def box36653_5_gram435_run16 : Option (Grid 11) := box36653_5_gram435_run16Rows.map Grid.ofRows
private theorem box36653_5_gram435_run16_eq : (box36653_5_gram435_run8.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520)) = box36653_5_gram435_run16 := by decide +kernel

private def box36653_5_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram435_run16.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8))).map Grid.toRows)
private def box36653_5_gram435_run24 : Option (Grid 11) := box36653_5_gram435_run24Rows.map Grid.ofRows
private theorem box36653_5_gram435_run24_eq : (box36653_5_gram435_run16.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8)) = box36653_5_gram435_run24 := by decide +kernel

private def box36653_5_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram435_run24.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453))).map Grid.toRows)
private def box36653_5_gram435_run32 : Option (Grid 11) := box36653_5_gram435_run32Rows.map Grid.ofRows
private theorem box36653_5_gram435_run32_eq : (box36653_5_gram435_run24.bind (run row36653Orientation.signs 8 0x643143603160612040636143605243803160643065206120658461846453)) = box36653_5_gram435_run32 := by decide +kernel

private def box36653_5_gram435_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram435_run32.bind (run row36653Orientation.signs 7 0x6431436031606120406361436052))).map Grid.toRows)
private def box36653_5_gram435_run40 : Option (Grid 11) := box36653_5_gram435_run40Rows.map Grid.ofRows
private theorem box36653_5_gram435_run40_eq : (box36653_5_gram435_run32.bind (run row36653Orientation.signs 7 0x6431436031606120406361436052)) = box36653_5_gram435_run40 := by decide +kernel

private theorem box36653_5_gram435_run : box36653_5_gram431_right.bind (run row36653Orientation.signs 47 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520541053a84083605240514380a34065205410a084a05460524051658021505410) = box36653_5_gram435_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520541053a84083605240514380a34065205410a084a05460524051658021505410 box36653_5_gram435_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520541053a84083605240514380a3406520 box36653_5_gram435_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520 box36653_5_gram435_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8 box36653_5_gram435_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x643143603160612040636143605243803160643065206120658461846453 box36653_5_gram435_run32_eq (box36653_5_gram435_run40_eq)))))

def box36653_5_gram435 : Tree 11 := .close 47 0x643143603160612040636143605243803160643065206120658461846453605240514380536081406520541053a8a3544083654360524051438053406520541053a84083605240514380a34065205410a084a05460524051658021505410
private theorem box36653_5_gram435_checked : box36653_5_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram431_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram435_run (by decide +kernel)

def box36653_5_gram431 : Tree 11 := .split 0 0x0 0 5 (171261116067000) box36653_5_gram432 box36653_5_gram435
private theorem box36653_5_gram431_checked : box36653_5_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram430_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram431_run box36653_5_gram431_left_eq box36653_5_gram431_right_eq box36653_5_gram432_checked box36653_5_gram435_checked

private def box36653_5_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram430_right.bind (run row36653Orientation.signs 8 0x316553a46584a354614353416431543143603160652061436052316065206120438565846184605253408140643065206052658465434051643054104385408340515340438553405410405154a853a8))).map Grid.toRows)
private def box36653_5_gram436_run0 : Option (Grid 11) := box36653_5_gram436_run0Rows.map Grid.ofRows
private theorem box36653_5_gram436_run0_eq : (box36653_5_gram430_right.bind (run row36653Orientation.signs 8 0x316553a46584a354614353416431543143603160652061436052316065206120438565846184605253408140643065206052658465434051643054104385408340515340438553405410405154a853a8)) = box36653_5_gram436_run0 := by decide +kernel

private def box36653_5_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram436_run0.bind (run row36653Orientation.signs 8 0x316553a46584a3546143534164315431436031606520614360523160652061204385658461846052534081406430652060526584654340516430541043854083))).map Grid.toRows)
private def box36653_5_gram436_run8 : Option (Grid 11) := box36653_5_gram436_run8Rows.map Grid.ofRows
private theorem box36653_5_gram436_run8_eq : (box36653_5_gram436_run0.bind (run row36653Orientation.signs 8 0x316553a46584a3546143534164315431436031606520614360523160652061204385658461846052534081406430652060526584654340516430541043854083)) = box36653_5_gram436_run8 := by decide +kernel

private def box36653_5_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram436_run8.bind (run row36653Orientation.signs 8 0x316553a46584a35461435341643154314360316065206143605231606520612043856584618460525340814064306520))).map Grid.toRows)
private def box36653_5_gram436_run16 : Option (Grid 11) := box36653_5_gram436_run16Rows.map Grid.ofRows
private theorem box36653_5_gram436_run16_eq : (box36653_5_gram436_run8.bind (run row36653Orientation.signs 8 0x316553a46584a35461435341643154314360316065206143605231606520612043856584618460525340814064306520)) = box36653_5_gram436_run16 := by decide +kernel

private def box36653_5_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram436_run16.bind (run row36653Orientation.signs 8 0x316553a46584a354614353416431543143603160652061436052316065206120))).map Grid.toRows)
private def box36653_5_gram436_run24 : Option (Grid 11) := box36653_5_gram436_run24Rows.map Grid.ofRows
private theorem box36653_5_gram436_run24_eq : (box36653_5_gram436_run16.bind (run row36653Orientation.signs 8 0x316553a46584a354614353416431543143603160652061436052316065206120)) = box36653_5_gram436_run24 := by decide +kernel

private def box36653_5_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram436_run24.bind (run row36653Orientation.signs 8 0x316553a46584a3546143534164315431))).map Grid.toRows)
private def box36653_5_gram436_run32 : Option (Grid 11) := box36653_5_gram436_run32Rows.map Grid.ofRows
private theorem box36653_5_gram436_run32_eq : (box36653_5_gram436_run24.bind (run row36653Orientation.signs 8 0x316553a46584a3546143534164315431)) = box36653_5_gram436_run32 := by decide +kernel

private theorem box36653_5_gram436_run : box36653_5_gram430_right.bind (run row36653Orientation.signs 40 0x316553a46584a354614353416431543143603160652061436052316065206120438565846184605253408140643065206052658465434051643054104385408340515340438553405410405154a853a8) = box36653_5_gram436_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x316553a46584a354614353416431543143603160652061436052316065206120438565846184605253408140643065206052658465434051643054104385408340515340438553405410405154a853a8 box36653_5_gram436_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x316553a46584a3546143534164315431436031606520614360523160652061204385658461846052534081406430652060526584654340516430541043854083 box36653_5_gram436_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x316553a46584a35461435341643154314360316065206143605231606520612043856584618460525340814064306520 box36653_5_gram436_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x316553a46584a354614353416431543143603160652061436052316065206120 box36653_5_gram436_run24_eq (box36653_5_gram436_run32_eq))))

def box36653_5_gram436 : Tree 11 := .close 40 0x316553a46584a354614353416431543143603160652061436052316065206120438565846184605253408140643065206052658465434051643054104385408340515340438553405410405154a853a8
private theorem box36653_5_gram436_checked : box36653_5_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram430_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram436_run (by decide +kernel)

def box36653_5_gram430 : Tree 11 := .split 11 0x40834380408340514380532054104083405160838130 5 8 (-43582074770383) box36653_5_gram431 box36653_5_gram436
private theorem box36653_5_gram430_checked : box36653_5_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram382_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram430_run box36653_5_gram430_left_eq box36653_5_gram430_right_eq box36653_5_gram431_checked box36653_5_gram436_checked

def box36653_5_gram382 : Tree 11 := .split 1 0x2150 0 8 (145725307807677) box36653_5_gram383 box36653_5_gram430
theorem box36653_5_gram382_checked : box36653_5_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram342_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram382_run box36653_5_gram382_left_eq box36653_5_gram382_right_eq box36653_5_gram383_checked box36653_5_gram430_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
