module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.Bounds

/-! # Gram checks for row 6980 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram12_left.bind (run row6980Orientation.signs 8 0x827021707063725176212170706372517621217070637251762121707251))).map Grid.toRows)
private def box6980_5_gram13_run0 : Option (Grid 12) := box6980_5_gram13_run0Rows.map Grid.ofRows
private theorem box6980_5_gram13_run0_eq : (box6980_5_gram12_left.bind (run row6980Orientation.signs 8 0x827021707063725176212170706372517621217070637251762121707251)) = box6980_5_gram13_run0 := by decide +kernel

private def box6980_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram13_run0.bind (run row6980Orientation.signs 7 0x8270217070637251762121707063))).map Grid.toRows)
private def box6980_5_gram13_run8 : Option (Grid 12) := box6980_5_gram13_run8Rows.map Grid.ofRows
private theorem box6980_5_gram13_run8_eq : (box6980_5_gram13_run0.bind (run row6980Orientation.signs 7 0x8270217070637251762121707063)) = box6980_5_gram13_run8 := by decide +kernel

private theorem box6980_5_gram13_run : box6980_5_gram12_left.bind (run row6980Orientation.signs 15 0x827021707063725176212170706372517621217070637251762121707251) = box6980_5_gram13_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x827021707063725176212170706372517621217070637251762121707251 box6980_5_gram13_run0_eq (box6980_5_gram13_run8_eq)

private def box6980_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram13_run8 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box6980_5_gram13_left : Option (Grid 12) := box6980_5_gram13_leftRows.map Grid.ofRows
private theorem box6980_5_gram13_left_eq : splitChild? row6980Orientation.signs box6980_5_gram13_run8 0 0 3 4 (65738790323292) false = box6980_5_gram13_left := by decide +kernel

private def box6980_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram13_run8 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box6980_5_gram13_right : Option (Grid 12) := box6980_5_gram13_rightRows.map Grid.ofRows
private theorem box6980_5_gram13_right_eq : splitChild? row6980Orientation.signs box6980_5_gram13_run8 0 0 3 4 (65738790323292) true = box6980_5_gram13_right := by decide +kernel

private def box6980_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram13_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_5_gram14_run0 : Option (Grid 12) := box6980_5_gram14_run0Rows.map Grid.ofRows
private theorem box6980_5_gram14_run0_eq : (box6980_5_gram13_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_5_gram14_run0 := by decide +kernel

private theorem box6980_5_gram14_run : box6980_5_gram13_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_5_gram14_run0 :=
  box6980_5_gram14_run0_eq

private def box6980_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram14_run0 0 0 1 5 (-6726837137833) false).map Grid.toRows)
private def box6980_5_gram14_left : Option (Grid 12) := box6980_5_gram14_leftRows.map Grid.ofRows
private theorem box6980_5_gram14_left_eq : splitChild? row6980Orientation.signs box6980_5_gram14_run0 0 0 1 5 (-6726837137833) false = box6980_5_gram14_left := by decide +kernel

private def box6980_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram14_run0 0 0 1 5 (-6726837137833) true).map Grid.toRows)
private def box6980_5_gram14_right : Option (Grid 12) := box6980_5_gram14_rightRows.map Grid.ofRows
private theorem box6980_5_gram14_right_eq : splitChild? row6980Orientation.signs box6980_5_gram14_run0 0 0 1 5 (-6726837137833) true = box6980_5_gram14_right := by decide +kernel

private def box6980_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram14_left.bind (run row6980Orientation.signs 2 0x42105361))).map Grid.toRows)
private def box6980_5_gram15_run0 : Option (Grid 12) := box6980_5_gram15_run0Rows.map Grid.ofRows
private theorem box6980_5_gram15_run0_eq : (box6980_5_gram14_left.bind (run row6980Orientation.signs 2 0x42105361)) = box6980_5_gram15_run0 := by decide +kernel

private theorem box6980_5_gram15_run : box6980_5_gram14_left.bind (run row6980Orientation.signs 2 0x42105361) = box6980_5_gram15_run0 :=
  box6980_5_gram15_run0_eq

private def box6980_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram15_run0 0 0 3 5 (-105078082400317) false).map Grid.toRows)
private def box6980_5_gram15_left : Option (Grid 12) := box6980_5_gram15_leftRows.map Grid.ofRows
private theorem box6980_5_gram15_left_eq : splitChild? row6980Orientation.signs box6980_5_gram15_run0 0 0 3 5 (-105078082400317) false = box6980_5_gram15_left := by decide +kernel

private def box6980_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram15_run0 0 0 3 5 (-105078082400317) true).map Grid.toRows)
private def box6980_5_gram15_right : Option (Grid 12) := box6980_5_gram15_rightRows.map Grid.ofRows
private theorem box6980_5_gram15_right_eq : splitChild? row6980Orientation.signs box6980_5_gram15_run0 0 0 3 5 (-105078082400317) true = box6980_5_gram15_right := by decide +kernel

private def box6980_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram15_left.bind (run row6980Orientation.signs 8 0x6185816565838673876387535361765165317183516387536153))).map Grid.toRows)
private def box6980_5_gram16_run0 : Option (Grid 12) := box6980_5_gram16_run0Rows.map Grid.ofRows
private theorem box6980_5_gram16_run0_eq : (box6980_5_gram15_left.bind (run row6980Orientation.signs 8 0x6185816565838673876387535361765165317183516387536153)) = box6980_5_gram16_run0 := by decide +kernel

private def box6980_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram16_run0.bind (run row6980Orientation.signs 5 0x61858165658386738763))).map Grid.toRows)
private def box6980_5_gram16_run8 : Option (Grid 12) := box6980_5_gram16_run8Rows.map Grid.ofRows
private theorem box6980_5_gram16_run8_eq : (box6980_5_gram16_run0.bind (run row6980Orientation.signs 5 0x61858165658386738763)) = box6980_5_gram16_run8 := by decide +kernel

private theorem box6980_5_gram16_run : box6980_5_gram15_left.bind (run row6980Orientation.signs 13 0x6185816565838673876387535361765165317183516387536153) = box6980_5_gram16_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x6185816565838673876387535361765165317183516387536153 box6980_5_gram16_run0_eq (box6980_5_gram16_run8_eq)

def box6980_5_gram16 : Tree 12 := .close 13 0x6185816565838673876387535361765165317183516387536153
private theorem box6980_5_gram16_checked : box6980_5_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box6980_5_gram16_run (by decide +kernel)

private def box6980_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram15_right.bind (run row6980Orientation.signs 8 0x326172518270217072514270217082657483706376517251843165217183875381536153))).map Grid.toRows)
private def box6980_5_gram17_run0 : Option (Grid 12) := box6980_5_gram17_run0Rows.map Grid.ofRows
private theorem box6980_5_gram17_run0_eq : (box6980_5_gram15_right.bind (run row6980Orientation.signs 8 0x326172518270217072514270217082657483706376517251843165217183875381536153)) = box6980_5_gram17_run0 := by decide +kernel

private def box6980_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram17_run0.bind (run row6980Orientation.signs 8 0x3261725182702170725142702170826574837063))).map Grid.toRows)
private def box6980_5_gram17_run8 : Option (Grid 12) := box6980_5_gram17_run8Rows.map Grid.ofRows
private theorem box6980_5_gram17_run8_eq : (box6980_5_gram17_run0.bind (run row6980Orientation.signs 8 0x3261725182702170725142702170826574837063)) = box6980_5_gram17_run8 := by decide +kernel

private def box6980_5_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram17_run8.bind (run row6980Orientation.signs 2 0x32617251))).map Grid.toRows)
private def box6980_5_gram17_run16 : Option (Grid 12) := box6980_5_gram17_run16Rows.map Grid.ofRows
private theorem box6980_5_gram17_run16_eq : (box6980_5_gram17_run8.bind (run row6980Orientation.signs 2 0x32617251)) = box6980_5_gram17_run16 := by decide +kernel

private theorem box6980_5_gram17_run : box6980_5_gram15_right.bind (run row6980Orientation.signs 18 0x326172518270217072514270217082657483706376517251843165217183875381536153) = box6980_5_gram17_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x326172518270217072514270217082657483706376517251843165217183875381536153 box6980_5_gram17_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x3261725182702170725142702170826574837063 box6980_5_gram17_run8_eq (box6980_5_gram17_run16_eq))

private def box6980_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram17_run16 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box6980_5_gram17_left : Option (Grid 12) := box6980_5_gram17_leftRows.map Grid.ofRows
private theorem box6980_5_gram17_left_eq : splitChild? row6980Orientation.signs box6980_5_gram17_run16 0 0 3 4 (42361172280489) false = box6980_5_gram17_left := by decide +kernel

private def box6980_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram17_run16 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box6980_5_gram17_right : Option (Grid 12) := box6980_5_gram17_rightRows.map Grid.ofRows
private theorem box6980_5_gram17_right_eq : splitChild? row6980Orientation.signs box6980_5_gram17_run16 0 0 3 4 (42361172280489) true = box6980_5_gram17_right := by decide +kernel

private def box6980_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram17_left.bind (run row6980Orientation.signs 3 0xa071a1744031))).map Grid.toRows)
private def box6980_5_gram18_run0 : Option (Grid 12) := box6980_5_gram18_run0Rows.map Grid.ofRows
private theorem box6980_5_gram18_run0_eq : (box6980_5_gram17_left.bind (run row6980Orientation.signs 3 0xa071a1744031)) = box6980_5_gram18_run0 := by decide +kernel

private theorem box6980_5_gram18_run : box6980_5_gram17_left.bind (run row6980Orientation.signs 3 0xa071a1744031) = box6980_5_gram18_run0 :=
  box6980_5_gram18_run0_eq

private def box6980_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram18_run0 0 0 1 5 (-22607433221299) false).map Grid.toRows)
private def box6980_5_gram18_left : Option (Grid 12) := box6980_5_gram18_leftRows.map Grid.ofRows
private theorem box6980_5_gram18_left_eq : splitChild? row6980Orientation.signs box6980_5_gram18_run0 0 0 1 5 (-22607433221299) false = box6980_5_gram18_left := by decide +kernel

private def box6980_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram18_run0 0 0 1 5 (-22607433221299) true).map Grid.toRows)
private def box6980_5_gram18_right : Option (Grid 12) := box6980_5_gram18_rightRows.map Grid.ofRows
private theorem box6980_5_gram18_right_eq : splitChild? row6980Orientation.signs box6980_5_gram18_run0 0 0 1 5 (-22607433221299) true = box6980_5_gram18_right := by decide +kernel

private theorem box6980_5_gram19_run : box6980_5_gram18_left.bind (run row6980Orientation.signs 0 0x0) = box6980_5_gram18_left :=
  run_from_zero row6980Orientation.signs 0 box6980_5_gram18_left

private def box6980_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram18_left 0 0 3 5 (-91376734898315) false).map Grid.toRows)
private def box6980_5_gram19_left : Option (Grid 12) := box6980_5_gram19_leftRows.map Grid.ofRows
private theorem box6980_5_gram19_left_eq : splitChild? row6980Orientation.signs box6980_5_gram18_left 0 0 3 5 (-91376734898315) false = box6980_5_gram19_left := by decide +kernel

private def box6980_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram18_left 0 0 3 5 (-91376734898315) true).map Grid.toRows)
private def box6980_5_gram19_right : Option (Grid 12) := box6980_5_gram19_rightRows.map Grid.ofRows
private theorem box6980_5_gram19_right_eq : splitChild? row6980Orientation.signs box6980_5_gram18_left 0 0 3 5 (-91376734898315) true = box6980_5_gram19_right := by decide +kernel

private def box6980_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram19_left.bind (run row6980Orientation.signs 5 0x53818175718351838753))).map Grid.toRows)
private def box6980_5_gram20_run0 : Option (Grid 12) := box6980_5_gram20_run0Rows.map Grid.ofRows
private theorem box6980_5_gram20_run0_eq : (box6980_5_gram19_left.bind (run row6980Orientation.signs 5 0x53818175718351838753)) = box6980_5_gram20_run0 := by decide +kernel

private theorem box6980_5_gram20_run : box6980_5_gram19_left.bind (run row6980Orientation.signs 5 0x53818175718351838753) = box6980_5_gram20_run0 :=
  box6980_5_gram20_run0_eq

def box6980_5_gram20 : Tree 12 := .close 5 0x53818175718351838753
private theorem box6980_5_gram20_checked : box6980_5_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box6980_5_gram20_run (by decide +kernel)

private def box6980_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram19_right.bind (run row6980Orientation.signs 7 0x3185518331855183318551838153))).map Grid.toRows)
private def box6980_5_gram21_run0 : Option (Grid 12) := box6980_5_gram21_run0Rows.map Grid.ofRows
private theorem box6980_5_gram21_run0_eq : (box6980_5_gram19_right.bind (run row6980Orientation.signs 7 0x3185518331855183318551838153)) = box6980_5_gram21_run0 := by decide +kernel

private theorem box6980_5_gram21_run : box6980_5_gram19_right.bind (run row6980Orientation.signs 7 0x3185518331855183318551838153) = box6980_5_gram21_run0 :=
  box6980_5_gram21_run0_eq

def box6980_5_gram21 : Tree 12 := .close 7 0x3185518331855183318551838153
private theorem box6980_5_gram21_checked : box6980_5_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram21_run (by decide +kernel)

def box6980_5_gram19 : Tree 12 := .split 0 0x0 3 5 (-91376734898315) box6980_5_gram20 box6980_5_gram21
private theorem box6980_5_gram19_checked : box6980_5_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram19_run box6980_5_gram19_left_eq box6980_5_gram19_right_eq box6980_5_gram20_checked box6980_5_gram21_checked

private def box6980_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram18_right.bind (run row6980Orientation.signs 8 0xa65172518431542142308165a5716521a270217086737063615376517251))).map Grid.toRows)
private def box6980_5_gram22_run0 : Option (Grid 12) := box6980_5_gram22_run0Rows.map Grid.ofRows
private theorem box6980_5_gram22_run0_eq : (box6980_5_gram18_right.bind (run row6980Orientation.signs 8 0xa65172518431542142308165a5716521a270217086737063615376517251)) = box6980_5_gram22_run0 := by decide +kernel

private def box6980_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram22_run0.bind (run row6980Orientation.signs 7 0xa65172518431542142308165a571))).map Grid.toRows)
private def box6980_5_gram22_run8 : Option (Grid 12) := box6980_5_gram22_run8Rows.map Grid.ofRows
private theorem box6980_5_gram22_run8_eq : (box6980_5_gram22_run0.bind (run row6980Orientation.signs 7 0xa65172518431542142308165a571)) = box6980_5_gram22_run8 := by decide +kernel

private theorem box6980_5_gram22_run : box6980_5_gram18_right.bind (run row6980Orientation.signs 15 0xa65172518431542142308165a5716521a270217086737063615376517251) = box6980_5_gram22_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0xa65172518431542142308165a5716521a270217086737063615376517251 box6980_5_gram22_run0_eq (box6980_5_gram22_run8_eq)

private def box6980_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram22_run8 0 0 3 5 (-91376734898315) false).map Grid.toRows)
private def box6980_5_gram22_left : Option (Grid 12) := box6980_5_gram22_leftRows.map Grid.ofRows
private theorem box6980_5_gram22_left_eq : splitChild? row6980Orientation.signs box6980_5_gram22_run8 0 0 3 5 (-91376734898315) false = box6980_5_gram22_left := by decide +kernel

private def box6980_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram22_run8 0 0 3 5 (-91376734898315) true).map Grid.toRows)
private def box6980_5_gram22_right : Option (Grid 12) := box6980_5_gram22_rightRows.map Grid.ofRows
private theorem box6980_5_gram22_right_eq : splitChild? row6980Orientation.signs box6980_5_gram22_run8 0 0 3 5 (-91376734898315) true = box6980_5_gram22_right := by decide +kernel

private def box6980_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram22_left.bind (run row6980Orientation.signs 8 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571a27132617651a25172517431652182702170a174748371838753745361535431))).map Grid.toRows)
private def box6980_5_gram23_run0 : Option (Grid 12) := box6980_5_gram23_run0Rows.map Grid.ofRows
private theorem box6980_5_gram23_run0_eq : (box6980_5_gram22_left.bind (run row6980Orientation.signs 8 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571a27132617651a25172517431652182702170a174748371838753745361535431)) = box6980_5_gram23_run0 := by decide +kernel

private def box6980_5_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram23_run0.bind (run row6980Orientation.signs 8 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571a27132617651a2517251743165218270))).map Grid.toRows)
private def box6980_5_gram23_run8 : Option (Grid 12) := box6980_5_gram23_run8Rows.map Grid.ofRows
private theorem box6980_5_gram23_run8_eq : (box6980_5_gram23_run0.bind (run row6980Orientation.signs 8 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571a27132617651a2517251743165218270)) = box6980_5_gram23_run8 := by decide +kernel

private def box6980_5_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram23_run8.bind (run row6980Orientation.signs 8 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571))).map Grid.toRows)
private def box6980_5_gram23_run16 : Option (Grid 12) := box6980_5_gram23_run16Rows.map Grid.ofRows
private theorem box6980_5_gram23_run16_eq : (box6980_5_gram23_run8.bind (run row6980Orientation.signs 8 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571)) = box6980_5_gram23_run16 := by decide +kernel

private def box6980_5_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram23_run16.bind (run row6980Orientation.signs 6 0xa172a142a2412170423042a7))).map Grid.toRows)
private def box6980_5_gram23_run24 : Option (Grid 12) := box6980_5_gram23_run24Rows.map Grid.ofRows
private theorem box6980_5_gram23_run24_eq : (box6980_5_gram23_run16.bind (run row6980Orientation.signs 6 0xa172a142a2412170423042a7)) = box6980_5_gram23_run24 := by decide +kernel

private theorem box6980_5_gram23_run : box6980_5_gram22_left.bind (run row6980Orientation.signs 30 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571a27132617651a25172517431652182702170a174748371838753745361535431) = box6980_5_gram23_run24 :=
  run_from_eq row6980Orientation.signs 8 22 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571a27132617651a25172517431652182702170a174748371838753745361535431 box6980_5_gram23_run0_eq (run_from_eq row6980Orientation.signs 8 14 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571a27132617651a2517251743165218270 box6980_5_gram23_run8_eq (run_from_eq row6980Orientation.signs 8 6 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571 box6980_5_gram23_run16_eq (box6980_5_gram23_run24_eq)))

def box6980_5_gram23 : Tree 12 := .close 30 0xa172a142a2412170423042a7a2b6b286a165a67386737063a372a571a27132617651a25172517431652182702170a174748371838753745361535431
private theorem box6980_5_gram23_checked : box6980_5_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box6980_5_gram23_run (by decide +kernel)

private def box6980_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram22_right.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521a87082702170b586a176a1747483718386737063875376538153615360525031))).map Grid.toRows)
private def box6980_5_gram24_run0 : Option (Grid 12) := box6980_5_gram24_run0Rows.map Grid.ofRows
private theorem box6980_5_gram24_run0_eq : (box6980_5_gram22_right.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521a87082702170b586a176a1747483718386737063875376538153615360525031)) = box6980_5_gram24_run0 := by decide +kernel

private def box6980_5_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run0.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521a87082702170b586a176a17474837183))).map Grid.toRows)
private def box6980_5_gram24_run8 : Option (Grid 12) := box6980_5_gram24_run8Rows.map Grid.ofRows
private theorem box6980_5_gram24_run8_eq : (box6980_5_gram24_run0.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521a87082702170b586a176a17474837183)) = box6980_5_gram24_run8 := by decide +kernel

private def box6980_5_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run8.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521))).map Grid.toRows)
private def box6980_5_gram24_run16 : Option (Grid 12) := box6980_5_gram24_run16Rows.map Grid.ofRows
private theorem box6980_5_gram24_run16_eq : (box6980_5_gram24_run8.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521)) = box6980_5_gram24_run16 := by decide +kernel

private def box6980_5_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run16.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152))).map Grid.toRows)
private def box6980_5_gram24_run24 : Option (Grid 12) := box6980_5_gram24_run24Rows.map Grid.ofRows
private theorem box6980_5_gram24_run24_eq : (box6980_5_gram24_run16.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152)) = box6980_5_gram24_run24 := by decide +kernel

private def box6980_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run24.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376))).map Grid.toRows)
private def box6980_5_gram24_run32 : Option (Grid 12) := box6980_5_gram24_run32Rows.map Grid.ofRows
private theorem box6980_5_gram24_run32_eq : (box6980_5_gram24_run24.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376)) = box6980_5_gram24_run32 := by decide +kernel

private def box6980_5_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run32.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a2517251))).map Grid.toRows)
private def box6980_5_gram24_run40 : Option (Grid 12) := box6980_5_gram24_run40Rows.map Grid.ofRows
private theorem box6980_5_gram24_run40_eq : (box6980_5_gram24_run32.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a2517251)) = box6980_5_gram24_run40 := by decide +kernel

private def box6980_5_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run40.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372))).map Grid.toRows)
private def box6980_5_gram24_run48 : Option (Grid 12) := box6980_5_gram24_run48Rows.map Grid.ofRows
private theorem box6980_5_gram24_run48_eq : (box6980_5_gram24_run40.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372)) = box6980_5_gram24_run48 := by decide +kernel

private def box6980_5_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run48.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a87021704230))).map Grid.toRows)
private def box6980_5_gram24_run56 : Option (Grid 12) := box6980_5_gram24_run56Rows.map Grid.ofRows
private theorem box6980_5_gram24_run56_eq : (box6980_5_gram24_run48.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a87021704230)) = box6980_5_gram24_run56 := by decide +kernel

private def box6980_5_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run56.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571))).map Grid.toRows)
private def box6980_5_gram24_run64 : Option (Grid 12) := box6980_5_gram24_run64Rows.map Grid.ofRows
private theorem box6980_5_gram24_run64_eq : (box6980_5_gram24_run56.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571)) = box6980_5_gram24_run64 := by decide +kernel

private def box6980_5_gram24_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run64.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7))).map Grid.toRows)
private def box6980_5_gram24_run72 : Option (Grid 12) := box6980_5_gram24_run72Rows.map Grid.ofRows
private theorem box6980_5_gram24_run72_eq : (box6980_5_gram24_run64.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7)) = box6980_5_gram24_run72 := by decide +kernel

private def box6980_5_gram24_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram24_run72.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1))).map Grid.toRows)
private def box6980_5_gram24_run80 : Option (Grid 12) := box6980_5_gram24_run80Rows.map Grid.ofRows
private theorem box6980_5_gram24_run80_eq : (box6980_5_gram24_run72.bind (run row6980Orientation.signs 8 0x7421217042a7a2b671a474a2a172b2a1)) = box6980_5_gram24_run80 := by decide +kernel

private theorem box6980_5_gram24_run : box6980_5_gram22_right.bind (run row6980Orientation.signs 88 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521a87082702170b586a176a1747483718386737063875376538153615360525031) = box6980_5_gram24_run80 :=
  run_from_eq row6980Orientation.signs 8 80 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521a87082702170b586a176a1747483718386737063875376538153615360525031 box6980_5_gram24_run0_eq (run_from_eq row6980Orientation.signs 8 72 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521a87082702170b586a176a17474837183 box6980_5_gram24_run8_eq (run_from_eq row6980Orientation.signs 8 64 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521 box6980_5_gram24_run16_eq (run_from_eq row6980Orientation.signs 8 56 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152 box6980_5_gram24_run24_eq (run_from_eq row6980Orientation.signs 8 48 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376 box6980_5_gram24_run32_eq (run_from_eq row6980Orientation.signs 8 40 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a2517251 box6980_5_gram24_run40_eq (run_from_eq row6980Orientation.signs 8 32 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372 box6980_5_gram24_run48_eq (run_from_eq row6980Orientation.signs 8 24 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a87021704230 box6980_5_gram24_run56_eq (run_from_eq row6980Orientation.signs 8 16 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571 box6980_5_gram24_run64_eq (run_from_eq row6980Orientation.signs 8 8 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7 box6980_5_gram24_run72_eq (box6980_5_gram24_run80_eq))))))))))

def box6980_5_gram24 : Tree 12 := .close 88 0x7421217042a7a2b671a474a2a172b2a1a2714271a6517251742174a0217042a7a2b6a086b1a4a17474a2a172b2a1a571a271a651725160516521a8702170423042a7a2b6b286a086a176a8737653a372a0725072a571a271a071a651a251725132516521827021703210a2b6b286a376a176b165b1a4a17474837653b562b152a571a651725184317431803160316521a87082702170b586a176a1747483718386737063875376538153615360525031
private theorem box6980_5_gram24_checked : box6980_5_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram24_run (by decide +kernel)

def box6980_5_gram22 : Tree 12 := .split 15 0xa65172518431542142308165a5716521a270217086737063615376517251 3 5 (-91376734898315) box6980_5_gram23 box6980_5_gram24
private theorem box6980_5_gram22_checked : box6980_5_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box6980_5_gram22_run box6980_5_gram22_left_eq box6980_5_gram22_right_eq box6980_5_gram23_checked box6980_5_gram24_checked

def box6980_5_gram18 : Tree 12 := .split 3 0xa071a1744031 1 5 (-22607433221299) box6980_5_gram19 box6980_5_gram22
private theorem box6980_5_gram18_checked : box6980_5_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram18_run box6980_5_gram18_left_eq box6980_5_gram18_right_eq box6980_5_gram19_checked box6980_5_gram22_checked

private def box6980_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram17_right.bind (run row6980Orientation.signs 8 0x40988094907290529742423097859285954350439342324054984298938592859543954154989172954154989785917292719541978591729541549897859172927195415498978595415498954154989541745391439241543154214230938484314031))).map Grid.toRows)
private def box6980_5_gram25_run0 : Option (Grid 12) := box6980_5_gram25_run0Rows.map Grid.ofRows
private theorem box6980_5_gram25_run0_eq : (box6980_5_gram17_right.bind (run row6980Orientation.signs 8 0x40988094907290529742423097859285954350439342324054984298938592859543954154989172954154989785917292719541978591729541549897859172927195415498978595415498954154989541745391439241543154214230938484314031)) = box6980_5_gram25_run0 := by decide +kernel

private def box6980_5_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram25_run0.bind (run row6980Orientation.signs 8 0x409880949072905297424230978592859543504393423240549842989385928595439541549891729541549897859172927195419785917295415498978591729271954154989785954154989541549895417453))).map Grid.toRows)
private def box6980_5_gram25_run8 : Option (Grid 12) := box6980_5_gram25_run8Rows.map Grid.ofRows
private theorem box6980_5_gram25_run8_eq : (box6980_5_gram25_run0.bind (run row6980Orientation.signs 8 0x409880949072905297424230978592859543504393423240549842989385928595439541549891729541549897859172927195419785917295415498978591729271954154989785954154989541549895417453)) = box6980_5_gram25_run8 := by decide +kernel

private def box6980_5_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram25_run8.bind (run row6980Orientation.signs 8 0x4098809490729052974242309785928595435043934232405498429893859285954395415498917295415498978591729271954197859172954154989785917292719541))).map Grid.toRows)
private def box6980_5_gram25_run16 : Option (Grid 12) := box6980_5_gram25_run16Rows.map Grid.ofRows
private theorem box6980_5_gram25_run16_eq : (box6980_5_gram25_run8.bind (run row6980Orientation.signs 8 0x4098809490729052974242309785928595435043934232405498429893859285954395415498917295415498978591729271954197859172954154989785917292719541)) = box6980_5_gram25_run16 := by decide +kernel

private def box6980_5_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram25_run16.bind (run row6980Orientation.signs 8 0x40988094907290529742423097859285954350439342324054984298938592859543954154989172954154989785917292719541))).map Grid.toRows)
private def box6980_5_gram25_run24 : Option (Grid 12) := box6980_5_gram25_run24Rows.map Grid.ofRows
private theorem box6980_5_gram25_run24_eq : (box6980_5_gram25_run16.bind (run row6980Orientation.signs 8 0x40988094907290529742423097859285954350439342324054984298938592859543954154989172954154989785917292719541)) = box6980_5_gram25_run24 := by decide +kernel

private def box6980_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram25_run24.bind (run row6980Orientation.signs 8 0x409880949072905297424230978592859543504393423240549842989385928595439541))).map Grid.toRows)
private def box6980_5_gram25_run32 : Option (Grid 12) := box6980_5_gram25_run32Rows.map Grid.ofRows
private theorem box6980_5_gram25_run32_eq : (box6980_5_gram25_run24.bind (run row6980Orientation.signs 8 0x409880949072905297424230978592859543504393423240549842989385928595439541)) = box6980_5_gram25_run32 := by decide +kernel

private def box6980_5_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram25_run32.bind (run row6980Orientation.signs 8 0x4098809490729052974242309785928595435043))).map Grid.toRows)
private def box6980_5_gram25_run40 : Option (Grid 12) := box6980_5_gram25_run40Rows.map Grid.ofRows
private theorem box6980_5_gram25_run40_eq : (box6980_5_gram25_run32.bind (run row6980Orientation.signs 8 0x4098809490729052974242309785928595435043)) = box6980_5_gram25_run40 := by decide +kernel

private def box6980_5_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram25_run40.bind (run row6980Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box6980_5_gram25_run48 : Option (Grid 12) := box6980_5_gram25_run48Rows.map Grid.ofRows
private theorem box6980_5_gram25_run48_eq : (box6980_5_gram25_run40.bind (run row6980Orientation.signs 2 0x40988094)) = box6980_5_gram25_run48 := by decide +kernel

private theorem box6980_5_gram25_run : box6980_5_gram17_right.bind (run row6980Orientation.signs 50 0x40988094907290529742423097859285954350439342324054984298938592859543954154989172954154989785917292719541978591729541549897859172927195415498978595415498954154989541745391439241543154214230938484314031) = box6980_5_gram25_run48 :=
  run_from_eq row6980Orientation.signs 8 42 0x40988094907290529742423097859285954350439342324054984298938592859543954154989172954154989785917292719541978591729541549897859172927195415498978595415498954154989541745391439241543154214230938484314031 box6980_5_gram25_run0_eq (run_from_eq row6980Orientation.signs 8 34 0x409880949072905297424230978592859543504393423240549842989385928595439541549891729541549897859172927195419785917295415498978591729271954154989785954154989541549895417453 box6980_5_gram25_run8_eq (run_from_eq row6980Orientation.signs 8 26 0x4098809490729052974242309785928595435043934232405498429893859285954395415498917295415498978591729271954197859172954154989785917292719541 box6980_5_gram25_run16_eq (run_from_eq row6980Orientation.signs 8 18 0x40988094907290529742423097859285954350439342324054984298938592859543954154989172954154989785917292719541 box6980_5_gram25_run24_eq (run_from_eq row6980Orientation.signs 8 10 0x409880949072905297424230978592859543504393423240549842989385928595439541 box6980_5_gram25_run32_eq (run_from_eq row6980Orientation.signs 8 2 0x4098809490729052974242309785928595435043 box6980_5_gram25_run40_eq (box6980_5_gram25_run48_eq))))))

def box6980_5_gram25 : Tree 12 := .close 50 0x40988094907290529742423097859285954350439342324054984298938592859543954154989172954154989785917292719541978591729541549897859172927195415498978595415498954154989541745391439241543154214230938484314031
private theorem box6980_5_gram25_checked : box6980_5_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram25_run (by decide +kernel)

def box6980_5_gram17 : Tree 12 := .split 18 0x326172518270217072514270217082657483706376517251843165217183875381536153 3 4 (42361172280489) box6980_5_gram18 box6980_5_gram25
private theorem box6980_5_gram17_checked : box6980_5_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box6980_5_gram17_run box6980_5_gram17_left_eq box6980_5_gram17_right_eq box6980_5_gram18_checked box6980_5_gram25_checked

def box6980_5_gram15 : Tree 12 := .split 2 0x42105361 3 5 (-105078082400317) box6980_5_gram16 box6980_5_gram17
private theorem box6980_5_gram15_checked : box6980_5_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram15_run box6980_5_gram15_left_eq box6980_5_gram15_right_eq box6980_5_gram16_checked box6980_5_gram17_checked

private def box6980_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram14_right.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b15271525361765172517421217042107063615371525361765172512170b586706361535361765172516521))).map Grid.toRows)
private def box6980_5_gram26_run0 : Option (Grid 12) := box6980_5_gram26_run0Rows.map Grid.ofRows
private theorem box6980_5_gram26_run0_eq : (box6980_5_gram14_right.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b15271525361765172517421217042107063615371525361765172512170b586706361535361765172516521)) = box6980_5_gram26_run0 := by decide +kernel

private def box6980_5_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run0.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b1527152536176517251742121704210706361537152536176517251))).map Grid.toRows)
private def box6980_5_gram26_run8 : Option (Grid 12) := box6980_5_gram26_run8Rows.map Grid.ofRows
private theorem box6980_5_gram26_run8_eq : (box6980_5_gram26_run0.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b1527152536176517251742121704210706361537152536176517251)) = box6980_5_gram26_run8 := by decide +kernel

private def box6980_5_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run8.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b15271525361765172517421))).map Grid.toRows)
private def box6980_5_gram26_run16 : Option (Grid 12) := box6980_5_gram26_run16Rows.map Grid.ofRows
private theorem box6980_5_gram26_run16_eq : (box6980_5_gram26_run8.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b15271525361765172517421)) = box6980_5_gram26_run16 := by decide +kernel

private def box6980_5_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run16.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a1747063615371525361765172512170))).map Grid.toRows)
private def box6980_5_gram26_run24 : Option (Grid 12) := box6980_5_gram26_run24Rows.map Grid.ofRows
private theorem box6980_5_gram26_run24_eq : (box6980_5_gram26_run16.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a1747063615371525361765172512170)) = box6980_5_gram26_run24 := by decide +kernel

private def box6980_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run24.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170))).map Grid.toRows)
private def box6980_5_gram26_run32 : Option (Grid 12) := box6980_5_gram26_run32Rows.map Grid.ofRows
private theorem box6980_5_gram26_run32_eq : (box6980_5_gram26_run24.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170)) = box6980_5_gram26_run32 := by decide +kernel

private def box6980_5_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run32.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a27042702170))).map Grid.toRows)
private def box6980_5_gram26_run40 : Option (Grid 12) := box6980_5_gram26_run40Rows.map Grid.ofRows
private theorem box6980_5_gram26_run40_eq : (box6980_5_gram26_run32.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a27042702170)) = box6980_5_gram26_run40 := by decide +kernel

private def box6980_5_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run40.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a174706371527251762174212170706387536153715253617251762121704230))).map Grid.toRows)
private def box6980_5_gram26_run48 : Option (Grid 12) := box6980_5_gram26_run48Rows.map Grid.ofRows
private theorem box6980_5_gram26_run48_eq : (box6980_5_gram26_run40.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a174706371527251762174212170706387536153715253617251762121704230)) = box6980_5_gram26_run48 := by decide +kernel

private def box6980_5_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run48.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a1747063715272517621742121707063))).map Grid.toRows)
private def box6980_5_gram26_run56 : Option (Grid 12) := box6980_5_gram26_run56Rows.map Grid.ofRows
private theorem box6980_5_gram26_run56_eq : (box6980_5_gram26_run48.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a1747063715272517621742121707063)) = box6980_5_gram26_run56 := by decide +kernel

private def box6980_5_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run56.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170))).map Grid.toRows)
private def box6980_5_gram26_run64 : Option (Grid 12) := box6980_5_gram26_run64Rows.map Grid.ofRows
private theorem box6980_5_gram26_run64_eq : (box6980_5_gram26_run56.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170)) = box6980_5_gram26_run64 := by decide +kernel

private def box6980_5_gram26_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run64.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170))).map Grid.toRows)
private def box6980_5_gram26_run72 : Option (Grid 12) := box6980_5_gram26_run72Rows.map Grid.ofRows
private theorem box6980_5_gram26_run72_eq : (box6980_5_gram26_run64.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170)) = box6980_5_gram26_run72 := by decide +kernel

private def box6980_5_gram26_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run72.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a251))).map Grid.toRows)
private def box6980_5_gram26_run80 : Option (Grid 12) := box6980_5_gram26_run80Rows.map Grid.ofRows
private theorem box6980_5_gram26_run80_eq : (box6980_5_gram26_run72.bind (run row6980Orientation.signs 8 0xa1747063715232617251325176217421217070637152a251)) = box6980_5_gram26_run80 := by decide +kernel

private def box6980_5_gram26_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_run80.bind (run row6980Orientation.signs 4 0xa174706371523261))).map Grid.toRows)
private def box6980_5_gram26_run88 : Option (Grid 12) := box6980_5_gram26_run88Rows.map Grid.ofRows
private theorem box6980_5_gram26_run88_eq : (box6980_5_gram26_run80.bind (run row6980Orientation.signs 4 0xa174706371523261)) = box6980_5_gram26_run88 := by decide +kernel

private theorem box6980_5_gram26_run : box6980_5_gram14_right.bind (run row6980Orientation.signs 92 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b15271525361765172517421217042107063615371525361765172512170b586706361535361765172516521) = box6980_5_gram26_run88 :=
  run_from_eq row6980Orientation.signs 8 84 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b15271525361765172517421217042107063615371525361765172512170b586706361535361765172516521 box6980_5_gram26_run0_eq (run_from_eq row6980Orientation.signs 8 76 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b1527152536176517251742121704210706361537152536176517251 box6980_5_gram26_run8_eq (run_from_eq row6980Orientation.signs 8 68 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b15271525361765172517421 box6980_5_gram26_run16_eq (run_from_eq row6980Orientation.signs 8 60 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a1747063615371525361765172512170 box6980_5_gram26_run24_eq (run_from_eq row6980Orientation.signs 8 52 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170 box6980_5_gram26_run32_eq (run_from_eq row6980Orientation.signs 8 44 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a27042702170 box6980_5_gram26_run40_eq (run_from_eq row6980Orientation.signs 8 36 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a174706371527251762174212170706387536153715253617251762121704230 box6980_5_gram26_run48_eq (run_from_eq row6980Orientation.signs 8 28 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a1747063715272517621742121707063 box6980_5_gram26_run56_eq (run_from_eq row6980Orientation.signs 8 20 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170 box6980_5_gram26_run64_eq (run_from_eq row6980Orientation.signs 8 12 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170 box6980_5_gram26_run72_eq (run_from_eq row6980Orientation.signs 8 4 0xa1747063715232617251325176217421217070637152a251 box6980_5_gram26_run80_eq (box6980_5_gram26_run88_eq)))))))))))

private def box6980_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram26_run88 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box6980_5_gram26_left : Option (Grid 12) := box6980_5_gram26_leftRows.map Grid.ofRows
private theorem box6980_5_gram26_left_eq : splitChild? row6980Orientation.signs box6980_5_gram26_run88 0 0 3 4 (42361172280489) false = box6980_5_gram26_left := by decide +kernel

private def box6980_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram26_run88 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box6980_5_gram26_right : Option (Grid 12) := box6980_5_gram26_rightRows.map Grid.ofRows
private theorem box6980_5_gram26_right_eq : splitChild? row6980Orientation.signs box6980_5_gram26_run88 0 0 3 4 (42361172280489) true = box6980_5_gram26_right := by decide +kernel

private def box6980_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_left.bind (run row6980Orientation.signs 8 0xa376a6517651a571a174743140316521))).map Grid.toRows)
private def box6980_5_gram27_run0 : Option (Grid 12) := box6980_5_gram27_run0Rows.map Grid.ofRows
private theorem box6980_5_gram27_run0_eq : (box6980_5_gram26_left.bind (run row6980Orientation.signs 8 0xa376a6517651a571a174743140316521)) = box6980_5_gram27_run0 := by decide +kernel

private theorem box6980_5_gram27_run : box6980_5_gram26_left.bind (run row6980Orientation.signs 8 0xa376a6517651a571a174743140316521) = box6980_5_gram27_run0 :=
  box6980_5_gram27_run0_eq

private def box6980_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram27_run0 0 0 3 5 (-93778101542626) false).map Grid.toRows)
private def box6980_5_gram27_left : Option (Grid 12) := box6980_5_gram27_leftRows.map Grid.ofRows
private theorem box6980_5_gram27_left_eq : splitChild? row6980Orientation.signs box6980_5_gram27_run0 0 0 3 5 (-93778101542626) false = box6980_5_gram27_left := by decide +kernel

private def box6980_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram27_run0 0 0 3 5 (-93778101542626) true).map Grid.toRows)
private def box6980_5_gram27_right : Option (Grid 12) := box6980_5_gram27_rightRows.map Grid.ofRows
private theorem box6980_5_gram27_right_eq : splitChild? row6980Orientation.signs box6980_5_gram27_run0 0 0 3 5 (-93778101542626) true = box6980_5_gram27_right := by decide +kernel

private def box6980_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram27_left.bind (run row6980Orientation.signs 8 0x71a4a17272517431a2b6b286718386738273516387533251))).map Grid.toRows)
private def box6980_5_gram28_run0 : Option (Grid 12) := box6980_5_gram28_run0Rows.map Grid.ofRows
private theorem box6980_5_gram28_run0_eq : (box6980_5_gram27_left.bind (run row6980Orientation.signs 8 0x71a4a17272517431a2b6b286718386738273516387533251)) = box6980_5_gram28_run0 := by decide +kernel

private def box6980_5_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram28_run0.bind (run row6980Orientation.signs 4 0x71a4a17272517431))).map Grid.toRows)
private def box6980_5_gram28_run8 : Option (Grid 12) := box6980_5_gram28_run8Rows.map Grid.ofRows
private theorem box6980_5_gram28_run8_eq : (box6980_5_gram28_run0.bind (run row6980Orientation.signs 4 0x71a4a17272517431)) = box6980_5_gram28_run8 := by decide +kernel

private theorem box6980_5_gram28_run : box6980_5_gram27_left.bind (run row6980Orientation.signs 12 0x71a4a17272517431a2b6b286718386738273516387533251) = box6980_5_gram28_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x71a4a17272517431a2b6b286718386738273516387533251 box6980_5_gram28_run0_eq (box6980_5_gram28_run8_eq)

def box6980_5_gram28 : Tree 12 := .close 12 0x71a4a17272517431a2b6b286718386738273516387533251
private theorem box6980_5_gram28_checked : box6980_5_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box6980_5_gram28_run (by decide +kernel)

private def box6980_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram27_right.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261725132512170a2b6b286a1748673706387537653615371527421827021704230))).map Grid.toRows)
private def box6980_5_gram29_run0 : Option (Grid 12) := box6980_5_gram29_run0Rows.map Grid.ofRows
private theorem box6980_5_gram29_run0_eq : (box6980_5_gram27_right.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261725132512170a2b6b286a1748673706387537653615371527421827021704230)) = box6980_5_gram29_run0 := by decide +kernel

private def box6980_5_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram29_run0.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261725132512170a2b6b286a17486737063))).map Grid.toRows)
private def box6980_5_gram29_run8 : Option (Grid 12) := box6980_5_gram29_run8Rows.map Grid.ofRows
private theorem box6980_5_gram29_run8_eq : (box6980_5_gram29_run0.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261725132512170a2b6b286a17486737063)) = box6980_5_gram29_run8 := by decide +kernel

private def box6980_5_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram29_run8.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261))).map Grid.toRows)
private def box6980_5_gram29_run16 : Option (Grid 12) := box6980_5_gram29_run16Rows.map Grid.ofRows
private theorem box6980_5_gram29_run16_eq : (box6980_5_gram29_run8.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261)) = box6980_5_gram29_run16 := by decide +kernel

private def box6980_5_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram29_run16.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170))).map Grid.toRows)
private def box6980_5_gram29_run24 : Option (Grid 12) := box6980_5_gram29_run24Rows.map Grid.ofRows
private theorem box6980_5_gram29_run24_eq : (box6980_5_gram29_run16.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170)) = box6980_5_gram29_run24 := by decide +kernel

private def box6980_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram29_run24.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152))).map Grid.toRows)
private def box6980_5_gram29_run32 : Option (Grid 12) := box6980_5_gram29_run32Rows.map Grid.ofRows
private theorem box6980_5_gram29_run32_eq : (box6980_5_gram29_run24.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152)) = box6980_5_gram29_run32 := by decide +kernel

private def box6980_5_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram29_run32.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a651))).map Grid.toRows)
private def box6980_5_gram29_run40 : Option (Grid 12) := box6980_5_gram29_run40Rows.map Grid.ofRows
private theorem box6980_5_gram29_run40_eq : (box6980_5_gram29_run32.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a651)) = box6980_5_gram29_run40 := by decide +kernel

private def box6980_5_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram29_run40.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170))).map Grid.toRows)
private def box6980_5_gram29_run48 : Option (Grid 12) := box6980_5_gram29_run48Rows.map Grid.ofRows
private theorem box6980_5_gram29_run48_eq : (box6980_5_gram29_run40.bind (run row6980Orientation.signs 8 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170)) = box6980_5_gram29_run48 := by decide +kernel

private def box6980_5_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram29_run48.bind (run row6980Orientation.signs 6 0x71a4a17272517421217042a7))).map Grid.toRows)
private def box6980_5_gram29_run56 : Option (Grid 12) := box6980_5_gram29_run56Rows.map Grid.ofRows
private theorem box6980_5_gram29_run56_eq : (box6980_5_gram29_run48.bind (run row6980Orientation.signs 6 0x71a4a17272517421217042a7)) = box6980_5_gram29_run56 := by decide +kernel

private theorem box6980_5_gram29_run : box6980_5_gram27_right.bind (run row6980Orientation.signs 62 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261725132512170a2b6b286a1748673706387537653615371527421827021704230) = box6980_5_gram29_run56 :=
  run_from_eq row6980Orientation.signs 8 54 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261725132512170a2b6b286a1748673706387537653615371527421827021704230 box6980_5_gram29_run0_eq (run_from_eq row6980Orientation.signs 8 46 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261725132512170a2b6b286a17486737063 box6980_5_gram29_run8_eq (run_from_eq row6980Orientation.signs 8 38 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261 box6980_5_gram29_run16_eq (run_from_eq row6980Orientation.signs 8 30 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170 box6980_5_gram29_run24_eq (run_from_eq row6980Orientation.signs 8 22 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152 box6980_5_gram29_run32_eq (run_from_eq row6980Orientation.signs 8 14 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a651 box6980_5_gram29_run40_eq (run_from_eq row6980Orientation.signs 8 6 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170 box6980_5_gram29_run48_eq (box6980_5_gram29_run56_eq)))))))

def box6980_5_gram29 : Tree 12 := .close 62 0x71a4a17272517421217042a7a2b67152b2a1a271a651725174312170a2b6b165b1a4a174a172b5627152a6517251743174a02170a2b6b286a0867152a571a071a65172516521a87082702170a873a372a0727152a571a271a0713261725132512170a2b6b286a1748673706387537653615371527421827021704230
private theorem box6980_5_gram29_checked : box6980_5_gram29.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram29_run (by decide +kernel)

def box6980_5_gram27 : Tree 12 := .split 8 0xa376a6517651a571a174743140316521 3 5 (-93778101542626) box6980_5_gram28 box6980_5_gram29
private theorem box6980_5_gram27_checked : box6980_5_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram27_run box6980_5_gram27_left_eq box6980_5_gram27_right_eq box6980_5_gram28_checked box6980_5_gram29_checked

private def box6980_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram26_right.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651725160515431762165218270217074305086a174867370635072715274325432a5713261725132514231403176212170))).map Grid.toRows)
private def box6980_5_gram30_run0 : Option (Grid 12) := box6980_5_gram30_run0Rows.map Grid.ofRows
private theorem box6980_5_gram30_run0_eq : (box6980_5_gram26_right.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651725160515431762165218270217074305086a174867370635072715274325432a5713261725132514231403176212170)) = box6980_5_gram30_run0 := by decide +kernel

private def box6980_5_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run0.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651725160515431762165218270217074305086a174867370635072715274325432))).map Grid.toRows)
private def box6980_5_gram30_run8 : Option (Grid 12) := box6980_5_gram30_run8Rows.map Grid.ofRows
private theorem box6980_5_gram30_run8_eq : (box6980_5_gram30_run0.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651725160515431762165218270217074305086a174867370635072715274325432)) = box6980_5_gram30_run8 := by decide +kernel

private def box6980_5_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run8.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a65172516051543176216521827021707430))).map Grid.toRows)
private def box6980_5_gram30_run16 : Option (Grid 12) := box6980_5_gram30_run16Rows.map Grid.ofRows
private theorem box6980_5_gram30_run16_eq : (box6980_5_gram30_run8.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a65172516051543176216521827021707430)) = box6980_5_gram30_run16 := by decide +kernel

private def box6980_5_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run16.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651))).map Grid.toRows)
private def box6980_5_gram30_run24 : Option (Grid 12) := box6980_5_gram30_run24Rows.map Grid.ofRows
private theorem box6980_5_gram30_run24_eq : (box6980_5_gram30_run16.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651)) = box6980_5_gram30_run24 := by decide +kernel

private def box6980_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run24.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b2865086))).map Grid.toRows)
private def box6980_5_gram30_run32 : Option (Grid 12) := box6980_5_gram30_run32Rows.map Grid.ofRows
private theorem box6980_5_gram30_run32_eq : (box6980_5_gram30_run24.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b2865086)) = box6980_5_gram30_run32 := by decide +kernel

private def box6980_5_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run32.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a6517251605184317621))).map Grid.toRows)
private def box6980_5_gram30_run40 : Option (Grid 12) := box6980_5_gram30_run40Rows.map Grid.ofRows
private theorem box6980_5_gram30_run40_eq : (box6980_5_gram30_run32.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a6517251605184317621)) = box6980_5_gram30_run40 := by decide +kernel

private def box6980_5_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run40.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b562))).map Grid.toRows)
private def box6980_5_gram30_run48 : Option (Grid 12) := box6980_5_gram30_run48Rows.map Grid.ofRows
private theorem box6980_5_gram30_run48_eq : (box6980_5_gram30_run40.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b562)) = box6980_5_gram30_run48 := by decide +kernel

private def box6980_5_gram30_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run48.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086))).map Grid.toRows)
private def box6980_5_gram30_run56 : Option (Grid 12) := box6980_5_gram30_run56Rows.map Grid.ofRows
private theorem box6980_5_gram30_run56_eq : (box6980_5_gram30_run48.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086)) = box6980_5_gram30_run56 := by decide +kernel

private def box6980_5_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run56.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170))).map Grid.toRows)
private def box6980_5_gram30_run64 : Option (Grid 12) := box6980_5_gram30_run64Rows.map Grid.ofRows
private theorem box6980_5_gram30_run64_eq : (box6980_5_gram30_run56.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170)) = box6980_5_gram30_run64 := by decide +kernel

private def box6980_5_gram30_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run64.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a651))).map Grid.toRows)
private def box6980_5_gram30_run72 : Option (Grid 12) := box6980_5_gram30_run72Rows.map Grid.ofRows
private theorem box6980_5_gram30_run72_eq : (box6980_5_gram30_run64.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a651)) = box6980_5_gram30_run72 := by decide +kernel

private def box6980_5_gram30_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run72.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063))).map Grid.toRows)
private def box6980_5_gram30_run80 : Option (Grid 12) := box6980_5_gram30_run80Rows.map Grid.ofRows
private theorem box6980_5_gram30_run80_eq : (box6980_5_gram30_run72.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063)) = box6980_5_gram30_run80 := by decide +kernel

private def box6980_5_gram30_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run80.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430))).map Grid.toRows)
private def box6980_5_gram30_run88 : Option (Grid 12) := box6980_5_gram30_run88Rows.map Grid.ofRows
private theorem box6980_5_gram30_run88_eq : (box6980_5_gram30_run80.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430)) = box6980_5_gram30_run88 := by decide +kernel

private def box6980_5_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run88.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651))).map Grid.toRows)
private def box6980_5_gram30_run96 : Option (Grid 12) := box6980_5_gram30_run96Rows.map Grid.ofRows
private theorem box6980_5_gram30_run96_eq : (box6980_5_gram30_run88.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651)) = box6980_5_gram30_run96 := by decide +kernel

private def box6980_5_gram30_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run96.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063))).map Grid.toRows)
private def box6980_5_gram30_run104 : Option (Grid 12) := box6980_5_gram30_run104Rows.map Grid.ofRows
private theorem box6980_5_gram30_run104_eq : (box6980_5_gram30_run96.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063)) = box6980_5_gram30_run104 := by decide +kernel

private def box6980_5_gram30_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run104.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a0))).map Grid.toRows)
private def box6980_5_gram30_run112 : Option (Grid 12) := box6980_5_gram30_run112Rows.map Grid.ofRows
private theorem box6980_5_gram30_run112_eq : (box6980_5_gram30_run104.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a0)) = box6980_5_gram30_run112 := by decide +kernel

private def box6980_5_gram30_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram30_run112.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063))).map Grid.toRows)
private def box6980_5_gram30_run120 : Option (Grid 12) := box6980_5_gram30_run120Rows.map Grid.ofRows
private theorem box6980_5_gram30_run120_eq : (box6980_5_gram30_run112.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702170a1747063)) = box6980_5_gram30_run120 := by decide +kernel

private theorem box6980_5_gram30_run : box6980_5_gram26_right.bind (run row6980Orientation.signs 128 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651725160515431762165218270217074305086a174867370635072715274325432a5713261725132514231403176212170) = box6980_5_gram30_run120 :=
  run_from_eq row6980Orientation.signs 8 120 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651725160515431762165218270217074305086a174867370635072715274325432a5713261725132514231403176212170 box6980_5_gram30_run0_eq (run_from_eq row6980Orientation.signs 8 112 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651725160515431762165218270217074305086a174867370635072715274325432 box6980_5_gram30_run8_eq (run_from_eq row6980Orientation.signs 8 104 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a65172516051543176216521827021707430 box6980_5_gram30_run16_eq (run_from_eq row6980Orientation.signs 8 96 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651 box6980_5_gram30_run24_eq (run_from_eq row6980Orientation.signs 8 88 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b2865086 box6980_5_gram30_run32_eq (run_from_eq row6980Orientation.signs 8 80 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a6517251605184317621 box6980_5_gram30_run40_eq (run_from_eq row6980Orientation.signs 8 72 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b562 box6980_5_gram30_run48_eq (run_from_eq row6980Orientation.signs 8 64 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086 box6980_5_gram30_run56_eq (run_from_eq row6980Orientation.signs 8 56 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170 box6980_5_gram30_run64_eq (run_from_eq row6980Orientation.signs 8 48 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a651 box6980_5_gram30_run72_eq (run_from_eq row6980Orientation.signs 8 40 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063 box6980_5_gram30_run80_eq (run_from_eq row6980Orientation.signs 8 32 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430 box6980_5_gram30_run88_eq (run_from_eq row6980Orientation.signs 8 24 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651 box6980_5_gram30_run96_eq (run_from_eq row6980Orientation.signs 8 16 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063 box6980_5_gram30_run104_eq (run_from_eq row6980Orientation.signs 8 8 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a0 box6980_5_gram30_run112_eq (box6980_5_gram30_run120_eq)))))))))))))))

def box6980_5_gram30 : Tree 12 := .close 128 0x654164baa6516521b4702170a1747063b0627152b2a1a571a2717251762174a02170a2b6a086b165b1a4a17486737063a172b5627152b2a1a271a071b461a651725176216521a8702170a84074306430a2b6b286a086b165b1a4a17486737063a172a072b5627152a571a071b461a65172516051843176216521a87082702170a8407430643064baa2b6b586b2865086b1658165a17486737063a0725072b5627152a571a071a65172516051843176216521827021707430a2b6b586b28650868165a1748673706350727152a571a651725160515431762165218270217074305086a174867370635072715274325432a5713261725132514231403176212170
private theorem box6980_5_gram30_checked : box6980_5_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram30_run (by decide +kernel)

def box6980_5_gram26 : Tree 12 := .split 92 0xa1747063715232617251325176217421217070637152a25172517621217070637152725176212170423070637152a5713261725176212170a17470637152725176217421217070638753615371525361725176212170423070636153715276517251a2704270217070637152a07153613261765172512170a174706361537152536176517251217070636153b15271525361765172517421217042107063615371525361765172512170b586706361535361765172516521 3 4 (42361172280489) box6980_5_gram27 box6980_5_gram30
private theorem box6980_5_gram26_checked : box6980_5_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box6980_5_gram26_run box6980_5_gram26_left_eq box6980_5_gram26_right_eq box6980_5_gram27_checked box6980_5_gram30_checked

def box6980_5_gram14 : Tree 12 := .split 1 0x4031 1 5 (-6726837137833) box6980_5_gram15 box6980_5_gram26
private theorem box6980_5_gram14_checked : box6980_5_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram14_run box6980_5_gram14_left_eq box6980_5_gram14_right_eq box6980_5_gram15_checked box6980_5_gram26_checked

private def box6980_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram13_right.bind (run row6980Orientation.signs 5 0xa1747430421064314031))).map Grid.toRows)
private def box6980_5_gram31_run0 : Option (Grid 12) := box6980_5_gram31_run0Rows.map Grid.ofRows
private theorem box6980_5_gram31_run0_eq : (box6980_5_gram13_right.bind (run row6980Orientation.signs 5 0xa1747430421064314031)) = box6980_5_gram31_run0 := by decide +kernel

private theorem box6980_5_gram31_run : box6980_5_gram13_right.bind (run row6980Orientation.signs 5 0xa1747430421064314031) = box6980_5_gram31_run0 :=
  box6980_5_gram31_run0_eq

private def box6980_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram31_run0 0 0 1 5 (-6726837137833) false).map Grid.toRows)
private def box6980_5_gram31_left : Option (Grid 12) := box6980_5_gram31_leftRows.map Grid.ofRows
private theorem box6980_5_gram31_left_eq : splitChild? row6980Orientation.signs box6980_5_gram31_run0 0 0 1 5 (-6726837137833) false = box6980_5_gram31_left := by decide +kernel

private def box6980_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram31_run0 0 0 1 5 (-6726837137833) true).map Grid.toRows)
private def box6980_5_gram31_right : Option (Grid 12) := box6980_5_gram31_rightRows.map Grid.ofRows
private theorem box6980_5_gram31_right_eq : splitChild? row6980Orientation.signs box6980_5_gram31_run0 0 0 1 5 (-6726837137833) true = box6980_5_gram31_right := by decide +kernel

private def box6980_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram31_left.bind (run row6980Orientation.signs 8 0x60323261324142988265927172519241843182702170816591847251843165212170816586737063765172516521))).map Grid.toRows)
private def box6980_5_gram32_run0 : Option (Grid 12) := box6980_5_gram32_run0Rows.map Grid.ofRows
private theorem box6980_5_gram32_run0_eq : (box6980_5_gram31_left.bind (run row6980Orientation.signs 8 0x60323261324142988265927172519241843182702170816591847251843165212170816586737063765172516521)) = box6980_5_gram32_run0 := by decide +kernel

private def box6980_5_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram32_run0.bind (run row6980Orientation.signs 8 0x603232613241429882659271725192418431827021708165918472518431))).map Grid.toRows)
private def box6980_5_gram32_run8 : Option (Grid 12) := box6980_5_gram32_run8Rows.map Grid.ofRows
private theorem box6980_5_gram32_run8_eq : (box6980_5_gram32_run0.bind (run row6980Orientation.signs 8 0x603232613241429882659271725192418431827021708165918472518431)) = box6980_5_gram32_run8 := by decide +kernel

private def box6980_5_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram32_run8.bind (run row6980Orientation.signs 7 0x6032326132414298826592717251))).map Grid.toRows)
private def box6980_5_gram32_run16 : Option (Grid 12) := box6980_5_gram32_run16Rows.map Grid.ofRows
private theorem box6980_5_gram32_run16_eq : (box6980_5_gram32_run8.bind (run row6980Orientation.signs 7 0x6032326132414298826592717251)) = box6980_5_gram32_run16 := by decide +kernel

private theorem box6980_5_gram32_run : box6980_5_gram31_left.bind (run row6980Orientation.signs 23 0x60323261324142988265927172519241843182702170816591847251843165212170816586737063765172516521) = box6980_5_gram32_run16 :=
  run_from_eq row6980Orientation.signs 8 15 0x60323261324142988265927172519241843182702170816591847251843165212170816586737063765172516521 box6980_5_gram32_run0_eq (run_from_eq row6980Orientation.signs 8 7 0x603232613241429882659271725192418431827021708165918472518431 box6980_5_gram32_run8_eq (box6980_5_gram32_run16_eq))

def box6980_5_gram32 : Tree 12 := .close 23 0x60323261324142988265927172519241843182702170816591847251843165212170816586737063765172516521
private theorem box6980_5_gram32_checked : box6980_5_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box6980_5_gram32_run (by decide +kernel)

private def box6980_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram31_right.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651725132516051652182702170b2868673706361535072a5715471536176517251))).map Grid.toRows)
private def box6980_5_gram33_run0 : Option (Grid 12) := box6980_5_gram33_run0Rows.map Grid.ofRows
private theorem box6980_5_gram33_run0_eq : (box6980_5_gram31_right.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651725132516051652182702170b2868673706361535072a5715471536176517251)) = box6980_5_gram33_run0 := by decide +kernel

private def box6980_5_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram33_run0.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651725132516051652182702170b2868673))).map Grid.toRows)
private def box6980_5_gram33_run8 : Option (Grid 12) := box6980_5_gram33_run8Rows.map Grid.ofRows
private theorem box6980_5_gram33_run8_eq : (box6980_5_gram33_run0.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651725132516051652182702170b2868673)) = box6980_5_gram33_run8 := by decide +kernel

private def box6980_5_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram33_run8.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651))).map Grid.toRows)
private def box6980_5_gram33_run16 : Option (Grid 12) := box6980_5_gram33_run16Rows.map Grid.ofRows
private theorem box6980_5_gram33_run16_eq : (box6980_5_gram33_run8.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651)) = box6980_5_gram33_run16 := by decide +kernel

private def box6980_5_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram33_run16.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b0868673))).map Grid.toRows)
private def box6980_5_gram33_run24 : Option (Grid 12) := box6980_5_gram33_run24Rows.map Grid.ofRows
private theorem box6980_5_gram33_run24_eq : (box6980_5_gram33_run16.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b0868673)) = box6980_5_gram33_run24 := by decide +kernel

private def box6980_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram33_run24.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a5715431))).map Grid.toRows)
private def box6980_5_gram33_run32 : Option (Grid 12) := box6980_5_gram33_run32Rows.map Grid.ofRows
private theorem box6980_5_gram33_run32_eq : (box6980_5_gram33_run24.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a5715431)) = box6980_5_gram33_run32 := by decide +kernel

private def box6980_5_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram33_run32.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba))).map Grid.toRows)
private def box6980_5_gram33_run40 : Option (Grid 12) := box6980_5_gram33_run40Rows.map Grid.ofRows
private theorem box6980_5_gram33_run40_eq : (box6980_5_gram33_run32.bind (run row6980Orientation.signs 8 0x6240642064ba42989285826595645461a651645160518431b470827064ba)) = box6980_5_gram33_run40 := by decide +kernel

private def box6980_5_gram33_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram33_run40.bind (run row6980Orientation.signs 7 0x6240642064ba4298928582659564))).map Grid.toRows)
private def box6980_5_gram33_run48 : Option (Grid 12) := box6980_5_gram33_run48Rows.map Grid.ofRows
private theorem box6980_5_gram33_run48_eq : (box6980_5_gram33_run40.bind (run row6980Orientation.signs 7 0x6240642064ba4298928582659564)) = box6980_5_gram33_run48 := by decide +kernel

private theorem box6980_5_gram33_run : box6980_5_gram31_right.bind (run row6980Orientation.signs 55 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651725132516051652182702170b2868673706361535072a5715471536176517251) = box6980_5_gram33_run48 :=
  run_from_eq row6980Orientation.signs 8 47 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651725132516051652182702170b2868673706361535072a5715471536176517251 box6980_5_gram33_run0_eq (run_from_eq row6980Orientation.signs 8 39 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651725132516051652182702170b2868673 box6980_5_gram33_run8_eq (run_from_eq row6980Orientation.signs 8 31 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651 box6980_5_gram33_run16_eq (run_from_eq row6980Orientation.signs 8 23 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b0868673 box6980_5_gram33_run24_eq (run_from_eq row6980Orientation.signs 8 15 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a5715431 box6980_5_gram33_run32_eq (run_from_eq row6980Orientation.signs 8 7 0x6240642064ba42989285826595645461a651645160518431b470827064ba box6980_5_gram33_run40_eq (box6980_5_gram33_run48_eq))))))

def box6980_5_gram33 : Tree 12 := .close 55 0x6240642064ba42989285826595645461a651645160518431b470827064ba50869685816561535072b062a571543142316521b47021707430b286b086867370638753b062715253613261a6517651725132516051652182702170b2868673706361535072a5715471536176517251
private theorem box6980_5_gram33_checked : box6980_5_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram33_run (by decide +kernel)

def box6980_5_gram31 : Tree 12 := .split 5 0xa1747430421064314031 1 5 (-6726837137833) box6980_5_gram32 box6980_5_gram33
private theorem box6980_5_gram31_checked : box6980_5_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box6980_5_gram31_run box6980_5_gram31_left_eq box6980_5_gram31_right_eq box6980_5_gram32_checked box6980_5_gram33_checked

def box6980_5_gram13 : Tree 12 := .split 15 0x827021707063725176212170706372517621217070637251762121707251 3 4 (65738790323292) box6980_5_gram14 box6980_5_gram31
theorem box6980_5_gram13_checked : box6980_5_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram13_run box6980_5_gram13_left_eq box6980_5_gram13_right_eq box6980_5_gram14_checked box6980_5_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
