module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_17_gram108_run : box30328_17_gram107_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram107_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram107_left

private def box30328_17_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram107_left 0 0 5 7 (-164132024820103) false).map Grid.toRows)
private def box30328_17_gram108_left : Option (Grid 12) := box30328_17_gram108_leftRows.map Grid.ofRows
private theorem box30328_17_gram108_left_eq : splitChild? row30328Orientation.signs box30328_17_gram107_left 0 0 5 7 (-164132024820103) false = box30328_17_gram108_left := by decide +kernel

private def box30328_17_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram107_left 0 0 5 7 (-164132024820103) true).map Grid.toRows)
private def box30328_17_gram108_right : Option (Grid 12) := box30328_17_gram108_rightRows.map Grid.ofRows
private theorem box30328_17_gram108_right_eq : splitChild? row30328Orientation.signs box30328_17_gram107_left 0 0 5 7 (-164132024820103) true = box30328_17_gram108_right := by decide +kernel

private def box30328_17_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram108_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram109_run0 : Option (Grid 12) := box30328_17_gram109_run0Rows.map Grid.ofRows
private theorem box30328_17_gram109_run0_eq : (box30328_17_gram108_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75)) = box30328_17_gram109_run0 := by decide +kernel

private theorem box30328_17_gram109_run : box30328_17_gram108_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75) = box30328_17_gram109_run0 :=
  box30328_17_gram109_run0_eq

private def box30328_17_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram109_run0 0 0 0 5 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram109_left : Option (Grid 12) := box30328_17_gram109_leftRows.map Grid.ofRows
private theorem box30328_17_gram109_left_eq : splitChild? row30328Orientation.signs box30328_17_gram109_run0 0 0 0 5 (137985745758451) false = box30328_17_gram109_left := by decide +kernel

private def box30328_17_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram109_run0 0 0 0 5 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram109_right : Option (Grid 12) := box30328_17_gram109_rightRows.map Grid.ofRows
private theorem box30328_17_gram109_right_eq : splitChild? row30328Orientation.signs box30328_17_gram109_run0 0 0 0 5 (137985745758451) true = box30328_17_gram109_right := by decide +kernel

private def box30328_17_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram109_left.bind (run row30328Orientation.signs 32 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0b9a097a072a0a270b1702170b3105310321075ba53b731b790a772b571a590a271b075a0b3a0ba70a370a270b17092a671a570a5a672a172a0726072b071a05171b072a0a67072b571a5b0a5a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a1207120b0a5b052a0512150))).map Grid.toRows)
private def box30328_17_gram110_run0 : Option (Grid 12) := box30328_17_gram110_run0Rows.map Grid.ofRows
private theorem box30328_17_gram110_run0_eq : (box30328_17_gram109_left.bind (run row30328Orientation.signs 32 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0b9a097a072a0a270b1702170b3105310321075ba53b731b790a772b571a590a271b075a0b3a0ba70a370a270b17092a671a570a5a672a172a0726072b071a05171b072a0a67072b571a5b0a5a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a1207120b0a5b052a0512150)) = box30328_17_gram110_run0 := by decide +kernel

private def box30328_17_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram110_run0.bind (run row30328Orientation.signs 32 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0b9a097a072a0a270b1702170b3105310321075ba53b731b790a772b571a590a271b075a0b3a0ba70a370a270b17092a671a570a5a672a172a0726072b071a051))).map Grid.toRows)
private def box30328_17_gram110_run32 : Option (Grid 12) := box30328_17_gram110_run32Rows.map Grid.ofRows
private theorem box30328_17_gram110_run32_eq : (box30328_17_gram110_run0.bind (run row30328Orientation.signs 32 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0b9a097a072a0a270b1702170b3105310321075ba53b731b790a772b571a590a271b075a0b3a0ba70a370a270b17092a671a570a5a672a172a0726072b071a051)) = box30328_17_gram110_run32 := by decide +kernel

private def box30328_17_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram110_run32.bind (run row30328Orientation.signs 27 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0))).map Grid.toRows)
private def box30328_17_gram110_run64 : Option (Grid 12) := box30328_17_gram110_run64Rows.map Grid.ofRows
private theorem box30328_17_gram110_run64_eq : (box30328_17_gram110_run32.bind (run row30328Orientation.signs 27 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0)) = box30328_17_gram110_run64 := by decide +kernel

private theorem box30328_17_gram110_run : box30328_17_gram109_left.bind (run row30328Orientation.signs 91 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0b9a097a072a0a270b1702170b3105310321075ba53b731b790a772b571a590a271b075a0b3a0ba70a370a270b17092a671a570a5a672a172a0726072b071a05171b072a0a67072b571a5b0a5a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a1207120b0a5b052a0512150) = box30328_17_gram110_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0b9a097a072a0a270b1702170b3105310321075ba53b731b790a772b571a590a271b075a0b3a0ba70a370a270b17092a671a570a5a672a172a0726072b071a05171b072a0a67072b571a5b0a5a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a1207120b0a5b052a0512150 box30328_17_gram110_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0b9a097a072a0a270b1702170b3105310321075ba53b731b790a772b571a590a271b075a0b3a0ba70a370a270b17092a671a570a5a672a172a0726072b071a051 box30328_17_gram110_run32_eq (box30328_17_gram110_run64_eq))

def box30328_17_gram110 : Tree 12 := .close 91 0x63413170431064a961a940a943b831b790a790b671a5638586536572637291726172a072607270b1b071a451a6b076b065b0a1b071b0b9a097a072a0a270b1702170b3105310321075ba53b731b790a772b571a590a271b075a0b3a0ba70a370a270b17092a671a570a5a672a172a0726072b071a05171b072a0a67072b571a5b0a5a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a1207120b0a5b052a0512150
private theorem box30328_17_gram110_checked : box30328_17_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram110_run (by decide +kernel)

private def box30328_17_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram109_right.bind (run row30328Orientation.signs 2 0x61522150))).map Grid.toRows)
private def box30328_17_gram111_run0 : Option (Grid 12) := box30328_17_gram111_run0Rows.map Grid.ofRows
private theorem box30328_17_gram111_run0_eq : (box30328_17_gram109_right.bind (run row30328Orientation.signs 2 0x61522150)) = box30328_17_gram111_run0 := by decide +kernel

private theorem box30328_17_gram111_run : box30328_17_gram109_right.bind (run row30328Orientation.signs 2 0x61522150) = box30328_17_gram111_run0 :=
  box30328_17_gram111_run0_eq

private def box30328_17_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram111_run0 0 0 0 7 (45816331701842) false).map Grid.toRows)
private def box30328_17_gram111_left : Option (Grid 12) := box30328_17_gram111_leftRows.map Grid.ofRows
private theorem box30328_17_gram111_left_eq : splitChild? row30328Orientation.signs box30328_17_gram111_run0 0 0 0 7 (45816331701842) false = box30328_17_gram111_left := by decide +kernel

private def box30328_17_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram111_run0 0 0 0 7 (45816331701842) true).map Grid.toRows)
private def box30328_17_gram111_right : Option (Grid 12) := box30328_17_gram111_rightRows.map Grid.ofRows
private theorem box30328_17_gram111_right_eq : splitChild? row30328Orientation.signs box30328_17_gram111_run0 0 0 0 7 (45816331701842) true = box30328_17_gram111_right := by decide +kernel

private def box30328_17_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram111_left.bind (run row30328Orientation.signs 23 0xa571a1b071b0ba70b17071a5a072b052b271b071a051a17021707120721072b571a5b0a5a172a072b27172a07120))).map Grid.toRows)
private def box30328_17_gram112_run0 : Option (Grid 12) := box30328_17_gram112_run0Rows.map Grid.ofRows
private theorem box30328_17_gram112_run0_eq : (box30328_17_gram111_left.bind (run row30328Orientation.signs 23 0xa571a1b071b0ba70b17071a5a072b052b271b071a051a17021707120721072b571a5b0a5a172a072b27172a07120)) = box30328_17_gram112_run0 := by decide +kernel

private theorem box30328_17_gram112_run : box30328_17_gram111_left.bind (run row30328Orientation.signs 23 0xa571a1b071b0ba70b17071a5a072b052b271b071a051a17021707120721072b571a5b0a5a172a072b27172a07120) = box30328_17_gram112_run0 :=
  box30328_17_gram112_run0_eq

def box30328_17_gram112 : Tree 12 := .close 23 0xa571a1b071b0ba70b17071a5a072b052b271b071a051a17021707120721072b571a5b0a5a172a072b27172a07120
private theorem box30328_17_gram112_checked : box30328_17_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram111_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram112_run (by decide +kernel)

private theorem box30328_17_gram113_run : box30328_17_gram111_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram111_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram111_right

private def box30328_17_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram111_right 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram113_left : Option (Grid 12) := box30328_17_gram113_leftRows.map Grid.ofRows
private theorem box30328_17_gram113_left_eq : splitChild? row30328Orientation.signs box30328_17_gram111_right 0 0 5 7 (-185622415560506) false = box30328_17_gram113_left := by decide +kernel

private def box30328_17_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram111_right 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram113_right : Option (Grid 12) := box30328_17_gram113_rightRows.map Grid.ofRows
private theorem box30328_17_gram113_right_eq : splitChild? row30328Orientation.signs box30328_17_gram111_right 0 0 5 7 (-185622415560506) true = box30328_17_gram113_right := by decide +kernel

private def box30328_17_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram113_left.bind (run row30328Orientation.signs 32 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1a451a051a6b076b065b0a1b071b061b097a072a032a0ba70b370a270b1703170ba50b31053b731b792a6b3a290a2a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b17092a672b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a6726172a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram114_run0 : Option (Grid 12) := box30328_17_gram114_run0Rows.map Grid.ofRows
private theorem box30328_17_gram114_run0_eq : (box30328_17_gram113_left.bind (run row30328Orientation.signs 32 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1a451a051a6b076b065b0a1b071b061b097a072a032a0ba70b370a270b1703170ba50b31053b731b792a6b3a290a2a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b17092a672b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a6726172a072b052a05172b5a1b5b2a5ba75)) = box30328_17_gram114_run0 := by decide +kernel

private def box30328_17_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram114_run0.bind (run row30328Orientation.signs 32 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1a451a051a6b076b065b0a1b071b061b097a072a032a0ba70b370a270b1703170ba50b31053b731b792a6b3a290a2a372a0726072b052b071a051a6b076b0a1b0))).map Grid.toRows)
private def box30328_17_gram114_run32 : Option (Grid 12) := box30328_17_gram114_run32Rows.map Grid.ofRows
private theorem box30328_17_gram114_run32_eq : (box30328_17_gram114_run0.bind (run row30328Orientation.signs 32 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1a451a051a6b076b065b0a1b071b061b097a072a032a0ba70b370a270b1703170ba50b31053b731b792a6b3a290a2a372a0726072b052b071a051a6b076b0a1b0)) = box30328_17_gram114_run32 := by decide +kernel

private def box30328_17_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram114_run32.bind (run row30328Orientation.signs 22 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1))).map Grid.toRows)
private def box30328_17_gram114_run64 : Option (Grid 12) := box30328_17_gram114_run64Rows.map Grid.ofRows
private theorem box30328_17_gram114_run64_eq : (box30328_17_gram114_run32.bind (run row30328Orientation.signs 22 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1)) = box30328_17_gram114_run64 := by decide +kernel

private theorem box30328_17_gram114_run : box30328_17_gram113_left.bind (run row30328Orientation.signs 86 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1a451a051a6b076b065b0a1b071b061b097a072a032a0ba70b370a270b1703170ba50b31053b731b792a6b3a290a2a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b17092a672b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a6726172a072b052a05172b5a1b5b2a5ba75) = box30328_17_gram114_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1a451a051a6b076b065b0a1b071b061b097a072a032a0ba70b370a270b1703170ba50b31053b731b792a6b3a290a2a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b17092a672b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a6726172a072b052a05172b5a1b5b2a5ba75 box30328_17_gram114_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1a451a051a6b076b065b0a1b071b061b097a072a032a0ba70b370a270b1703170ba50b31053b731b792a6b3a290a2a372a0726072b052b071a051a6b076b0a1b0 box30328_17_gram114_run32_eq (box30328_17_gram114_run64_eq))

def box30328_17_gram114 : Tree 12 := .close 86 0x436163416431431064a961a940a963b843b831b790a790a69076865397a2a672637291726172a072607286b1a451a051a6b076b065b0a1b071b061b097a072a032a0ba70b370a270b1703170ba50b31053b731b792a6b3a290a2a372a0726072b052b071a051a6b076b0a1b071b065a0b2a072a032a0ba70a370a270b17092a672b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a6726172a072b052a05172b5a1b5b2a5ba75
private theorem box30328_17_gram114_checked : box30328_17_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram113_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram114_run (by decide +kernel)

private def box30328_17_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram113_right.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b071b0721072b571a5a172a072b052b271b0717120b0a772b5b2a571a5ba755370))).map Grid.toRows)
private def box30328_17_gram115_run0 : Option (Grid 12) := box30328_17_gram115_run0Rows.map Grid.ofRows
private theorem box30328_17_gram115_run0_eq : (box30328_17_gram113_right.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b071b0721072b571a5a172a072b052b271b0717120b0a772b5b2a571a5ba755370)) = box30328_17_gram115_run0 := by decide +kernel

private def box30328_17_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram115_run0.bind (run row30328Orientation.signs 3 0x658386536572))).map Grid.toRows)
private def box30328_17_gram115_run32 : Option (Grid 12) := box30328_17_gram115_run32Rows.map Grid.ofRows
private theorem box30328_17_gram115_run32_eq : (box30328_17_gram115_run0.bind (run row30328Orientation.signs 3 0x658386536572)) = box30328_17_gram115_run32 := by decide +kernel

private theorem box30328_17_gram115_run : box30328_17_gram113_right.bind (run row30328Orientation.signs 35 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b071b0721072b571a5a172a072b052b271b0717120b0a772b5b2a571a5ba755370) = box30328_17_gram115_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b071b0721072b571a5a172a072b052b271b0717120b0a772b5b2a571a5ba755370 box30328_17_gram115_run0_eq (box30328_17_gram115_run32_eq)

def box30328_17_gram115 : Tree 12 := .close 35 0x6583865365726372537276b053a072a032a0a370a270a0726072b05270b1b271b071a051a1b071b0721072b571a5a172a072b052b271b0717120b0a772b5b2a571a5ba755370
private theorem box30328_17_gram115_checked : box30328_17_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram115_run (by decide +kernel)

def box30328_17_gram113 : Tree 12 := .split 0 0x0 5 7 (-185622415560506) box30328_17_gram114 box30328_17_gram115
private theorem box30328_17_gram113_checked : box30328_17_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram111_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram113_run box30328_17_gram113_left_eq box30328_17_gram113_right_eq box30328_17_gram114_checked box30328_17_gram115_checked

def box30328_17_gram111 : Tree 12 := .split 2 0x61522150 0 7 (45816331701842) box30328_17_gram112 box30328_17_gram113
private theorem box30328_17_gram111_checked : box30328_17_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram109_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram111_run box30328_17_gram111_left_eq box30328_17_gram111_right_eq box30328_17_gram112_checked box30328_17_gram113_checked

def box30328_17_gram109 : Tree 12 := .split 11 0xa07272a0a07272a071a5a072a05172b5a1b5b2a5ba75 0 5 (137985745758451) box30328_17_gram110 box30328_17_gram111
private theorem box30328_17_gram109_checked : box30328_17_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram108_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram109_run box30328_17_gram109_left_eq box30328_17_gram109_right_eq box30328_17_gram110_checked box30328_17_gram111_checked

private def box30328_17_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram108_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram116_run0 : Option (Grid 12) := box30328_17_gram116_run0Rows.map Grid.ofRows
private theorem box30328_17_gram116_run0_eq : (box30328_17_gram108_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_17_gram116_run0 := by decide +kernel

private theorem box30328_17_gram116_run : box30328_17_gram108_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_17_gram116_run0 :=
  box30328_17_gram116_run0_eq

private def box30328_17_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram116_run0 0 0 0 5 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram116_left : Option (Grid 12) := box30328_17_gram116_leftRows.map Grid.ofRows
private theorem box30328_17_gram116_left_eq : splitChild? row30328Orientation.signs box30328_17_gram116_run0 0 0 0 5 (137985745758451) false = box30328_17_gram116_left := by decide +kernel

private def box30328_17_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram116_run0 0 0 0 5 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram116_right : Option (Grid 12) := box30328_17_gram116_rightRows.map Grid.ofRows
private theorem box30328_17_gram116_right_eq : splitChild? row30328Orientation.signs box30328_17_gram116_run0 0 0 0 5 (137985745758451) true = box30328_17_gram116_right := by decide +kernel

private def box30328_17_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram116_left.bind (run row30328Orientation.signs 15 0x70a5a075a051a120a0b7a07272a072b5a0b5b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_17_gram117_run0 : Option (Grid 12) := box30328_17_gram117_run0Rows.map Grid.ofRows
private theorem box30328_17_gram117_run0_eq : (box30328_17_gram116_left.bind (run row30328Orientation.signs 15 0x70a5a075a051a120a0b7a07272a072b5a0b5b052b210b0a7b052a0512150)) = box30328_17_gram117_run0 := by decide +kernel

private theorem box30328_17_gram117_run : box30328_17_gram116_left.bind (run row30328Orientation.signs 15 0x70a5a075a051a120a0b7a07272a072b5a0b5b052b210b0a7b052a0512150) = box30328_17_gram117_run0 :=
  box30328_17_gram117_run0_eq

def box30328_17_gram117 : Tree 12 := .close 15 0x70a5a075a051a120a0b7a07272a072b5a0b5b052b210b0a7b052a0512150
private theorem box30328_17_gram117_checked : box30328_17_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram116_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram117_run (by decide +kernel)

private def box30328_17_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram116_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150))).map Grid.toRows)
private def box30328_17_gram118_run0 : Option (Grid 12) := box30328_17_gram118_run0Rows.map Grid.ofRows
private theorem box30328_17_gram118_run0_eq : (box30328_17_gram116_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150)) = box30328_17_gram118_run0 := by decide +kernel

private theorem box30328_17_gram118_run : box30328_17_gram116_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150) = box30328_17_gram118_run0 :=
  box30328_17_gram118_run0_eq

private def box30328_17_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram118_run0 0 0 0 7 (45816331701842) false).map Grid.toRows)
private def box30328_17_gram118_left : Option (Grid 12) := box30328_17_gram118_leftRows.map Grid.ofRows
private theorem box30328_17_gram118_left_eq : splitChild? row30328Orientation.signs box30328_17_gram118_run0 0 0 0 7 (45816331701842) false = box30328_17_gram118_left := by decide +kernel

private def box30328_17_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram118_run0 0 0 0 7 (45816331701842) true).map Grid.toRows)
private def box30328_17_gram118_right : Option (Grid 12) := box30328_17_gram118_rightRows.map Grid.ofRows
private theorem box30328_17_gram118_right_eq : splitChild? row30328Orientation.signs box30328_17_gram118_run0 0 0 0 7 (45816331701842) true = box30328_17_gram118_right := by decide +kernel

private def box30328_17_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram118_left.bind (run row30328Orientation.signs 11 0x51707150712072b571a5a120b210a0b7b0a7a07272a0))).map Grid.toRows)
private def box30328_17_gram119_run0 : Option (Grid 12) := box30328_17_gram119_run0Rows.map Grid.ofRows
private theorem box30328_17_gram119_run0_eq : (box30328_17_gram118_left.bind (run row30328Orientation.signs 11 0x51707150712072b571a5a120b210a0b7b0a7a07272a0)) = box30328_17_gram119_run0 := by decide +kernel

private theorem box30328_17_gram119_run : box30328_17_gram118_left.bind (run row30328Orientation.signs 11 0x51707150712072b571a5a120b210a0b7b0a7a07272a0) = box30328_17_gram119_run0 :=
  box30328_17_gram119_run0_eq

def box30328_17_gram119 : Tree 12 := .close 11 0x51707150712072b571a5a120b210a0b7b0a7a07272a0
private theorem box30328_17_gram119_checked : box30328_17_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram119_run (by decide +kernel)

private theorem box30328_17_gram120_run : box30328_17_gram118_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram118_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram118_right

private def box30328_17_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram118_right 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram120_left : Option (Grid 12) := box30328_17_gram120_leftRows.map Grid.ofRows
private theorem box30328_17_gram120_left_eq : splitChild? row30328Orientation.signs box30328_17_gram118_right 0 0 5 7 (-142641634079700) false = box30328_17_gram120_left := by decide +kernel

private def box30328_17_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram118_right 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram120_right : Option (Grid 12) := box30328_17_gram120_rightRows.map Grid.ofRows
private theorem box30328_17_gram120_right_eq : splitChild? row30328Orientation.signs box30328_17_gram118_right 0 0 5 7 (-142641634079700) true = box30328_17_gram120_right := by decide +kernel

private def box30328_17_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram120_left.bind (run row30328Orientation.signs 12 0x70a5a075a072a0517210a1b771a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram121_run0 : Option (Grid 12) := box30328_17_gram121_run0Rows.map Grid.ofRows
private theorem box30328_17_gram121_run0_eq : (box30328_17_gram120_left.bind (run row30328Orientation.signs 12 0x70a5a075a072a0517210a1b771a5712072b5a1b5b2a5ba75)) = box30328_17_gram121_run0 := by decide +kernel

private theorem box30328_17_gram121_run : box30328_17_gram120_left.bind (run row30328Orientation.signs 12 0x70a5a075a072a0517210a1b771a5712072b5a1b5b2a5ba75) = box30328_17_gram121_run0 :=
  box30328_17_gram121_run0_eq

def box30328_17_gram121 : Tree 12 := .close 12 0x70a5a075a072a0517210a1b771a5712072b5a1b5b2a5ba75
private theorem box30328_17_gram121_checked : box30328_17_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram121_run (by decide +kernel)

private def box30328_17_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram120_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_17_gram122_run0 : Option (Grid 12) := box30328_17_gram122_run0Rows.map Grid.ofRows
private theorem box30328_17_gram122_run0_eq : (box30328_17_gram120_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_17_gram122_run0 := by decide +kernel

private theorem box30328_17_gram122_run : box30328_17_gram120_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_17_gram122_run0 :=
  box30328_17_gram122_run0_eq

def box30328_17_gram122 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_17_gram122_checked : box30328_17_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram122_run (by decide +kernel)

def box30328_17_gram120 : Tree 12 := .split 0 0x0 5 7 (-142641634079700) box30328_17_gram121 box30328_17_gram122
private theorem box30328_17_gram120_checked : box30328_17_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram120_run box30328_17_gram120_left_eq box30328_17_gram120_right_eq box30328_17_gram121_checked box30328_17_gram122_checked

def box30328_17_gram118 : Tree 12 := .split 4 0xa0b5b052a0512150 0 7 (45816331701842) box30328_17_gram119 box30328_17_gram120
private theorem box30328_17_gram118_checked : box30328_17_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram118_run box30328_17_gram118_left_eq box30328_17_gram118_right_eq box30328_17_gram119_checked box30328_17_gram120_checked

def box30328_17_gram116 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (137985745758451) box30328_17_gram117 box30328_17_gram118
private theorem box30328_17_gram116_checked : box30328_17_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram108_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram116_run box30328_17_gram116_left_eq box30328_17_gram116_right_eq box30328_17_gram117_checked box30328_17_gram118_checked

def box30328_17_gram108 : Tree 12 := .split 0 0x0 5 7 (-164132024820103) box30328_17_gram109 box30328_17_gram116
theorem box30328_17_gram108_checked : box30328_17_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram107_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram108_run box30328_17_gram108_left_eq box30328_17_gram108_right_eq box30328_17_gram109_checked box30328_17_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
