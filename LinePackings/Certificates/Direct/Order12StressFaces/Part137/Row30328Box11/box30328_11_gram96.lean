module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_11_gram96_run : box30328_11_gram95_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram95_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram95_left

private def box30328_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram95_left 0 0 5 7 (-161703659423389) false).map Grid.toRows)
private def box30328_11_gram96_left : Option (Grid 12) := box30328_11_gram96_leftRows.map Grid.ofRows
private theorem box30328_11_gram96_left_eq : splitChild? row30328Orientation.signs box30328_11_gram95_left 0 0 5 7 (-161703659423389) false = box30328_11_gram96_left := by decide +kernel

private def box30328_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram95_left 0 0 5 7 (-161703659423389) true).map Grid.toRows)
private def box30328_11_gram96_right : Option (Grid 12) := box30328_11_gram96_rightRows.map Grid.ofRows
private theorem box30328_11_gram96_right_eq : splitChild? row30328Orientation.signs box30328_11_gram95_left 0 0 5 7 (-161703659423389) true = box30328_11_gram96_right := by decide +kernel

private def box30328_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram96_left.bind (run row30328Orientation.signs 32 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a670217072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_11_gram97_run0 : Option (Grid 12) := box30328_11_gram97_run0Rows.map Grid.ofRows
private theorem box30328_11_gram97_run0_eq : (box30328_11_gram96_left.bind (run row30328Orientation.signs 32 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a670217072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_11_gram97_run0 := by decide +kernel

private def box30328_11_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram97_run0.bind (run row30328Orientation.signs 32 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a670217072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5))).map Grid.toRows)
private def box30328_11_gram97_run32 : Option (Grid 12) := box30328_11_gram97_run32Rows.map Grid.ofRows
private theorem box30328_11_gram97_run32_eq : (box30328_11_gram97_run0.bind (run row30328Orientation.signs 32 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a670217072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5)) = box30328_11_gram97_run32 := by decide +kernel

private def box30328_11_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram97_run32.bind (run row30328Orientation.signs 12 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70))).map Grid.toRows)
private def box30328_11_gram97_run64 : Option (Grid 12) := box30328_11_gram97_run64Rows.map Grid.ofRows
private theorem box30328_11_gram97_run64_eq : (box30328_11_gram97_run32.bind (run row30328Orientation.signs 12 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70)) = box30328_11_gram97_run64 := by decide +kernel

private theorem box30328_11_gram97_run : box30328_11_gram96_left.bind (run row30328Orientation.signs 76 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a670217072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_11_gram97_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a670217072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 box30328_11_gram97_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a670217072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5 box30328_11_gram97_run32_eq (box30328_11_gram97_run64_eq))

private def box30328_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram97_run64 0 0 0 5 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram97_left : Option (Grid 12) := box30328_11_gram97_leftRows.map Grid.ofRows
private theorem box30328_11_gram97_left_eq : splitChild? row30328Orientation.signs box30328_11_gram97_run64 0 0 0 5 (136074157382387) false = box30328_11_gram97_left := by decide +kernel

private def box30328_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram97_run64 0 0 0 5 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram97_right : Option (Grid 12) := box30328_11_gram97_rightRows.map Grid.ofRows
private theorem box30328_11_gram97_right_eq : splitChild? row30328Orientation.signs box30328_11_gram97_run64 0 0 0 5 (136074157382387) true = box30328_11_gram97_right := by decide +kernel

private def box30328_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram97_left.bind (run row30328Orientation.signs 25 0x9762927176b071b097a072a0a270b170217090a79276907672b571a570a591726072b052b071a05171b097a075a021507120))).map Grid.toRows)
private def box30328_11_gram98_run0 : Option (Grid 12) := box30328_11_gram98_run0Rows.map Grid.ofRows
private theorem box30328_11_gram98_run0_eq : (box30328_11_gram97_left.bind (run row30328Orientation.signs 25 0x9762927176b071b097a072a0a270b170217090a79276907672b571a570a591726072b052b071a05171b097a075a021507120)) = box30328_11_gram98_run0 := by decide +kernel

private theorem box30328_11_gram98_run : box30328_11_gram97_left.bind (run row30328Orientation.signs 25 0x9762927176b071b097a072a0a270b170217090a79276907672b571a570a591726072b052b071a05171b097a075a021507120) = box30328_11_gram98_run0 :=
  box30328_11_gram98_run0_eq

def box30328_11_gram98 : Tree 12 := .close 25 0x9762927176b071b097a072a0a270b170217090a79276907672b571a570a591726072b052b071a05171b097a075a021507120
private theorem box30328_11_gram98_checked : box30328_11_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram98_run (by decide +kernel)

private def box30328_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram97_right.bind (run row30328Orientation.signs 32 0x421042a940a990a72197a2969276907672b571a597a2a0729271a451a051a6b076b0a1b071b097a072a0ba70a270b170ba5075ba21ba90a79276907672b571a570a29172a0726072b052b271b071a0514051ba21a1b071b097a072a0ba70a27021507120))).map Grid.toRows)
private def box30328_11_gram99_run0 : Option (Grid 12) := box30328_11_gram99_run0Rows.map Grid.ofRows
private theorem box30328_11_gram99_run0_eq : (box30328_11_gram97_right.bind (run row30328Orientation.signs 32 0x421042a940a990a72197a2969276907672b571a597a2a0729271a451a051a6b076b0a1b071b097a072a0ba70a270b170ba5075ba21ba90a79276907672b571a570a29172a0726072b052b271b071a0514051ba21a1b071b097a072a0ba70a27021507120)) = box30328_11_gram99_run0 := by decide +kernel

private def box30328_11_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram99_run0.bind (run row30328Orientation.signs 18 0x421042a940a990a72197a2969276907672b571a597a2a0729271a451a051a6b076b0a1b0))).map Grid.toRows)
private def box30328_11_gram99_run32 : Option (Grid 12) := box30328_11_gram99_run32Rows.map Grid.ofRows
private theorem box30328_11_gram99_run32_eq : (box30328_11_gram99_run0.bind (run row30328Orientation.signs 18 0x421042a940a990a72197a2969276907672b571a597a2a0729271a451a051a6b076b0a1b0)) = box30328_11_gram99_run32 := by decide +kernel

private theorem box30328_11_gram99_run : box30328_11_gram97_right.bind (run row30328Orientation.signs 50 0x421042a940a990a72197a2969276907672b571a597a2a0729271a451a051a6b076b0a1b071b097a072a0ba70a270b170ba5075ba21ba90a79276907672b571a570a29172a0726072b052b271b071a0514051ba21a1b071b097a072a0ba70a27021507120) = box30328_11_gram99_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x421042a940a990a72197a2969276907672b571a597a2a0729271a451a051a6b076b0a1b071b097a072a0ba70a270b170ba5075ba21ba90a79276907672b571a570a29172a0726072b052b271b071a0514051ba21a1b071b097a072a0ba70a27021507120 box30328_11_gram99_run0_eq (box30328_11_gram99_run32_eq)

def box30328_11_gram99 : Tree 12 := .close 50 0x421042a940a990a72197a2969276907672b571a597a2a0729271a451a051a6b076b0a1b071b097a072a0ba70a270b170ba5075ba21ba90a79276907672b571a570a29172a0726072b052b271b071a0514051ba21a1b071b097a072a0ba70a27021507120
private theorem box30328_11_gram99_checked : box30328_11_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram99_run (by decide +kernel)

def box30328_11_gram97 : Tree 12 := .split 76 0x75ba90a79276b0a597a290a270a2a072a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a670217072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a051ba70a120a072b052a05172a072b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 0 5 (136074157382387) box30328_11_gram98 box30328_11_gram99
private theorem box30328_11_gram97_checked : box30328_11_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram97_run box30328_11_gram97_left_eq box30328_11_gram97_right_eq box30328_11_gram98_checked box30328_11_gram99_checked

private def box30328_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram96_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_11_gram100_run0 : Option (Grid 12) := box30328_11_gram100_run0Rows.map Grid.ofRows
private theorem box30328_11_gram100_run0_eq : (box30328_11_gram96_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_11_gram100_run0 := by decide +kernel

private theorem box30328_11_gram100_run : box30328_11_gram96_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_11_gram100_run0 :=
  box30328_11_gram100_run0_eq

private def box30328_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram100_run0 0 0 0 5 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram100_left : Option (Grid 12) := box30328_11_gram100_leftRows.map Grid.ofRows
private theorem box30328_11_gram100_left_eq : splitChild? row30328Orientation.signs box30328_11_gram100_run0 0 0 0 5 (136074157382387) false = box30328_11_gram100_left := by decide +kernel

private def box30328_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram100_run0 0 0 0 5 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram100_right : Option (Grid 12) := box30328_11_gram100_rightRows.map Grid.ofRows
private theorem box30328_11_gram100_right_eq : splitChild? row30328Orientation.signs box30328_11_gram100_run0 0 0 0 5 (136074157382387) true = box30328_11_gram100_right := by decide +kernel

private def box30328_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram100_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_11_gram101_run0 : Option (Grid 12) := box30328_11_gram101_run0Rows.map Grid.ofRows
private theorem box30328_11_gram101_run0_eq : (box30328_11_gram100_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150)) = box30328_11_gram101_run0 := by decide +kernel

private theorem box30328_11_gram101_run : box30328_11_gram100_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150) = box30328_11_gram101_run0 :=
  box30328_11_gram101_run0_eq

def box30328_11_gram101 : Tree 12 := .close 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150
private theorem box30328_11_gram101_checked : box30328_11_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram100_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram101_run (by decide +kernel)

private def box30328_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram100_right.bind (run row30328Orientation.signs 10 0x72a0a051712072b571a5a152a0526052b2512150))).map Grid.toRows)
private def box30328_11_gram102_run0 : Option (Grid 12) := box30328_11_gram102_run0Rows.map Grid.ofRows
private theorem box30328_11_gram102_run0_eq : (box30328_11_gram100_right.bind (run row30328Orientation.signs 10 0x72a0a051712072b571a5a152a0526052b2512150)) = box30328_11_gram102_run0 := by decide +kernel

private theorem box30328_11_gram102_run : box30328_11_gram100_right.bind (run row30328Orientation.signs 10 0x72a0a051712072b571a5a152a0526052b2512150) = box30328_11_gram102_run0 :=
  box30328_11_gram102_run0_eq

private def box30328_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram102_run0 0 0 0 7 (42833702452090) false).map Grid.toRows)
private def box30328_11_gram102_left : Option (Grid 12) := box30328_11_gram102_leftRows.map Grid.ofRows
private theorem box30328_11_gram102_left_eq : splitChild? row30328Orientation.signs box30328_11_gram102_run0 0 0 0 7 (42833702452090) false = box30328_11_gram102_left := by decide +kernel

private def box30328_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram102_run0 0 0 0 7 (42833702452090) true).map Grid.toRows)
private def box30328_11_gram102_right : Option (Grid 12) := box30328_11_gram102_rightRows.map Grid.ofRows
private theorem box30328_11_gram102_right_eq : splitChild? row30328Orientation.signs box30328_11_gram102_run0 0 0 0 7 (42833702452090) true = box30328_11_gram102_right := by decide +kernel

private def box30328_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram102_left.bind (run row30328Orientation.signs 12 0x7260765072506520721071a5a16561726152605265707210))).map Grid.toRows)
private def box30328_11_gram103_run0 : Option (Grid 12) := box30328_11_gram103_run0Rows.map Grid.ofRows
private theorem box30328_11_gram103_run0_eq : (box30328_11_gram102_left.bind (run row30328Orientation.signs 12 0x7260765072506520721071a5a16561726152605265707210)) = box30328_11_gram103_run0 := by decide +kernel

private theorem box30328_11_gram103_run : box30328_11_gram102_left.bind (run row30328Orientation.signs 12 0x7260765072506520721071a5a16561726152605265707210) = box30328_11_gram103_run0 :=
  box30328_11_gram103_run0_eq

def box30328_11_gram103 : Tree 12 := .close 12 0x7260765072506520721071a5a16561726152605265707210
private theorem box30328_11_gram103_checked : box30328_11_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram102_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram103_run (by decide +kernel)

private theorem box30328_11_gram104_run : box30328_11_gram102_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram102_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram102_right

private def box30328_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram102_right 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram104_left : Option (Grid 12) := box30328_11_gram104_leftRows.map Grid.ofRows
private theorem box30328_11_gram104_left_eq : splitChild? row30328Orientation.signs box30328_11_gram102_right 0 0 5 7 (-139553239845029) false = box30328_11_gram104_left := by decide +kernel

private def box30328_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram102_right 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram104_right : Option (Grid 12) := box30328_11_gram104_rightRows.map Grid.ofRows
private theorem box30328_11_gram104_right_eq : splitChild? row30328Orientation.signs box30328_11_gram102_right 0 0 5 7 (-139553239845029) true = box30328_11_gram104_right := by decide +kernel

private def box30328_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram104_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram105_run0 : Option (Grid 12) := box30328_11_gram105_run0Rows.map Grid.ofRows
private theorem box30328_11_gram105_run0_eq : (box30328_11_gram104_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_11_gram105_run0 := by decide +kernel

private theorem box30328_11_gram105_run : box30328_11_gram104_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_11_gram105_run0 :=
  box30328_11_gram105_run0_eq

def box30328_11_gram105 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_11_gram105_checked : box30328_11_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram105_run (by decide +kernel)

private def box30328_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram104_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_11_gram106_run0 : Option (Grid 12) := box30328_11_gram106_run0Rows.map Grid.ofRows
private theorem box30328_11_gram106_run0_eq : (box30328_11_gram104_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_11_gram106_run0 := by decide +kernel

private theorem box30328_11_gram106_run : box30328_11_gram104_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_11_gram106_run0 :=
  box30328_11_gram106_run0_eq

def box30328_11_gram106 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_11_gram106_checked : box30328_11_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram106_run (by decide +kernel)

def box30328_11_gram104 : Tree 12 := .split 0 0x0 5 7 (-139553239845029) box30328_11_gram105 box30328_11_gram106
private theorem box30328_11_gram104_checked : box30328_11_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram104_run box30328_11_gram104_left_eq box30328_11_gram104_right_eq box30328_11_gram105_checked box30328_11_gram106_checked

def box30328_11_gram102 : Tree 12 := .split 10 0x72a0a051712072b571a5a152a0526052b2512150 0 7 (42833702452090) box30328_11_gram103 box30328_11_gram104
private theorem box30328_11_gram102_checked : box30328_11_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram102_run box30328_11_gram102_left_eq box30328_11_gram102_right_eq box30328_11_gram103_checked box30328_11_gram104_checked

def box30328_11_gram100 : Tree 12 := .split 2 0xa1b5ba75 0 5 (136074157382387) box30328_11_gram101 box30328_11_gram102
private theorem box30328_11_gram100_checked : box30328_11_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram100_run box30328_11_gram100_left_eq box30328_11_gram100_right_eq box30328_11_gram101_checked box30328_11_gram102_checked

def box30328_11_gram96 : Tree 12 := .split 0 0x0 5 7 (-161703659423389) box30328_11_gram97 box30328_11_gram100
theorem box30328_11_gram96_checked : box30328_11_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram96_run box30328_11_gram96_left_eq box30328_11_gram96_right_eq box30328_11_gram97_checked box30328_11_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
