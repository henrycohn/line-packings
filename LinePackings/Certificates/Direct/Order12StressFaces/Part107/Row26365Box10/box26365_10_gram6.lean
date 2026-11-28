module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

/-! # Gram checks for row 26365 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_10_gram6_run : box26365_10_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram5_left

private def box26365_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram5_left 0 0 2 4 (-124631458293210) false).map Grid.toRows)
private def box26365_10_gram6_left : Option (Grid 12) := box26365_10_gram6_leftRows.map Grid.ofRows
private theorem box26365_10_gram6_left_eq : splitChild? row26365Orientation.signs box26365_10_gram5_left 0 0 2 4 (-124631458293210) false = box26365_10_gram6_left := by decide +kernel

private def box26365_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram5_left 0 0 2 4 (-124631458293210) true).map Grid.toRows)
private def box26365_10_gram6_right : Option (Grid 12) := box26365_10_gram6_rightRows.map Grid.ofRows
private theorem box26365_10_gram6_right_eq : splitChild? row26365Orientation.signs box26365_10_gram5_left 0 0 2 4 (-124631458293210) true = box26365_10_gram6_right := by decide +kernel

private def box26365_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram6_left.bind (run row26365Orientation.signs 3 0x843232402140))).map Grid.toRows)
private def box26365_10_gram7_run0 : Option (Grid 12) := box26365_10_gram7_run0Rows.map Grid.ofRows
private theorem box26365_10_gram7_run0_eq : (box26365_10_gram6_left.bind (run row26365Orientation.signs 3 0x843232402140)) = box26365_10_gram7_run0 := by decide +kernel

private theorem box26365_10_gram7_run : box26365_10_gram6_left.bind (run row26365Orientation.signs 3 0x843232402140) = box26365_10_gram7_run0 :=
  box26365_10_gram7_run0_eq

private def box26365_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram7_run0 0 0 2 9 (-196386305661617) false).map Grid.toRows)
private def box26365_10_gram7_left : Option (Grid 12) := box26365_10_gram7_leftRows.map Grid.ofRows
private theorem box26365_10_gram7_left_eq : splitChild? row26365Orientation.signs box26365_10_gram7_run0 0 0 2 9 (-196386305661617) false = box26365_10_gram7_left := by decide +kernel

private def box26365_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram7_run0 0 0 2 9 (-196386305661617) true).map Grid.toRows)
private def box26365_10_gram7_right : Option (Grid 12) := box26365_10_gram7_rightRows.map Grid.ofRows
private theorem box26365_10_gram7_right_eq : splitChild? row26365Orientation.signs box26365_10_gram7_run0 0 0 2 9 (-196386305661617) true = box26365_10_gram7_right := by decide +kernel

private def box26365_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram7_left.bind (run row26365Orientation.signs 11 0xa16587b2907270426521b28787645293769274929642))).map Grid.toRows)
private def box26365_10_gram8_run0 : Option (Grid 12) := box26365_10_gram8_run0Rows.map Grid.ofRows
private theorem box26365_10_gram8_run0_eq : (box26365_10_gram7_left.bind (run row26365Orientation.signs 11 0xa16587b2907270426521b28787645293769274929642)) = box26365_10_gram8_run0 := by decide +kernel

private theorem box26365_10_gram8_run : box26365_10_gram7_left.bind (run row26365Orientation.signs 11 0xa16587b2907270426521b28787645293769274929642) = box26365_10_gram8_run0 :=
  box26365_10_gram8_run0_eq

private def box26365_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram8_run0 0 0 2 4 (-132857114069281) false).map Grid.toRows)
private def box26365_10_gram8_left : Option (Grid 12) := box26365_10_gram8_leftRows.map Grid.ofRows
private theorem box26365_10_gram8_left_eq : splitChild? row26365Orientation.signs box26365_10_gram8_run0 0 0 2 4 (-132857114069281) false = box26365_10_gram8_left := by decide +kernel

private def box26365_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram8_run0 0 0 2 4 (-132857114069281) true).map Grid.toRows)
private def box26365_10_gram8_right : Option (Grid 12) := box26365_10_gram8_rightRows.map Grid.ofRows
private theorem box26365_10_gram8_right_eq : splitChild? row26365Orientation.signs box26365_10_gram8_run0 0 0 2 4 (-132857114069281) true = box26365_10_gram8_right := by decide +kernel

private def box26365_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram8_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_10_gram9_run0 : Option (Grid 12) := box26365_10_gram9_run0Rows.map Grid.ofRows
private theorem box26365_10_gram9_run0_eq : (box26365_10_gram8_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_10_gram9_run0 := by decide +kernel

private theorem box26365_10_gram9_run : box26365_10_gram8_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_10_gram9_run0 :=
  box26365_10_gram9_run0_eq

def box26365_10_gram9 : Tree 12 := .close 1 0x4120
private theorem box26365_10_gram9_checked : box26365_10_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram9_run (by decide +kernel)

private def box26365_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram8_right.bind (run row26365Orientation.signs 32 0xb486b476b6a4b483b382b472b372b681b281b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a5a165736487b2b5a2b38265a18761a2618261526163217160b287b1a67196a1866194876487b276427142a82191409130b287a2748764749296427642634290426042))).map Grid.toRows)
private def box26365_10_gram10_run0 : Option (Grid 12) := box26365_10_gram10_run0Rows.map Grid.ofRows
private theorem box26365_10_gram10_run0_eq : (box26365_10_gram8_right.bind (run row26365Orientation.signs 32 0xb486b476b6a4b483b382b472b372b681b281b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a5a165736487b2b5a2b38265a18761a2618261526163217160b287b1a67196a1866194876487b276427142a82191409130b287a2748764749296427642634290426042)) = box26365_10_gram10_run0 := by decide +kernel

private def box26365_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram10_run0.bind (run row26365Orientation.signs 22 0xb486b476b6a4b483b382b472b372b681b281b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a5a165))).map Grid.toRows)
private def box26365_10_gram10_run32 : Option (Grid 12) := box26365_10_gram10_run32Rows.map Grid.ofRows
private theorem box26365_10_gram10_run32_eq : (box26365_10_gram10_run0.bind (run row26365Orientation.signs 22 0xb486b476b6a4b483b382b472b372b681b281b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a5a165)) = box26365_10_gram10_run32 := by decide +kernel

private theorem box26365_10_gram10_run : box26365_10_gram8_right.bind (run row26365Orientation.signs 54 0xb486b476b6a4b483b382b472b372b681b281b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a5a165736487b2b5a2b38265a18761a2618261526163217160b287b1a67196a1866194876487b276427142a82191409130b287a2748764749296427642634290426042) = box26365_10_gram10_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0xb486b476b6a4b483b382b472b372b681b281b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a5a165736487b2b5a2b38265a18761a2618261526163217160b287b1a67196a1866194876487b276427142a82191409130b287a2748764749296427642634290426042 box26365_10_gram10_run0_eq (box26365_10_gram10_run32_eq)

def box26365_10_gram10 : Tree 12 := .close 54 0xb486b476b6a4b483b382b472b372b681b281b6a8b287b1a5a16587b2b53265a1a861a821b321b287b1a5a165736487b2b5a2b38265a18761a2618261526163217160b287b1a67196a1866194876487b276427142a82191409130b287a2748764749296427642634290426042
private theorem box26365_10_gram10_checked : box26365_10_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram10_run (by decide +kernel)

def box26365_10_gram8 : Tree 12 := .split 11 0xa16587b2907270426521b28787645293769274929642 2 4 (-132857114069281) box26365_10_gram9 box26365_10_gram10
private theorem box26365_10_gram8_checked : box26365_10_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram8_run box26365_10_gram8_left_eq box26365_10_gram8_right_eq box26365_10_gram9_checked box26365_10_gram10_checked

private def box26365_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram7_right.bind (run row26365Orientation.signs 9 0xa16565219140913090727042a27452937492))).map Grid.toRows)
private def box26365_10_gram11_run0 : Option (Grid 12) := box26365_10_gram11_run0Rows.map Grid.ofRows
private theorem box26365_10_gram11_run0_eq : (box26365_10_gram7_right.bind (run row26365Orientation.signs 9 0xa16565219140913090727042a27452937492)) = box26365_10_gram11_run0 := by decide +kernel

private theorem box26365_10_gram11_run : box26365_10_gram7_right.bind (run row26365Orientation.signs 9 0xa16565219140913090727042a27452937492) = box26365_10_gram11_run0 :=
  box26365_10_gram11_run0_eq

private def box26365_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram11_run0 0 0 2 4 (-132857114069281) false).map Grid.toRows)
private def box26365_10_gram11_left : Option (Grid 12) := box26365_10_gram11_leftRows.map Grid.ofRows
private theorem box26365_10_gram11_left_eq : splitChild? row26365Orientation.signs box26365_10_gram11_run0 0 0 2 4 (-132857114069281) false = box26365_10_gram11_left := by decide +kernel

private def box26365_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram11_run0 0 0 2 4 (-132857114069281) true).map Grid.toRows)
private def box26365_10_gram11_right : Option (Grid 12) := box26365_10_gram11_rightRows.map Grid.ofRows
private theorem box26365_10_gram11_right_eq : splitChild? row26365Orientation.signs box26365_10_gram11_run0 0 0 2 4 (-132857114069281) true = box26365_10_gram11_right := by decide +kernel

private def box26365_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram11_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_10_gram12_run0 : Option (Grid 12) := box26365_10_gram12_run0Rows.map Grid.ofRows
private theorem box26365_10_gram12_run0_eq : (box26365_10_gram11_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_10_gram12_run0 := by decide +kernel

private theorem box26365_10_gram12_run : box26365_10_gram11_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_10_gram12_run0 :=
  box26365_10_gram12_run0_eq

def box26365_10_gram12 : Tree 12 := .close 1 0x4120
private theorem box26365_10_gram12_checked : box26365_10_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram12_run (by decide +kernel)

private def box26365_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram11_right.bind (run row26365Orientation.signs 32 0xb472b28182b7b4a6b1a5a165b274b472b681b281b561b4a6b1a6b1a5b53265a1b681b321b6a8b287b1a587b2b382b532a86187618261a821b3217160b287b1a6b1a5a165619487b29162b53265a18761a2618261b287a186a165619487b291627642714265a187618261a82171609140b2877196a1866194a27487647492916296427642714290426042a821))).map Grid.toRows)
private def box26365_10_gram13_run0 : Option (Grid 12) := box26365_10_gram13_run0Rows.map Grid.ofRows
private theorem box26365_10_gram13_run0_eq : (box26365_10_gram11_right.bind (run row26365Orientation.signs 32 0xb472b28182b7b4a6b1a5a165b274b472b681b281b561b4a6b1a6b1a5b53265a1b681b321b6a8b287b1a587b2b382b532a86187618261a821b3217160b287b1a6b1a5a165619487b29162b53265a18761a2618261b287a186a165619487b291627642714265a187618261a82171609140b2877196a1866194a27487647492916296427642714290426042a821)) = box26365_10_gram13_run0 := by decide +kernel

private def box26365_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram13_run0.bind (run row26365Orientation.signs 32 0xb472b28182b7b4a6b1a5a165b274b472b681b281b561b4a6b1a6b1a5b53265a1b681b321b6a8b287b1a587b2b382b532a86187618261a821b3217160b287b1a6b1a5a165619487b29162b532))).map Grid.toRows)
private def box26365_10_gram13_run32 : Option (Grid 12) := box26365_10_gram13_run32Rows.map Grid.ofRows
private theorem box26365_10_gram13_run32_eq : (box26365_10_gram13_run0.bind (run row26365Orientation.signs 32 0xb472b28182b7b4a6b1a5a165b274b472b681b281b561b4a6b1a6b1a5b53265a1b681b321b6a8b287b1a587b2b382b532a86187618261a821b3217160b287b1a6b1a5a165619487b29162b532)) = box26365_10_gram13_run32 := by decide +kernel

private def box26365_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram13_run32.bind (run row26365Orientation.signs 6 0xb472b28182b7b4a6b1a5a165))).map Grid.toRows)
private def box26365_10_gram13_run64 : Option (Grid 12) := box26365_10_gram13_run64Rows.map Grid.ofRows
private theorem box26365_10_gram13_run64_eq : (box26365_10_gram13_run32.bind (run row26365Orientation.signs 6 0xb472b28182b7b4a6b1a5a165)) = box26365_10_gram13_run64 := by decide +kernel

private theorem box26365_10_gram13_run : box26365_10_gram11_right.bind (run row26365Orientation.signs 70 0xb472b28182b7b4a6b1a5a165b274b472b681b281b561b4a6b1a6b1a5b53265a1b681b321b6a8b287b1a587b2b382b532a86187618261a821b3217160b287b1a6b1a5a165619487b29162b53265a18761a2618261b287a186a165619487b291627642714265a187618261a82171609140b2877196a1866194a27487647492916296427642714290426042a821) = box26365_10_gram13_run64 :=
  run_from_eq row26365Orientation.signs 32 38 0xb472b28182b7b4a6b1a5a165b274b472b681b281b561b4a6b1a6b1a5b53265a1b681b321b6a8b287b1a587b2b382b532a86187618261a821b3217160b287b1a6b1a5a165619487b29162b53265a18761a2618261b287a186a165619487b291627642714265a187618261a82171609140b2877196a1866194a27487647492916296427642714290426042a821 box26365_10_gram13_run0_eq (run_from_eq row26365Orientation.signs 32 6 0xb472b28182b7b4a6b1a5a165b274b472b681b281b561b4a6b1a6b1a5b53265a1b681b321b6a8b287b1a587b2b382b532a86187618261a821b3217160b287b1a6b1a5a165619487b29162b532 box26365_10_gram13_run32_eq (box26365_10_gram13_run64_eq))

def box26365_10_gram13 : Tree 12 := .close 70 0xb472b28182b7b4a6b1a5a165b274b472b681b281b561b4a6b1a6b1a5b53265a1b681b321b6a8b287b1a587b2b382b532a86187618261a821b3217160b287b1a6b1a5a165619487b29162b53265a18761a2618261b287a186a165619487b291627642714265a187618261a82171609140b2877196a1866194a27487647492916296427642714290426042a821
private theorem box26365_10_gram13_checked : box26365_10_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram13_run (by decide +kernel)

def box26365_10_gram11 : Tree 12 := .split 9 0xa16565219140913090727042a27452937492 2 4 (-132857114069281) box26365_10_gram12 box26365_10_gram13
private theorem box26365_10_gram11_checked : box26365_10_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram11_run box26365_10_gram11_left_eq box26365_10_gram11_right_eq box26365_10_gram12_checked box26365_10_gram13_checked

def box26365_10_gram7 : Tree 12 := .split 3 0x843232402140 2 9 (-196386305661617) box26365_10_gram8 box26365_10_gram11
private theorem box26365_10_gram7_checked : box26365_10_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram7_run box26365_10_gram7_left_eq box26365_10_gram7_right_eq box26365_10_gram8_checked box26365_10_gram11_checked

private theorem box26365_10_gram14_run : box26365_10_gram6_right.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram6_right :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram6_right

private def box26365_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram6_right 0 0 2 9 (-196386305661617) false).map Grid.toRows)
private def box26365_10_gram14_left : Option (Grid 12) := box26365_10_gram14_leftRows.map Grid.ofRows
private theorem box26365_10_gram14_left_eq : splitChild? row26365Orientation.signs box26365_10_gram6_right 0 0 2 9 (-196386305661617) false = box26365_10_gram14_left := by decide +kernel

private def box26365_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram6_right 0 0 2 9 (-196386305661617) true).map Grid.toRows)
private def box26365_10_gram14_right : Option (Grid 12) := box26365_10_gram14_rightRows.map Grid.ofRows
private theorem box26365_10_gram14_right_eq : splitChild? row26365Orientation.signs box26365_10_gram6_right 0 0 2 9 (-196386305661617) true = box26365_10_gram14_right := by decide +kernel

private def box26365_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram14_left.bind (run row26365Orientation.signs 6 0xa18690727042a821a2947492))).map Grid.toRows)
private def box26365_10_gram15_run0 : Option (Grid 12) := box26365_10_gram15_run0Rows.map Grid.ofRows
private theorem box26365_10_gram15_run0_eq : (box26365_10_gram14_left.bind (run row26365Orientation.signs 6 0xa18690727042a821a2947492)) = box26365_10_gram15_run0 := by decide +kernel

private theorem box26365_10_gram15_run : box26365_10_gram14_left.bind (run row26365Orientation.signs 6 0xa18690727042a821a2947492) = box26365_10_gram15_run0 :=
  box26365_10_gram15_run0_eq

private def box26365_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram15_run0 0 0 2 4 (-116405802517139) false).map Grid.toRows)
private def box26365_10_gram15_left : Option (Grid 12) := box26365_10_gram15_leftRows.map Grid.ofRows
private theorem box26365_10_gram15_left_eq : splitChild? row26365Orientation.signs box26365_10_gram15_run0 0 0 2 4 (-116405802517139) false = box26365_10_gram15_left := by decide +kernel

private def box26365_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram15_run0 0 0 2 4 (-116405802517139) true).map Grid.toRows)
private def box26365_10_gram15_right : Option (Grid 12) := box26365_10_gram15_rightRows.map Grid.ofRows
private theorem box26365_10_gram15_right_eq : splitChild? row26365Orientation.signs box26365_10_gram15_run0 0 0 2 4 (-116405802517139) true = box26365_10_gram15_right := by decide +kernel

private def box26365_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram15_left.bind (run row26365Orientation.signs 32 0x71b8b1a5b5a2b182714252a18761a26182612140b287b1a681a67196a186a1656194219487646593a82184609340634091409130a1656094a2746593529374929642764271429042a2612140))).map Grid.toRows)
private def box26365_10_gram16_run0 : Option (Grid 12) := box26365_10_gram16_run0Rows.map Grid.ofRows
private theorem box26365_10_gram16_run0_eq : (box26365_10_gram15_left.bind (run row26365Orientation.signs 32 0x71b8b1a5b5a2b182714252a18761a26182612140b287b1a681a67196a186a1656194219487646593a82184609340634091409130a1656094a2746593529374929642764271429042a2612140)) = box26365_10_gram16_run0 := by decide +kernel

private def box26365_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram16_run0.bind (run row26365Orientation.signs 6 0x71b8b1a5b5a2b182714252a1))).map Grid.toRows)
private def box26365_10_gram16_run32 : Option (Grid 12) := box26365_10_gram16_run32Rows.map Grid.ofRows
private theorem box26365_10_gram16_run32_eq : (box26365_10_gram16_run0.bind (run row26365Orientation.signs 6 0x71b8b1a5b5a2b182714252a1)) = box26365_10_gram16_run32 := by decide +kernel

private theorem box26365_10_gram16_run : box26365_10_gram15_left.bind (run row26365Orientation.signs 38 0x71b8b1a5b5a2b182714252a18761a26182612140b287b1a681a67196a186a1656194219487646593a82184609340634091409130a1656094a2746593529374929642764271429042a2612140) = box26365_10_gram16_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0x71b8b1a5b5a2b182714252a18761a26182612140b287b1a681a67196a186a1656194219487646593a82184609340634091409130a1656094a2746593529374929642764271429042a2612140 box26365_10_gram16_run0_eq (box26365_10_gram16_run32_eq)

def box26365_10_gram16 : Tree 12 := .close 38 0x71b8b1a5b5a2b182714252a18761a26182612140b287b1a681a67196a186a1656194219487646593a82184609340634091409130a1656094a2746593529374929642764271429042a2612140
private theorem box26365_10_gram16_checked : box26365_10_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram16_run (by decide +kernel)

private def box26365_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram15_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a261826152613241872176216321532163402140b287b1a681a6a186a16561942194659352937642714260428761a821872163409140714091307120a2946094749296427642714290427042a261))).map Grid.toRows)
private def box26365_10_gram17_run0 : Option (Grid 12) := box26365_10_gram17_run0Rows.map Grid.ofRows
private theorem box26365_10_gram17_run0_eq : (box26365_10_gram15_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a261826152613241872176216321532163402140b287b1a681a6a186a16561942194659352937642714260428761a821872163409140714091307120a2946094749296427642714290427042a261)) = box26365_10_gram17_run0 := by decide +kernel

private def box26365_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram17_run0.bind (run row26365Orientation.signs 20 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a261826152613241872176216321))).map Grid.toRows)
private def box26365_10_gram17_run32 : Option (Grid 12) := box26365_10_gram17_run32Rows.map Grid.ofRows
private theorem box26365_10_gram17_run32_eq : (box26365_10_gram17_run0.bind (run row26365Orientation.signs 20 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a261826152613241872176216321)) = box26365_10_gram17_run32 := by decide +kernel

private theorem box26365_10_gram17_run : box26365_10_gram15_right.bind (run row26365Orientation.signs 52 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a261826152613241872176216321532163402140b287b1a681a6a186a16561942194659352937642714260428761a821872163409140714091307120a2946094749296427642714290427042a261) = box26365_10_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a261826152613241872176216321532163402140b287b1a681a6a186a16561942194659352937642714260428761a821872163409140714091307120a2946094749296427642714290427042a261 box26365_10_gram17_run0_eq (box26365_10_gram17_run32_eq)

def box26365_10_gram17 : Tree 12 := .close 52 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a261826152613241872176216321532163402140b287b1a681a6a186a16561942194659352937642714260428761a821872163409140714091307120a2946094749296427642714290427042a261
private theorem box26365_10_gram17_checked : box26365_10_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram17_run (by decide +kernel)

def box26365_10_gram15 : Tree 12 := .split 6 0xa18690727042a821a2947492 2 4 (-116405802517139) box26365_10_gram16 box26365_10_gram17
private theorem box26365_10_gram15_checked : box26365_10_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram15_run box26365_10_gram15_left_eq box26365_10_gram15_right_eq box26365_10_gram16_checked box26365_10_gram17_checked

private def box26365_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_10_gram18_run0 : Option (Grid 12) := box26365_10_gram18_run0Rows.map Grid.ofRows
private theorem box26365_10_gram18_run0_eq : (box26365_10_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_10_gram18_run0 := by decide +kernel

private theorem box26365_10_gram18_run : box26365_10_gram14_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_10_gram18_run0 :=
  box26365_10_gram18_run0_eq

private def box26365_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram18_run0 0 0 2 4 (-116405802517139) false).map Grid.toRows)
private def box26365_10_gram18_left : Option (Grid 12) := box26365_10_gram18_leftRows.map Grid.ofRows
private theorem box26365_10_gram18_left_eq : splitChild? row26365Orientation.signs box26365_10_gram18_run0 0 0 2 4 (-116405802517139) false = box26365_10_gram18_left := by decide +kernel

private def box26365_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram18_run0 0 0 2 4 (-116405802517139) true).map Grid.toRows)
private def box26365_10_gram18_right : Option (Grid 12) := box26365_10_gram18_rightRows.map Grid.ofRows
private theorem box26365_10_gram18_right_eq : splitChild? row26365Orientation.signs box26365_10_gram18_run0 0 0 2 4 (-116405802517139) true = box26365_10_gram18_right := by decide +kernel

private def box26365_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram18_left.bind (run row26365Orientation.signs 32 0xb072b032b281b2718261b3213240b1a681a6a186b1a5a1656194b682b382b08291627142b532813265a152a1a261826180613241a821532121407120b287a186a1656194219487646593529370426042a82184609340634091409130a16560946593709276429042a2616340a274749290729642704232402140))).map Grid.toRows)
private def box26365_10_gram19_run0 : Option (Grid 12) := box26365_10_gram19_run0Rows.map Grid.ofRows
private theorem box26365_10_gram19_run0_eq : (box26365_10_gram18_left.bind (run row26365Orientation.signs 32 0xb072b032b281b2718261b3213240b1a681a6a186b1a5a1656194b682b382b08291627142b532813265a152a1a261826180613241a821532121407120b287a186a1656194219487646593529370426042a82184609340634091409130a16560946593709276429042a2616340a274749290729642704232402140)) = box26365_10_gram19_run0 := by decide +kernel

private def box26365_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram19_run0.bind (run row26365Orientation.signs 29 0xb072b032b281b2718261b3213240b1a681a6a186b1a5a1656194b682b382b08291627142b532813265a152a1a261826180613241a82153212140))).map Grid.toRows)
private def box26365_10_gram19_run32 : Option (Grid 12) := box26365_10_gram19_run32Rows.map Grid.ofRows
private theorem box26365_10_gram19_run32_eq : (box26365_10_gram19_run0.bind (run row26365Orientation.signs 29 0xb072b032b281b2718261b3213240b1a681a6a186b1a5a1656194b682b382b08291627142b532813265a152a1a261826180613241a82153212140)) = box26365_10_gram19_run32 := by decide +kernel

private theorem box26365_10_gram19_run : box26365_10_gram18_left.bind (run row26365Orientation.signs 61 0xb072b032b281b2718261b3213240b1a681a6a186b1a5a1656194b682b382b08291627142b532813265a152a1a261826180613241a821532121407120b287a186a1656194219487646593529370426042a82184609340634091409130a16560946593709276429042a2616340a274749290729642704232402140) = box26365_10_gram19_run32 :=
  run_from_eq row26365Orientation.signs 32 29 0xb072b032b281b2718261b3213240b1a681a6a186b1a5a1656194b682b382b08291627142b532813265a152a1a261826180613241a821532121407120b287a186a1656194219487646593529370426042a82184609340634091409130a16560946593709276429042a2616340a274749290729642704232402140 box26365_10_gram19_run0_eq (box26365_10_gram19_run32_eq)

def box26365_10_gram19 : Tree 12 := .close 61 0xb072b032b281b2718261b3213240b1a681a6a186b1a5a1656194b682b382b08291627142b532813265a152a1a261826180613241a821532121407120b287a186a1656194219487646593529370426042a82184609340634091409130a16560946593709276429042a2616340a274749290729642704232402140
private theorem box26365_10_gram19_checked : box26365_10_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram19_run (by decide +kernel)

private def box26365_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram18_right.bind (run row26365Orientation.signs 32 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a1866194219452938761a82187219140714091307130a165a2747364a2646593749296427642714290427042))).map Grid.toRows)
private def box26365_10_gram20_run0 : Option (Grid 12) := box26365_10_gram20_run0Rows.map Grid.ofRows
private theorem box26365_10_gram20_run0_eq : (box26365_10_gram18_right.bind (run row26365Orientation.signs 32 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a1866194219452938761a82187219140714091307130a165a2747364a2646593749296427642714290427042)) = box26365_10_gram20_run0 := by decide +kernel

private def box26365_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram20_run0.bind (run row26365Orientation.signs 7 0x71b8b1a5a165b182b532813265a1))).map Grid.toRows)
private def box26365_10_gram20_run32 : Option (Grid 12) := box26365_10_gram20_run32Rows.map Grid.ofRows
private theorem box26365_10_gram20_run32_eq : (box26365_10_gram20_run0.bind (run row26365Orientation.signs 7 0x71b8b1a5a165b182b532813265a1)) = box26365_10_gram20_run32 := by decide +kernel

private theorem box26365_10_gram20_run : box26365_10_gram18_right.bind (run row26365Orientation.signs 39 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a1866194219452938761a82187219140714091307130a165a2747364a2646593749296427642714290427042) = box26365_10_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a1866194219452938761a82187219140714091307130a165a2747364a2646593749296427642714290427042 box26365_10_gram20_run0_eq (box26365_10_gram20_run32_eq)

def box26365_10_gram20 : Tree 12 := .close 39 0x71b8b1a5a165b182b532813265a152a18761a26182615261324153212140b287b1a6a1866194219452938761a82187219140714091307130a165a2747364a2646593749296427642714290427042
private theorem box26365_10_gram20_checked : box26365_10_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram20_run (by decide +kernel)

def box26365_10_gram18 : Tree 12 := .split 3 0x907270427492 2 4 (-116405802517139) box26365_10_gram19 box26365_10_gram20
private theorem box26365_10_gram18_checked : box26365_10_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram18_run box26365_10_gram18_left_eq box26365_10_gram18_right_eq box26365_10_gram19_checked box26365_10_gram20_checked

def box26365_10_gram14 : Tree 12 := .split 0 0x0 2 9 (-196386305661617) box26365_10_gram15 box26365_10_gram18
private theorem box26365_10_gram14_checked : box26365_10_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram14_run box26365_10_gram14_left_eq box26365_10_gram14_right_eq box26365_10_gram15_checked box26365_10_gram18_checked

def box26365_10_gram6 : Tree 12 := .split 0 0x0 2 4 (-124631458293210) box26365_10_gram7 box26365_10_gram14
theorem box26365_10_gram6_checked : box26365_10_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram6_run box26365_10_gram6_left_eq box26365_10_gram6_right_eq box26365_10_gram7_checked box26365_10_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
