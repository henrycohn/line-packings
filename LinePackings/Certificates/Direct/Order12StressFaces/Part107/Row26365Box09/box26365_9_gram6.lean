module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

/-! # Gram checks for row 26365 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_9_gram6_run : box26365_9_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram5_left

private def box26365_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram5_left 0 0 2 4 (-125357851518875) false).map Grid.toRows)
private def box26365_9_gram6_left : Option (Grid 12) := box26365_9_gram6_leftRows.map Grid.ofRows
private theorem box26365_9_gram6_left_eq : splitChild? row26365Orientation.signs box26365_9_gram5_left 0 0 2 4 (-125357851518875) false = box26365_9_gram6_left := by decide +kernel

private def box26365_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram5_left 0 0 2 4 (-125357851518875) true).map Grid.toRows)
private def box26365_9_gram6_right : Option (Grid 12) := box26365_9_gram6_rightRows.map Grid.ofRows
private theorem box26365_9_gram6_right_eq : splitChild? row26365Orientation.signs box26365_9_gram5_left 0 0 2 4 (-125357851518875) true = box26365_9_gram6_right := by decide +kernel

private def box26365_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram6_left.bind (run row26365Orientation.signs 5 0x71208043843232402140))).map Grid.toRows)
private def box26365_9_gram7_run0 : Option (Grid 12) := box26365_9_gram7_run0Rows.map Grid.ofRows
private theorem box26365_9_gram7_run0_eq : (box26365_9_gram6_left.bind (run row26365Orientation.signs 5 0x71208043843232402140)) = box26365_9_gram7_run0 := by decide +kernel

private theorem box26365_9_gram7_run : box26365_9_gram6_left.bind (run row26365Orientation.signs 5 0x71208043843232402140) = box26365_9_gram7_run0 :=
  box26365_9_gram7_run0_eq

private def box26365_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram7_run0 0 0 2 9 (-195971939998721) false).map Grid.toRows)
private def box26365_9_gram7_left : Option (Grid 12) := box26365_9_gram7_leftRows.map Grid.ofRows
private theorem box26365_9_gram7_left_eq : splitChild? row26365Orientation.signs box26365_9_gram7_run0 0 0 2 9 (-195971939998721) false = box26365_9_gram7_left := by decide +kernel

private def box26365_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram7_run0 0 0 2 9 (-195971939998721) true).map Grid.toRows)
private def box26365_9_gram7_right : Option (Grid 12) := box26365_9_gram7_rightRows.map Grid.ofRows
private theorem box26365_9_gram7_right_eq : splitChild? row26365Orientation.signs box26365_9_gram7_run0 0 0 2 9 (-195971939998721) true = box26365_9_gram7_right := by decide +kernel

private def box26365_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram7_left.bind (run row26365Orientation.signs 32 0xb287b1a5a16587b2b53265a1b28787b2b287b1a6a18687b2876182615261a821b287619487b291628761a2618261619491409130b287a1658764907276427142704265215293749291629642))).map Grid.toRows)
private def box26365_9_gram8_run0 : Option (Grid 12) := box26365_9_gram8_run0Rows.map Grid.ofRows
private theorem box26365_9_gram8_run0_eq : (box26365_9_gram7_left.bind (run row26365Orientation.signs 32 0xb287b1a5a16587b2b53265a1b28787b2b287b1a6a18687b2876182615261a821b287619487b291628761a2618261619491409130b287a1658764907276427142704265215293749291629642)) = box26365_9_gram8_run0 := by decide +kernel

private def box26365_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram8_run0.bind (run row26365Orientation.signs 6 0xb287b1a5a16587b2b53265a1))).map Grid.toRows)
private def box26365_9_gram8_run32 : Option (Grid 12) := box26365_9_gram8_run32Rows.map Grid.ofRows
private theorem box26365_9_gram8_run32_eq : (box26365_9_gram8_run0.bind (run row26365Orientation.signs 6 0xb287b1a5a16587b2b53265a1)) = box26365_9_gram8_run32 := by decide +kernel

private theorem box26365_9_gram8_run : box26365_9_gram7_left.bind (run row26365Orientation.signs 38 0xb287b1a5a16587b2b53265a1b28787b2b287b1a6a18687b2876182615261a821b287619487b291628761a2618261619491409130b287a1658764907276427142704265215293749291629642) = box26365_9_gram8_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0xb287b1a5a16587b2b53265a1b28787b2b287b1a6a18687b2876182615261a821b287619487b291628761a2618261619491409130b287a1658764907276427142704265215293749291629642 box26365_9_gram8_run0_eq (box26365_9_gram8_run32_eq)

private def box26365_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram8_run32 0 0 2 4 (-133763580743726) false).map Grid.toRows)
private def box26365_9_gram8_left : Option (Grid 12) := box26365_9_gram8_leftRows.map Grid.ofRows
private theorem box26365_9_gram8_left_eq : splitChild? row26365Orientation.signs box26365_9_gram8_run32 0 0 2 4 (-133763580743726) false = box26365_9_gram8_left := by decide +kernel

private def box26365_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram8_run32 0 0 2 4 (-133763580743726) true).map Grid.toRows)
private def box26365_9_gram8_right : Option (Grid 12) := box26365_9_gram8_rightRows.map Grid.ofRows
private theorem box26365_9_gram8_right_eq : splitChild? row26365Orientation.signs box26365_9_gram8_run32 0 0 2 4 (-133763580743726) true = box26365_9_gram8_right := by decide +kernel

private def box26365_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram8_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_9_gram9_run0 : Option (Grid 12) := box26365_9_gram9_run0Rows.map Grid.ofRows
private theorem box26365_9_gram9_run0_eq : (box26365_9_gram8_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_9_gram9_run0 := by decide +kernel

private theorem box26365_9_gram9_run : box26365_9_gram8_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_9_gram9_run0 :=
  box26365_9_gram9_run0_eq

def box26365_9_gram9 : Tree 12 := .close 1 0x4120
private theorem box26365_9_gram9_checked : box26365_9_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram9_run (by decide +kernel)

private def box26365_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram8_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b96182b7b287b4a6b1a681a6b1a5a16587b2b53265a1b681b28187618261b3217160b6a8b28781a6b1a5a165619487b2b38276427142b53265a1a861876182615261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261a821b321))).map Grid.toRows)
private def box26365_9_gram10_run0 : Option (Grid 12) := box26365_9_gram10_run0Rows.map Grid.ofRows
private theorem box26365_9_gram10_run0_eq : (box26365_9_gram8_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b96182b7b287b4a6b1a681a6b1a5a16587b2b53265a1b681b28187618261b3217160b6a8b28781a6b1a5a165619487b2b38276427142b53265a1a861876182615261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261a821b321)) = box26365_9_gram10_run0 := by decide +kernel

private def box26365_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram10_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b96182b7b287b4a6b1a681a6b1a5a16587b2b53265a1b681b28187618261b3217160b6a8b28781a6b1a5a165619487b2b3827642))).map Grid.toRows)
private def box26365_9_gram10_run32 : Option (Grid 12) := box26365_9_gram10_run32Rows.map Grid.ofRows
private theorem box26365_9_gram10_run32_eq : (box26365_9_gram10_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b96182b7b287b4a6b1a681a6b1a5a16587b2b53265a1b681b28187618261b3217160b6a8b28781a6b1a5a165619487b2b3827642)) = box26365_9_gram10_run32 := by decide +kernel

private def box26365_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram10_run32.bind (run row26365Orientation.signs 2 0xb043b392))).map Grid.toRows)
private def box26365_9_gram10_run64 : Option (Grid 12) := box26365_9_gram10_run64Rows.map Grid.ofRows
private theorem box26365_9_gram10_run64_eq : (box26365_9_gram10_run32.bind (run row26365Orientation.signs 2 0xb043b392)) = box26365_9_gram10_run64 := by decide +kernel

private theorem box26365_9_gram10_run : box26365_9_gram8_right.bind (run row26365Orientation.signs 66 0xb043b392b382b082b972b472b072b281b96182b7b287b4a6b1a681a6b1a5a16587b2b53265a1b681b28187618261b3217160b6a8b28781a6b1a5a165619487b2b38276427142b53265a1a861876182615261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261a821b321) = box26365_9_gram10_run64 :=
  run_from_eq row26365Orientation.signs 32 34 0xb043b392b382b082b972b472b072b281b96182b7b287b4a6b1a681a6b1a5a16587b2b53265a1b681b28187618261b3217160b6a8b28781a6b1a5a165619487b2b38276427142b53265a1a861876182615261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261a821b321 box26365_9_gram10_run0_eq (run_from_eq row26365Orientation.signs 32 2 0xb043b392b382b082b972b472b072b281b96182b7b287b4a6b1a681a6b1a5a16587b2b53265a1b681b28187618261b3217160b6a8b28781a6b1a5a165619487b2b3827642 box26365_9_gram10_run32_eq (box26365_9_gram10_run64_eq))

def box26365_9_gram10 : Tree 12 := .close 66 0xb043b392b382b082b972b472b072b281b96182b7b287b4a6b1a681a6b1a5a16587b2b53265a1b681b28187618261b3217160b6a8b28781a6b1a5a165619487b2b38276427142b53265a1a861876182615261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261a821b321
private theorem box26365_9_gram10_checked : box26365_9_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram10_run (by decide +kernel)

def box26365_9_gram8 : Tree 12 := .split 38 0xb287b1a5a16587b2b53265a1b28787b2b287b1a6a18687b2876182615261a821b287619487b291628761a2618261619491409130b287a1658764907276427142704265215293749291629642 2 4 (-133763580743726) box26365_9_gram9 box26365_9_gram10
private theorem box26365_9_gram8_checked : box26365_9_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram8_run box26365_9_gram8_left_eq box26365_9_gram8_right_eq box26365_9_gram9_checked box26365_9_gram10_checked

private def box26365_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram7_right.bind (run row26365Orientation.signs 29 0xb2878761a261a18687b2a821b287a165619487b2916287616521b287619487b2876191409130b287907271427042876452937692749291629642))).map Grid.toRows)
private def box26365_9_gram11_run0 : Option (Grid 12) := box26365_9_gram11_run0Rows.map Grid.ofRows
private theorem box26365_9_gram11_run0_eq : (box26365_9_gram7_right.bind (run row26365Orientation.signs 29 0xb2878761a261a18687b2a821b287a165619487b2916287616521b287619487b2876191409130b287907271427042876452937692749291629642)) = box26365_9_gram11_run0 := by decide +kernel

private theorem box26365_9_gram11_run : box26365_9_gram7_right.bind (run row26365Orientation.signs 29 0xb2878761a261a18687b2a821b287a165619487b2916287616521b287619487b2876191409130b287907271427042876452937692749291629642) = box26365_9_gram11_run0 :=
  box26365_9_gram11_run0_eq

private def box26365_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram11_run0 0 0 2 4 (-133763580743726) false).map Grid.toRows)
private def box26365_9_gram11_left : Option (Grid 12) := box26365_9_gram11_leftRows.map Grid.ofRows
private theorem box26365_9_gram11_left_eq : splitChild? row26365Orientation.signs box26365_9_gram11_run0 0 0 2 4 (-133763580743726) false = box26365_9_gram11_left := by decide +kernel

private def box26365_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram11_run0 0 0 2 4 (-133763580743726) true).map Grid.toRows)
private def box26365_9_gram11_right : Option (Grid 12) := box26365_9_gram11_rightRows.map Grid.ofRows
private theorem box26365_9_gram11_right_eq : splitChild? row26365Orientation.signs box26365_9_gram11_run0 0 0 2 4 (-133763580743726) true = box26365_9_gram11_right := by decide +kernel

private def box26365_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram11_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_9_gram12_run0 : Option (Grid 12) := box26365_9_gram12_run0Rows.map Grid.ofRows
private theorem box26365_9_gram12_run0_eq : (box26365_9_gram11_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_9_gram12_run0 := by decide +kernel

private theorem box26365_9_gram12_run : box26365_9_gram11_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_9_gram12_run0 :=
  box26365_9_gram12_run0_eq

def box26365_9_gram12 : Tree 12 := .close 1 0x4120
private theorem box26365_9_gram12_checked : box26365_9_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram12_run (by decide +kernel)

private def box26365_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram11_right.bind (run row26365Orientation.signs 32 0x82b7b281b1a5a165b53265a1b321b287b1a5a16587b2b382b53265a187618261b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a82171609140b287a18661946094a274876487b27492916296427642714290426042a821))).map Grid.toRows)
private def box26365_9_gram13_run0 : Option (Grid 12) := box26365_9_gram13_run0Rows.map Grid.ofRows
private theorem box26365_9_gram13_run0_eq : (box26365_9_gram11_right.bind (run row26365Orientation.signs 32 0x82b7b281b1a5a165b53265a1b321b287b1a5a16587b2b382b53265a187618261b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a82171609140b287a18661946094a274876487b27492916296427642714290426042a821)) = box26365_9_gram13_run0 := by decide +kernel

private def box26365_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram13_run0.bind (run row26365Orientation.signs 18 0x82b7b281b1a5a165b53265a1b321b287b1a5a16587b2b382b53265a187618261b321b287))).map Grid.toRows)
private def box26365_9_gram13_run32 : Option (Grid 12) := box26365_9_gram13_run32Rows.map Grid.ofRows
private theorem box26365_9_gram13_run32_eq : (box26365_9_gram13_run0.bind (run row26365Orientation.signs 18 0x82b7b281b1a5a165b53265a1b321b287b1a5a16587b2b382b53265a187618261b321b287)) = box26365_9_gram13_run32 := by decide +kernel

private theorem box26365_9_gram13_run : box26365_9_gram11_right.bind (run row26365Orientation.signs 50 0x82b7b281b1a5a165b53265a1b321b287b1a5a16587b2b382b53265a187618261b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a82171609140b287a18661946094a274876487b27492916296427642714290426042a821) = box26365_9_gram13_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0x82b7b281b1a5a165b53265a1b321b287b1a5a16587b2b382b53265a187618261b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a82171609140b287a18661946094a274876487b27492916296427642714290426042a821 box26365_9_gram13_run0_eq (box26365_9_gram13_run32_eq)

def box26365_9_gram13 : Tree 12 := .close 50 0x82b7b281b1a5a165b53265a1b321b287b1a5a16587b2b382b53265a187618261b321b287b1a67196a186b1a5a165619487b2916276427142b53265a187618261a82171609140b287a18661946094a274876487b27492916296427642714290426042a821
private theorem box26365_9_gram13_checked : box26365_9_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram13_run (by decide +kernel)

def box26365_9_gram11 : Tree 12 := .split 29 0xb2878761a261a18687b2a821b287a165619487b2916287616521b287619487b2876191409130b287907271427042876452937692749291629642 2 4 (-133763580743726) box26365_9_gram12 box26365_9_gram13
private theorem box26365_9_gram11_checked : box26365_9_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram11_run box26365_9_gram11_left_eq box26365_9_gram11_right_eq box26365_9_gram12_checked box26365_9_gram13_checked

def box26365_9_gram7 : Tree 12 := .split 5 0x71208043843232402140 2 9 (-195971939998721) box26365_9_gram8 box26365_9_gram11
private theorem box26365_9_gram7_checked : box26365_9_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram7_run box26365_9_gram7_left_eq box26365_9_gram7_right_eq box26365_9_gram8_checked box26365_9_gram11_checked

private theorem box26365_9_gram14_run : box26365_9_gram6_right.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram6_right :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram6_right

private def box26365_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram6_right 0 0 2 9 (-195971939998721) false).map Grid.toRows)
private def box26365_9_gram14_left : Option (Grid 12) := box26365_9_gram14_leftRows.map Grid.ofRows
private theorem box26365_9_gram14_left_eq : splitChild? row26365Orientation.signs box26365_9_gram6_right 0 0 2 9 (-195971939998721) false = box26365_9_gram14_left := by decide +kernel

private def box26365_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram6_right 0 0 2 9 (-195971939998721) true).map Grid.toRows)
private def box26365_9_gram14_right : Option (Grid 12) := box26365_9_gram14_rightRows.map Grid.ofRows
private theorem box26365_9_gram14_right_eq : splitChild? row26365Orientation.signs box26365_9_gram6_right 0 0 2 9 (-195971939998721) true = box26365_9_gram14_right := by decide +kernel

private def box26365_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram14_left.bind (run row26365Orientation.signs 6 0xa18690727042a821a1657492))).map Grid.toRows)
private def box26365_9_gram15_run0 : Option (Grid 12) := box26365_9_gram15_run0Rows.map Grid.ofRows
private theorem box26365_9_gram15_run0_eq : (box26365_9_gram14_left.bind (run row26365Orientation.signs 6 0xa18690727042a821a1657492)) = box26365_9_gram15_run0 := by decide +kernel

private theorem box26365_9_gram15_run : box26365_9_gram14_left.bind (run row26365Orientation.signs 6 0xa18690727042a821a1657492) = box26365_9_gram15_run0 :=
  box26365_9_gram15_run0_eq

private def box26365_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram15_run0 0 0 2 4 (-116952122294024) false).map Grid.toRows)
private def box26365_9_gram15_left : Option (Grid 12) := box26365_9_gram15_leftRows.map Grid.ofRows
private theorem box26365_9_gram15_left_eq : splitChild? row26365Orientation.signs box26365_9_gram15_run0 0 0 2 4 (-116952122294024) false = box26365_9_gram15_left := by decide +kernel

private def box26365_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram15_run0 0 0 2 4 (-116952122294024) true).map Grid.toRows)
private def box26365_9_gram15_right : Option (Grid 12) := box26365_9_gram15_rightRows.map Grid.ofRows
private theorem box26365_9_gram15_right_eq : splitChild? row26365Orientation.signs box26365_9_gram15_run0 0 0 2 4 (-116952122294024) true = box26365_9_gram15_right := by decide +kernel

private def box26365_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram15_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b563b682b382b182b3527142b532813265a152a1b6718761a2618261526132418721632153216340714021407120b287b1a681a6a186b1a5a16561942194876465937642714270426042b532a82184609340634091409130b287a1656094a27487646593529374929642764290428432a26132402140))).map Grid.toRows)
private def box26365_9_gram16_run0 : Option (Grid 12) := box26365_9_gram16_run0Rows.map Grid.ofRows
private theorem box26365_9_gram16_run0_eq : (box26365_9_gram15_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b563b682b382b182b3527142b532813265a152a1b6718761a2618261526132418721632153216340714021407120b287b1a681a6a186b1a5a16561942194876465937642714270426042b532a82184609340634091409130b287a1656094a27487646593529374929642764290428432a26132402140)) = box26365_9_gram16_run0 := by decide +kernel

private def box26365_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram16_run0.bind (run row26365Orientation.signs 30 0x81b7b1a5a165b563b682b382b182b3527142b532813265a152a1b6718761a2618261526132418721632153216340714021407120b287b1a681a6a186))).map Grid.toRows)
private def box26365_9_gram16_run32 : Option (Grid 12) := box26365_9_gram16_run32Rows.map Grid.ofRows
private theorem box26365_9_gram16_run32_eq : (box26365_9_gram16_run0.bind (run row26365Orientation.signs 30 0x81b7b1a5a165b563b682b382b182b3527142b532813265a152a1b6718761a2618261526132418721632153216340714021407120b287b1a681a6a186)) = box26365_9_gram16_run32 := by decide +kernel

private theorem box26365_9_gram16_run : box26365_9_gram15_left.bind (run row26365Orientation.signs 62 0x81b7b1a5a165b563b682b382b182b3527142b532813265a152a1b6718761a2618261526132418721632153216340714021407120b287b1a681a6a186b1a5a16561942194876465937642714270426042b532a82184609340634091409130b287a1656094a27487646593529374929642764290428432a26132402140) = box26365_9_gram16_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0x81b7b1a5a165b563b682b382b182b3527142b532813265a152a1b6718761a2618261526132418721632153216340714021407120b287b1a681a6a186b1a5a16561942194876465937642714270426042b532a82184609340634091409130b287a1656094a27487646593529374929642764290428432a26132402140 box26365_9_gram16_run0_eq (box26365_9_gram16_run32_eq)

def box26365_9_gram16 : Tree 12 := .close 62 0x81b7b1a5a165b563b682b382b182b3527142b532813265a152a1b6718761a2618261526132418721632153216340714021407120b287b1a681a6a186b1a5a16561942194876465937642714270426042b532a82184609340634091409130b287a1656094a27487646593529374929642764290428432a26132402140
private theorem box26365_9_gram16_checked : box26365_9_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram16_run (by decide +kernel)

private def box26365_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram15_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b5a2b182714265a152a18761a261826152612140b287b1a6a186619421948761a8219140714091307130a165a2947364a2646593749296427642714290427042))).map Grid.toRows)
private def box26365_9_gram17_run0 : Option (Grid 12) := box26365_9_gram17_run0Rows.map Grid.ofRows
private theorem box26365_9_gram17_run0_eq : (box26365_9_gram15_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b5a2b182714265a152a18761a261826152612140b287b1a6a186619421948761a8219140714091307130a165a2947364a2646593749296427642714290427042)) = box26365_9_gram17_run0 := by decide +kernel

private def box26365_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram17_run0.bind (run row26365Orientation.signs 3 0x81b7b1a5a165))).map Grid.toRows)
private def box26365_9_gram17_run32 : Option (Grid 12) := box26365_9_gram17_run32Rows.map Grid.ofRows
private theorem box26365_9_gram17_run32_eq : (box26365_9_gram17_run0.bind (run row26365Orientation.signs 3 0x81b7b1a5a165)) = box26365_9_gram17_run32 := by decide +kernel

private theorem box26365_9_gram17_run : box26365_9_gram15_right.bind (run row26365Orientation.signs 35 0x81b7b1a5a165b5a2b182714265a152a18761a261826152612140b287b1a6a186619421948761a8219140714091307130a165a2947364a2646593749296427642714290427042) = box26365_9_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0x81b7b1a5a165b5a2b182714265a152a18761a261826152612140b287b1a6a186619421948761a8219140714091307130a165a2947364a2646593749296427642714290427042 box26365_9_gram17_run0_eq (box26365_9_gram17_run32_eq)

def box26365_9_gram17 : Tree 12 := .close 35 0x81b7b1a5a165b5a2b182714265a152a18761a261826152612140b287b1a6a186619421948761a8219140714091307130a165a2947364a2646593749296427642714290427042
private theorem box26365_9_gram17_checked : box26365_9_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram17_run (by decide +kernel)

def box26365_9_gram15 : Tree 12 := .split 6 0xa18690727042a821a1657492 2 4 (-116952122294024) box26365_9_gram16 box26365_9_gram17
private theorem box26365_9_gram15_checked : box26365_9_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram15_run box26365_9_gram15_left_eq box26365_9_gram15_right_eq box26365_9_gram16_checked box26365_9_gram17_checked

private def box26365_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram14_right.bind (run row26365Orientation.signs 24 0xa18687b2a821b28787b2a2616340b287a186a16560946593907287427042a8216340a165a27460746593769274929642))).map Grid.toRows)
private def box26365_9_gram18_run0 : Option (Grid 12) := box26365_9_gram18_run0Rows.map Grid.ofRows
private theorem box26365_9_gram18_run0_eq : (box26365_9_gram14_right.bind (run row26365Orientation.signs 24 0xa18687b2a821b28787b2a2616340b287a186a16560946593907287427042a8216340a165a27460746593769274929642)) = box26365_9_gram18_run0 := by decide +kernel

private theorem box26365_9_gram18_run : box26365_9_gram14_right.bind (run row26365Orientation.signs 24 0xa18687b2a821b28787b2a2616340b287a186a16560946593907287427042a8216340a165a27460746593769274929642) = box26365_9_gram18_run0 :=
  box26365_9_gram18_run0_eq

private def box26365_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram18_run0 0 0 2 4 (-116952122294024) false).map Grid.toRows)
private def box26365_9_gram18_left : Option (Grid 12) := box26365_9_gram18_leftRows.map Grid.ofRows
private theorem box26365_9_gram18_left_eq : splitChild? row26365Orientation.signs box26365_9_gram18_run0 0 0 2 4 (-116952122294024) false = box26365_9_gram18_left := by decide +kernel

private def box26365_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram18_run0 0 0 2 4 (-116952122294024) true).map Grid.toRows)
private def box26365_9_gram18_right : Option (Grid 12) := box26365_9_gram18_rightRows.map Grid.ofRows
private theorem box26365_9_gram18_right_eq : splitChild? row26365Orientation.signs box26365_9_gram18_run0 0 0 2 4 (-116952122294024) true = box26365_9_gram18_right := by decide +kernel

private def box26365_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram18_left.bind (run row26365Orientation.signs 32 0xb762764276b1b681b281b671b27182617621742171b8b1a681a6a186b1a5a1656194b6829162b532813265a152a18761a26182613241a82187215321714021407120b287a186a1656194219487646593529387b2764271427042a82184609340634091409130b287a16563946094a274876465937492709296427642904260428432a26132402140))).map Grid.toRows)
private def box26365_9_gram19_run0 : Option (Grid 12) := box26365_9_gram19_run0Rows.map Grid.ofRows
private theorem box26365_9_gram19_run0_eq : (box26365_9_gram18_left.bind (run row26365Orientation.signs 32 0xb762764276b1b681b281b671b27182617621742171b8b1a681a6a186b1a5a1656194b6829162b532813265a152a18761a26182613241a82187215321714021407120b287a186a1656194219487646593529387b2764271427042a82184609340634091409130b287a16563946094a274876465937492709296427642904260428432a26132402140)) = box26365_9_gram19_run0 := by decide +kernel

private def box26365_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram19_run0.bind (run row26365Orientation.signs 32 0xb762764276b1b681b281b671b27182617621742171b8b1a681a6a186b1a5a1656194b6829162b532813265a152a18761a26182613241a82187215321714021407120b287a186a165))).map Grid.toRows)
private def box26365_9_gram19_run32 : Option (Grid 12) := box26365_9_gram19_run32Rows.map Grid.ofRows
private theorem box26365_9_gram19_run32_eq : (box26365_9_gram19_run0.bind (run row26365Orientation.signs 32 0xb762764276b1b681b281b671b27182617621742171b8b1a681a6a186b1a5a1656194b6829162b532813265a152a18761a26182613241a82187215321714021407120b287a186a165)) = box26365_9_gram19_run32 := by decide +kernel

private def box26365_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram19_run32.bind (run row26365Orientation.signs 4 0xb762764276b1b681))).map Grid.toRows)
private def box26365_9_gram19_run64 : Option (Grid 12) := box26365_9_gram19_run64Rows.map Grid.ofRows
private theorem box26365_9_gram19_run64_eq : (box26365_9_gram19_run32.bind (run row26365Orientation.signs 4 0xb762764276b1b681)) = box26365_9_gram19_run64 := by decide +kernel

private theorem box26365_9_gram19_run : box26365_9_gram18_left.bind (run row26365Orientation.signs 68 0xb762764276b1b681b281b671b27182617621742171b8b1a681a6a186b1a5a1656194b6829162b532813265a152a18761a26182613241a82187215321714021407120b287a186a1656194219487646593529387b2764271427042a82184609340634091409130b287a16563946094a274876465937492709296427642904260428432a26132402140) = box26365_9_gram19_run64 :=
  run_from_eq row26365Orientation.signs 32 36 0xb762764276b1b681b281b671b27182617621742171b8b1a681a6a186b1a5a1656194b6829162b532813265a152a18761a26182613241a82187215321714021407120b287a186a1656194219487646593529387b2764271427042a82184609340634091409130b287a16563946094a274876465937492709296427642904260428432a26132402140 box26365_9_gram19_run0_eq (run_from_eq row26365Orientation.signs 32 4 0xb762764276b1b681b281b671b27182617621742171b8b1a681a6a186b1a5a1656194b6829162b532813265a152a18761a26182613241a82187215321714021407120b287a186a165 box26365_9_gram19_run32_eq (box26365_9_gram19_run64_eq))

def box26365_9_gram19 : Tree 12 := .close 68 0xb762764276b1b681b281b671b27182617621742171b8b1a681a6a186b1a5a1656194b6829162b532813265a152a18761a26182613241a82187215321714021407120b287a186a1656194219487646593529387b2764271427042a82184609340634091409130b287a16563946094a274876465937492709296427642904260428432a26132402140
private theorem box26365_9_gram19_checked : box26365_9_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram19_run (by decide +kernel)

private def box26365_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram18_right.bind (run row26365Orientation.signs 32 0x71b8b1a5b182b532813252a18761a2618261526132412140b287b1a6a18661742174764271428761a821872171407130a165a2747364a264659374929642764271427042))).map Grid.toRows)
private def box26365_9_gram20_run0 : Option (Grid 12) := box26365_9_gram20_run0Rows.map Grid.ofRows
private theorem box26365_9_gram20_run0_eq : (box26365_9_gram18_right.bind (run row26365Orientation.signs 32 0x71b8b1a5b182b532813252a18761a2618261526132412140b287b1a6a18661742174764271428761a821872171407130a165a2747364a264659374929642764271427042)) = box26365_9_gram20_run0 := by decide +kernel

private def box26365_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram20_run0.bind (run row26365Orientation.signs 2 0x71b8b1a5))).map Grid.toRows)
private def box26365_9_gram20_run32 : Option (Grid 12) := box26365_9_gram20_run32Rows.map Grid.ofRows
private theorem box26365_9_gram20_run32_eq : (box26365_9_gram20_run0.bind (run row26365Orientation.signs 2 0x71b8b1a5)) = box26365_9_gram20_run32 := by decide +kernel

private theorem box26365_9_gram20_run : box26365_9_gram18_right.bind (run row26365Orientation.signs 34 0x71b8b1a5b182b532813252a18761a2618261526132412140b287b1a6a18661742174764271428761a821872171407130a165a2747364a264659374929642764271427042) = box26365_9_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0x71b8b1a5b182b532813252a18761a2618261526132412140b287b1a6a18661742174764271428761a821872171407130a165a2747364a264659374929642764271427042 box26365_9_gram20_run0_eq (box26365_9_gram20_run32_eq)

def box26365_9_gram20 : Tree 12 := .close 34 0x71b8b1a5b182b532813252a18761a2618261526132412140b287b1a6a18661742174764271428761a821872171407130a165a2747364a264659374929642764271427042
private theorem box26365_9_gram20_checked : box26365_9_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram20_run (by decide +kernel)

def box26365_9_gram18 : Tree 12 := .split 24 0xa18687b2a821b28787b2a2616340b287a186a16560946593907287427042a8216340a165a27460746593769274929642 2 4 (-116952122294024) box26365_9_gram19 box26365_9_gram20
private theorem box26365_9_gram18_checked : box26365_9_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram18_run box26365_9_gram18_left_eq box26365_9_gram18_right_eq box26365_9_gram19_checked box26365_9_gram20_checked

def box26365_9_gram14 : Tree 12 := .split 0 0x0 2 9 (-195971939998721) box26365_9_gram15 box26365_9_gram18
private theorem box26365_9_gram14_checked : box26365_9_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram14_run box26365_9_gram14_left_eq box26365_9_gram14_right_eq box26365_9_gram15_checked box26365_9_gram18_checked

def box26365_9_gram6 : Tree 12 := .split 0 0x0 2 4 (-125357851518875) box26365_9_gram7 box26365_9_gram14
theorem box26365_9_gram6_checked : box26365_9_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram6_run box26365_9_gram6_left_eq box26365_9_gram6_right_eq box26365_9_gram7_checked box26365_9_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
