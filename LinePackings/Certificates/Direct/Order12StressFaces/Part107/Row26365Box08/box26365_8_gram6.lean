module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

/-! # Gram checks for row 26365 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram5_left.bind (run row26365Orientation.signs 4 0x7364769274929642))).map Grid.toRows)
private def box26365_8_gram6_run0 : Option (Grid 12) := box26365_8_gram6_run0Rows.map Grid.ofRows
private theorem box26365_8_gram6_run0_eq : (box26365_8_gram5_left.bind (run row26365Orientation.signs 4 0x7364769274929642)) = box26365_8_gram6_run0 := by decide +kernel

private theorem box26365_8_gram6_run : box26365_8_gram5_left.bind (run row26365Orientation.signs 4 0x7364769274929642) = box26365_8_gram6_run0 :=
  box26365_8_gram6_run0_eq

private def box26365_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram6_run0 0 0 2 4 (-126075666209001) false).map Grid.toRows)
private def box26365_8_gram6_left : Option (Grid 12) := box26365_8_gram6_leftRows.map Grid.ofRows
private theorem box26365_8_gram6_left_eq : splitChild? row26365Orientation.signs box26365_8_gram6_run0 0 0 2 4 (-126075666209001) false = box26365_8_gram6_left := by decide +kernel

private def box26365_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram6_run0 0 0 2 4 (-126075666209001) true).map Grid.toRows)
private def box26365_8_gram6_right : Option (Grid 12) := box26365_8_gram6_rightRows.map Grid.ofRows
private theorem box26365_8_gram6_right_eq : splitChild? row26365Orientation.signs box26365_8_gram6_run0 0 0 2 4 (-126075666209001) true = box26365_8_gram6_right := by decide +kernel

private def box26365_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram6_left.bind (run row26365Orientation.signs 5 0x71207042843232402140))).map Grid.toRows)
private def box26365_8_gram7_run0 : Option (Grid 12) := box26365_8_gram7_run0Rows.map Grid.ofRows
private theorem box26365_8_gram7_run0_eq : (box26365_8_gram6_left.bind (run row26365Orientation.signs 5 0x71207042843232402140)) = box26365_8_gram7_run0 := by decide +kernel

private theorem box26365_8_gram7_run : box26365_8_gram6_left.bind (run row26365Orientation.signs 5 0x71207042843232402140) = box26365_8_gram7_run0 :=
  box26365_8_gram7_run0_eq

private def box26365_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram7_run0 0 0 2 9 (-195557695556982) false).map Grid.toRows)
private def box26365_8_gram7_left : Option (Grid 12) := box26365_8_gram7_leftRows.map Grid.ofRows
private theorem box26365_8_gram7_left_eq : splitChild? row26365Orientation.signs box26365_8_gram7_run0 0 0 2 9 (-195557695556982) false = box26365_8_gram7_left := by decide +kernel

private def box26365_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram7_run0 0 0 2 9 (-195557695556982) true).map Grid.toRows)
private def box26365_8_gram7_right : Option (Grid 12) := box26365_8_gram7_rightRows.map Grid.ofRows
private theorem box26365_8_gram7_right_eq : splitChild? row26365Orientation.signs box26365_8_gram7_run0 0 0 2 9 (-195557695556982) true = box26365_8_gram7_right := by decide +kernel

private def box26365_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram7_left.bind (run row26365Orientation.signs 32 0xb287b1a5a16587b2b53265a1b321b287b1a5b1a6a186a16587b2b53265a187618261a821b287a186a165619487b2916265a18761a2618261a821b287a186619487b28761a261a82191409130b287a16587b290727642714270426521b287a274876452937692749291629642))).map Grid.toRows)
private def box26365_8_gram8_run0 : Option (Grid 12) := box26365_8_gram8_run0Rows.map Grid.ofRows
private theorem box26365_8_gram8_run0_eq : (box26365_8_gram7_left.bind (run row26365Orientation.signs 32 0xb287b1a5a16587b2b53265a1b321b287b1a5b1a6a186a16587b2b53265a187618261a821b287a186a165619487b2916265a18761a2618261a821b287a186619487b28761a261a82191409130b287a16587b290727642714270426521b287a274876452937692749291629642)) = box26365_8_gram8_run0 := by decide +kernel

private def box26365_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram8_run0.bind (run row26365Orientation.signs 22 0xb287b1a5a16587b2b53265a1b321b287b1a5b1a6a186a16587b2b53265a187618261a821b287a186a1656194))).map Grid.toRows)
private def box26365_8_gram8_run32 : Option (Grid 12) := box26365_8_gram8_run32Rows.map Grid.ofRows
private theorem box26365_8_gram8_run32_eq : (box26365_8_gram8_run0.bind (run row26365Orientation.signs 22 0xb287b1a5a16587b2b53265a1b321b287b1a5b1a6a186a16587b2b53265a187618261a821b287a186a1656194)) = box26365_8_gram8_run32 := by decide +kernel

private theorem box26365_8_gram8_run : box26365_8_gram7_left.bind (run row26365Orientation.signs 54 0xb287b1a5a16587b2b53265a1b321b287b1a5b1a6a186a16587b2b53265a187618261a821b287a186a165619487b2916265a18761a2618261a821b287a186619487b28761a261a82191409130b287a16587b290727642714270426521b287a274876452937692749291629642) = box26365_8_gram8_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0xb287b1a5a16587b2b53265a1b321b287b1a5b1a6a186a16587b2b53265a187618261a821b287a186a165619487b2916265a18761a2618261a821b287a186619487b28761a261a82191409130b287a16587b290727642714270426521b287a274876452937692749291629642 box26365_8_gram8_run0_eq (box26365_8_gram8_run32_eq)

private def box26365_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram8_run32 0 0 2 4 (-134660705873311) false).map Grid.toRows)
private def box26365_8_gram8_left : Option (Grid 12) := box26365_8_gram8_leftRows.map Grid.ofRows
private theorem box26365_8_gram8_left_eq : splitChild? row26365Orientation.signs box26365_8_gram8_run32 0 0 2 4 (-134660705873311) false = box26365_8_gram8_left := by decide +kernel

private def box26365_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram8_run32 0 0 2 4 (-134660705873311) true).map Grid.toRows)
private def box26365_8_gram8_right : Option (Grid 12) := box26365_8_gram8_rightRows.map Grid.ofRows
private theorem box26365_8_gram8_right_eq : splitChild? row26365Orientation.signs box26365_8_gram8_run32 0 0 2 4 (-134660705873311) true = box26365_8_gram8_right := by decide +kernel

private def box26365_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram8_left.bind (run row26365Orientation.signs 10 0xb483b392b382b972b4728432b281826132402140))).map Grid.toRows)
private def box26365_8_gram9_run0 : Option (Grid 12) := box26365_8_gram9_run0Rows.map Grid.ofRows
private theorem box26365_8_gram9_run0_eq : (box26365_8_gram8_left.bind (run row26365Orientation.signs 10 0xb483b392b382b972b4728432b281826132402140)) = box26365_8_gram9_run0 := by decide +kernel

private theorem box26365_8_gram9_run : box26365_8_gram8_left.bind (run row26365Orientation.signs 10 0xb483b392b382b972b4728432b281826132402140) = box26365_8_gram9_run0 :=
  box26365_8_gram9_run0_eq

def box26365_8_gram9 : Tree 12 := .close 10 0xb483b392b382b972b4728432b281826132402140
private theorem box26365_8_gram9_checked : box26365_8_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram9_run (by decide +kernel)

private def box26365_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram8_right.bind (run row26365Orientation.signs 32 0xb483b392b382b972b472b932b28184ba82b7b28781a6b1a5a1656194b48387b2b382b472b53265a1b281a86187618261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261b321))).map Grid.toRows)
private def box26365_8_gram10_run0 : Option (Grid 12) := box26365_8_gram10_run0Rows.map Grid.ofRows
private theorem box26365_8_gram10_run0_eq : (box26365_8_gram8_right.bind (run row26365Orientation.signs 32 0xb483b392b382b972b472b932b28184ba82b7b28781a6b1a5a1656194b48387b2b382b472b53265a1b281a86187618261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261b321)) = box26365_8_gram10_run0 := by decide +kernel

private def box26365_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram10_run0.bind (run row26365Orientation.signs 16 0xb483b392b382b972b472b932b28184ba82b7b28781a6b1a5a1656194b48387b2))).map Grid.toRows)
private def box26365_8_gram10_run32 : Option (Grid 12) := box26365_8_gram10_run32Rows.map Grid.ofRows
private theorem box26365_8_gram10_run32_eq : (box26365_8_gram10_run0.bind (run row26365Orientation.signs 16 0xb483b392b382b972b472b932b28184ba82b7b28781a6b1a5a1656194b48387b2)) = box26365_8_gram10_run32 := by decide +kernel

private theorem box26365_8_gram10_run : box26365_8_gram8_right.bind (run row26365Orientation.signs 48 0xb483b392b382b972b472b932b28184ba82b7b28781a6b1a5a1656194b48387b2b382b472b53265a1b281a86187618261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261b321) = box26365_8_gram10_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xb483b392b382b972b472b932b28184ba82b7b28781a6b1a5a1656194b48387b2b382b472b53265a1b281a86187618261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261b321 box26365_8_gram10_run0_eq (box26365_8_gram10_run32_eq)

def box26365_8_gram10 : Tree 12 := .close 48 0xb483b392b382b972b472b932b28184ba82b7b28781a6b1a5a1656194b48387b2b382b472b53265a1b281a86187618261a821b32171609140b287b1a6a186b1a5a16561946094876487b27492916296427642714290426042b53265a1a261b321
private theorem box26365_8_gram10_checked : box26365_8_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram10_run (by decide +kernel)

def box26365_8_gram8 : Tree 12 := .split 54 0xb287b1a5a16587b2b53265a1b321b287b1a5b1a6a186a16587b2b53265a187618261a821b287a186a165619487b2916265a18761a2618261a821b287a186619487b28761a261a82191409130b287a16587b290727642714270426521b287a274876452937692749291629642 2 4 (-134660705873311) box26365_8_gram9 box26365_8_gram10
private theorem box26365_8_gram8_checked : box26365_8_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram8_run box26365_8_gram8_left_eq box26365_8_gram8_right_eq box26365_8_gram9_checked box26365_8_gram10_checked

private def box26365_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram7_right.bind (run row26365Orientation.signs 32 0xb287b1a6b1a5a16587b2b53265a1b287a186a16587b265a1a821b287a186a16587b265a1a261a821b287a186619487b291628761a821b287a1657194619487b28761a2616521734091409072714270429130b287a27487645293769274927392907291629642))).map Grid.toRows)
private def box26365_8_gram11_run0 : Option (Grid 12) := box26365_8_gram11_run0Rows.map Grid.ofRows
private theorem box26365_8_gram11_run0_eq : (box26365_8_gram7_right.bind (run row26365Orientation.signs 32 0xb287b1a6b1a5a16587b2b53265a1b287a186a16587b265a1a821b287a186a16587b265a1a261a821b287a186619487b291628761a821b287a1657194619487b28761a2616521734091409072714270429130b287a27487645293769274927392907291629642)) = box26365_8_gram11_run0 := by decide +kernel

private def box26365_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram11_run0.bind (run row26365Orientation.signs 19 0xb287b1a6b1a5a16587b2b53265a1b287a186a16587b265a1a821b287a186a16587b265a1a261))).map Grid.toRows)
private def box26365_8_gram11_run32 : Option (Grid 12) := box26365_8_gram11_run32Rows.map Grid.ofRows
private theorem box26365_8_gram11_run32_eq : (box26365_8_gram11_run0.bind (run row26365Orientation.signs 19 0xb287b1a6b1a5a16587b2b53265a1b287a186a16587b265a1a821b287a186a16587b265a1a261)) = box26365_8_gram11_run32 := by decide +kernel

private theorem box26365_8_gram11_run : box26365_8_gram7_right.bind (run row26365Orientation.signs 51 0xb287b1a6b1a5a16587b2b53265a1b287a186a16587b265a1a821b287a186a16587b265a1a261a821b287a186619487b291628761a821b287a1657194619487b28761a2616521734091409072714270429130b287a27487645293769274927392907291629642) = box26365_8_gram11_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xb287b1a6b1a5a16587b2b53265a1b287a186a16587b265a1a821b287a186a16587b265a1a261a821b287a186619487b291628761a821b287a1657194619487b28761a2616521734091409072714270429130b287a27487645293769274927392907291629642 box26365_8_gram11_run0_eq (box26365_8_gram11_run32_eq)

private def box26365_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram11_run32 0 0 2 4 (-134660705873311) false).map Grid.toRows)
private def box26365_8_gram11_left : Option (Grid 12) := box26365_8_gram11_leftRows.map Grid.ofRows
private theorem box26365_8_gram11_left_eq : splitChild? row26365Orientation.signs box26365_8_gram11_run32 0 0 2 4 (-134660705873311) false = box26365_8_gram11_left := by decide +kernel

private def box26365_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram11_run32 0 0 2 4 (-134660705873311) true).map Grid.toRows)
private def box26365_8_gram11_right : Option (Grid 12) := box26365_8_gram11_rightRows.map Grid.ofRows
private theorem box26365_8_gram11_right_eq : splitChild? row26365Orientation.signs box26365_8_gram11_run32 0 0 2 4 (-134660705873311) true = box26365_8_gram11_right := by decide +kernel

private def box26365_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram11_left.bind (run row26365Orientation.signs 21 0xa086a0b480b4b074b48380437492b382b472b372b0727342704260428432b2818261a051a82132402140))).map Grid.toRows)
private def box26365_8_gram12_run0 : Option (Grid 12) := box26365_8_gram12_run0Rows.map Grid.ofRows
private theorem box26365_8_gram12_run0_eq : (box26365_8_gram11_left.bind (run row26365Orientation.signs 21 0xa086a0b480b4b074b48380437492b382b472b372b0727342704260428432b2818261a051a82132402140)) = box26365_8_gram12_run0 := by decide +kernel

private theorem box26365_8_gram12_run : box26365_8_gram11_left.bind (run row26365Orientation.signs 21 0xa086a0b480b4b074b48380437492b382b472b372b0727342704260428432b2818261a051a82132402140) = box26365_8_gram12_run0 :=
  box26365_8_gram12_run0_eq

def box26365_8_gram12 : Tree 12 := .close 21 0xa086a0b480b4b074b48380437492b382b472b372b0727342704260428432b2818261a051a82132402140
private theorem box26365_8_gram12_checked : box26365_8_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram12_run (by decide +kernel)

private def box26365_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram11_right.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b287b1a5b532b2818761b1a67196b1a5a16587b2b382b53265a1b287a186a16587b27642714265a187618261a821b321b1a67196a1866194a27474929162964276427142))).map Grid.toRows)
private def box26365_8_gram13_run0 : Option (Grid 12) := box26365_8_gram13_run0Rows.map Grid.ofRows
private theorem box26365_8_gram13_run0_eq : (box26365_8_gram11_right.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b287b1a5b532b2818761b1a67196b1a5a16587b2b382b53265a1b287a186a16587b27642714265a187618261a821b321b1a67196a1866194a27474929162964276427142)) = box26365_8_gram13_run0 := by decide +kernel

private def box26365_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram13_run0.bind (run row26365Orientation.signs 8 0xb392b382b972b932b28182b7b287b1a5))).map Grid.toRows)
private def box26365_8_gram13_run32 : Option (Grid 12) := box26365_8_gram13_run32Rows.map Grid.ofRows
private theorem box26365_8_gram13_run32_eq : (box26365_8_gram13_run0.bind (run row26365Orientation.signs 8 0xb392b382b972b932b28182b7b287b1a5)) = box26365_8_gram13_run32 := by decide +kernel

private theorem box26365_8_gram13_run : box26365_8_gram11_right.bind (run row26365Orientation.signs 40 0xb392b382b972b932b28182b7b287b1a5b532b2818761b1a67196b1a5a16587b2b382b53265a1b287a186a16587b27642714265a187618261a821b321b1a67196a1866194a27474929162964276427142) = box26365_8_gram13_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0xb392b382b972b932b28182b7b287b1a5b532b2818761b1a67196b1a5a16587b2b382b53265a1b287a186a16587b27642714265a187618261a821b321b1a67196a1866194a27474929162964276427142 box26365_8_gram13_run0_eq (box26365_8_gram13_run32_eq)

def box26365_8_gram13 : Tree 12 := .close 40 0xb392b382b972b932b28182b7b287b1a5b532b2818761b1a67196b1a5a16587b2b382b53265a1b287a186a16587b27642714265a187618261a821b321b1a67196a1866194a27474929162964276427142
private theorem box26365_8_gram13_checked : box26365_8_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram13_run (by decide +kernel)

def box26365_8_gram11 : Tree 12 := .split 51 0xb287b1a6b1a5a16587b2b53265a1b287a186a16587b265a1a821b287a186a16587b265a1a261a821b287a186619487b291628761a821b287a1657194619487b28761a2616521734091409072714270429130b287a27487645293769274927392907291629642 2 4 (-134660705873311) box26365_8_gram12 box26365_8_gram13
private theorem box26365_8_gram11_checked : box26365_8_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram11_run box26365_8_gram11_left_eq box26365_8_gram11_right_eq box26365_8_gram12_checked box26365_8_gram13_checked

def box26365_8_gram7 : Tree 12 := .split 5 0x71207042843232402140 2 9 (-195557695556982) box26365_8_gram8 box26365_8_gram11
private theorem box26365_8_gram7_checked : box26365_8_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram7_run box26365_8_gram7_left_eq box26365_8_gram7_right_eq box26365_8_gram8_checked box26365_8_gram11_checked

private theorem box26365_8_gram14_run : box26365_8_gram6_right.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram6_right :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram6_right

private def box26365_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram6_right 0 0 2 9 (-195557695556982) false).map Grid.toRows)
private def box26365_8_gram14_left : Option (Grid 12) := box26365_8_gram14_leftRows.map Grid.ofRows
private theorem box26365_8_gram14_left_eq : splitChild? row26365Orientation.signs box26365_8_gram6_right 0 0 2 9 (-195557695556982) false = box26365_8_gram14_left := by decide +kernel

private def box26365_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram6_right 0 0 2 9 (-195557695556982) true).map Grid.toRows)
private def box26365_8_gram14_right : Option (Grid 12) := box26365_8_gram14_rightRows.map Grid.ofRows
private theorem box26365_8_gram14_right_eq : splitChild? row26365Orientation.signs box26365_8_gram6_right 0 0 2 9 (-195557695556982) true = box26365_8_gram14_right := by decide +kernel

private def box26365_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram14_left.bind (run row26365Orientation.signs 5 0x60949072704274929642))).map Grid.toRows)
private def box26365_8_gram15_run0 : Option (Grid 12) := box26365_8_gram15_run0Rows.map Grid.ofRows
private theorem box26365_8_gram15_run0_eq : (box26365_8_gram14_left.bind (run row26365Orientation.signs 5 0x60949072704274929642)) = box26365_8_gram15_run0 := by decide +kernel

private theorem box26365_8_gram15_run : box26365_8_gram14_left.bind (run row26365Orientation.signs 5 0x60949072704274929642) = box26365_8_gram15_run0 :=
  box26365_8_gram15_run0_eq

private def box26365_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram15_run0 0 0 2 4 (-117490626544691) false).map Grid.toRows)
private def box26365_8_gram15_left : Option (Grid 12) := box26365_8_gram15_leftRows.map Grid.ofRows
private theorem box26365_8_gram15_left_eq : splitChild? row26365Orientation.signs box26365_8_gram15_run0 0 0 2 4 (-117490626544691) false = box26365_8_gram15_left := by decide +kernel

private def box26365_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram15_run0 0 0 2 4 (-117490626544691) true).map Grid.toRows)
private def box26365_8_gram15_right : Option (Grid 12) := box26365_8_gram15_rightRows.map Grid.ofRows
private theorem box26365_8_gram15_right_eq : splitChild? row26365Orientation.signs box26365_8_gram15_run0 0 0 2 4 (-117490626544691) true = box26365_8_gram15_right := by decide +kernel

private def box26365_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram15_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132415321714021407120b287b1a681a6a186a16561942194876465935293764271427042a8218460634091409130a1656094a2746593749296429042a26132402140))).map Grid.toRows)
private def box26365_8_gram16_run0 : Option (Grid 12) := box26365_8_gram16_run0Rows.map Grid.ofRows
private theorem box26365_8_gram16_run0_eq : (box26365_8_gram15_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132415321714021407120b287b1a681a6a186a16561942194876465935293764271427042a8218460634091409130a1656094a2746593749296429042a26132402140)) = box26365_8_gram16_run0 := by decide +kernel

private def box26365_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram16_run0.bind (run row26365Orientation.signs 14 0x81b7b1a5a165b1827142b532813265a152a18761a261826152613241))).map Grid.toRows)
private def box26365_8_gram16_run32 : Option (Grid 12) := box26365_8_gram16_run32Rows.map Grid.ofRows
private theorem box26365_8_gram16_run32_eq : (box26365_8_gram16_run0.bind (run row26365Orientation.signs 14 0x81b7b1a5a165b1827142b532813265a152a18761a261826152613241)) = box26365_8_gram16_run32 := by decide +kernel

private theorem box26365_8_gram16_run : box26365_8_gram15_left.bind (run row26365Orientation.signs 46 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132415321714021407120b287b1a681a6a186a16561942194876465935293764271427042a8218460634091409130a1656094a2746593749296429042a26132402140) = box26365_8_gram16_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132415321714021407120b287b1a681a6a186a16561942194876465935293764271427042a8218460634091409130a1656094a2746593749296429042a26132402140 box26365_8_gram16_run0_eq (box26365_8_gram16_run32_eq)

def box26365_8_gram16 : Tree 12 := .close 46 0x81b7b1a5a165b1827142b532813265a152a18761a2618261526132415321714021407120b287b1a681a6a186a16561942194876465935293764271427042a8218460634091409130a1656094a2746593749296429042a26132402140
private theorem box26365_8_gram16_checked : box26365_8_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram16_run (by decide +kernel)

private def box26365_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram15_right.bind (run row26365Orientation.signs 32 0xb1a5a165b563b682b382b182b352b53265a152a1a261826152616321532132402140b287b1a6a186a165619465935293814387613261a82187218460216093406340914071406140913071206120a165a294964276427142904270426042a261))).map Grid.toRows)
private def box26365_8_gram17_run0 : Option (Grid 12) := box26365_8_gram17_run0Rows.map Grid.ofRows
private theorem box26365_8_gram17_run0_eq : (box26365_8_gram15_right.bind (run row26365Orientation.signs 32 0xb1a5a165b563b682b382b182b352b53265a152a1a261826152616321532132402140b287b1a6a186a165619465935293814387613261a82187218460216093406340914071406140913071206120a165a294964276427142904270426042a261)) = box26365_8_gram17_run0 := by decide +kernel

private def box26365_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram17_run0.bind (run row26365Orientation.signs 16 0xb1a5a165b563b682b382b182b352b53265a152a1a26182615261632153213240))).map Grid.toRows)
private def box26365_8_gram17_run32 : Option (Grid 12) := box26365_8_gram17_run32Rows.map Grid.ofRows
private theorem box26365_8_gram17_run32_eq : (box26365_8_gram17_run0.bind (run row26365Orientation.signs 16 0xb1a5a165b563b682b382b182b352b53265a152a1a26182615261632153213240)) = box26365_8_gram17_run32 := by decide +kernel

private theorem box26365_8_gram17_run : box26365_8_gram15_right.bind (run row26365Orientation.signs 48 0xb1a5a165b563b682b382b182b352b53265a152a1a261826152616321532132402140b287b1a6a186a165619465935293814387613261a82187218460216093406340914071406140913071206120a165a294964276427142904270426042a261) = box26365_8_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xb1a5a165b563b682b382b182b352b53265a152a1a261826152616321532132402140b287b1a6a186a165619465935293814387613261a82187218460216093406340914071406140913071206120a165a294964276427142904270426042a261 box26365_8_gram17_run0_eq (box26365_8_gram17_run32_eq)

def box26365_8_gram17 : Tree 12 := .close 48 0xb1a5a165b563b682b382b182b352b53265a152a1a261826152616321532132402140b287b1a6a186a165619465935293814387613261a82187218460216093406340914071406140913071206120a165a294964276427142904270426042a261
private theorem box26365_8_gram17_checked : box26365_8_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram17_run (by decide +kernel)

def box26365_8_gram15 : Tree 12 := .split 5 0x60949072704274929642 2 4 (-117490626544691) box26365_8_gram16 box26365_8_gram17
private theorem box26365_8_gram15_checked : box26365_8_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram15_run box26365_8_gram15_left_eq box26365_8_gram15_right_eq box26365_8_gram16_checked box26365_8_gram17_checked

private def box26365_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram14_right.bind (run row26365Orientation.signs 18 0xa18687b2a821b287a2616340a186a16560946593907287427042a821a165a27474929642))).map Grid.toRows)
private def box26365_8_gram18_run0 : Option (Grid 12) := box26365_8_gram18_run0Rows.map Grid.ofRows
private theorem box26365_8_gram18_run0_eq : (box26365_8_gram14_right.bind (run row26365Orientation.signs 18 0xa18687b2a821b287a2616340a186a16560946593907287427042a821a165a27474929642)) = box26365_8_gram18_run0 := by decide +kernel

private theorem box26365_8_gram18_run : box26365_8_gram14_right.bind (run row26365Orientation.signs 18 0xa18687b2a821b287a2616340a186a16560946593907287427042a821a165a27474929642) = box26365_8_gram18_run0 :=
  box26365_8_gram18_run0_eq

private def box26365_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram18_run0 0 0 2 4 (-117490626544691) false).map Grid.toRows)
private def box26365_8_gram18_left : Option (Grid 12) := box26365_8_gram18_leftRows.map Grid.ofRows
private theorem box26365_8_gram18_left_eq : splitChild? row26365Orientation.signs box26365_8_gram18_run0 0 0 2 4 (-117490626544691) false = box26365_8_gram18_left := by decide +kernel

private def box26365_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram18_run0 0 0 2 4 (-117490626544691) true).map Grid.toRows)
private def box26365_8_gram18_right : Option (Grid 12) := box26365_8_gram18_rightRows.map Grid.ofRows
private theorem box26365_8_gram18_right_eq : splitChild? row26365Orientation.signs box26365_8_gram18_run0 0 0 2 4 (-117490626544691) true = box26365_8_gram18_right := by decide +kernel

private def box26365_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram18_left.bind (run row26365Orientation.signs 32 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074b683b4838043b382b082b4729162b352a742b5328532813265a152a1a8618761a26182613241a82187218421632153216340714021407120b287a186a16561942194876465935293804387b27642714270426042a82184609340634091409130b287a16563946094a27487646593749291629642764290428432a26132402140))).map Grid.toRows)
private def box26365_8_gram19_run0 : Option (Grid 12) := box26365_8_gram19_run0Rows.map Grid.ofRows
private theorem box26365_8_gram19_run0_eq : (box26365_8_gram18_left.bind (run row26365Orientation.signs 32 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074b683b4838043b382b082b4729162b352a742b5328532813265a152a1a8618761a26182613241a82187218421632153216340714021407120b287a186a16561942194876465935293804387b27642714270426042a82184609340634091409130b287a16563946094a27487646593749291629642764290428432a26132402140)) = box26365_8_gram19_run0 := by decide +kernel

private def box26365_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram19_run0.bind (run row26365Orientation.signs 32 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074b683b4838043b382b082b4729162b352a742b5328532813265a152a1a8618761a26182613241a82187218421632153216340714021407120b287a186a1656194))).map Grid.toRows)
private def box26365_8_gram19_run32 : Option (Grid 12) := box26365_8_gram19_run32Rows.map Grid.ofRows
private theorem box26365_8_gram19_run32_eq : (box26365_8_gram19_run0.bind (run row26365Orientation.signs 32 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074b683b4838043b382b082b4729162b352a742b5328532813265a152a1a8618761a26182613241a82187218421632153216340714021407120b287a186a1656194)) = box26365_8_gram19_run32 := by decide +kernel

private def box26365_8_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram19_run32.bind (run row26365Orientation.signs 20 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074))).map Grid.toRows)
private def box26365_8_gram19_run64 : Option (Grid 12) := box26365_8_gram19_run64Rows.map Grid.ofRows
private theorem box26365_8_gram19_run64_eq : (box26365_8_gram19_run32.bind (run row26365Orientation.signs 20 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074)) = box26365_8_gram19_run64 := by decide +kernel

private theorem box26365_8_gram19_run : box26365_8_gram18_left.bind (run row26365Orientation.signs 84 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074b683b4838043b382b082b4729162b352a742b5328532813265a152a1a8618761a26182613241a82187218421632153216340714021407120b287a186a16561942194876465935293804387b27642714270426042a82184609340634091409130b287a16563946094a27487646593749291629642764290428432a26132402140) = box26365_8_gram19_run64 :=
  run_from_eq row26365Orientation.signs 32 52 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074b683b4838043b382b082b4729162b352a742b5328532813265a152a1a8618761a26182613241a82187218421632153216340714021407120b287a186a16561942194876465935293804387b27642714270426042a82184609340634091409130b287a16563946094a27487646593749291629642764290428432a26132402140 box26365_8_gram19_run0_eq (run_from_eq row26365Orientation.signs 32 20 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074b683b4838043b382b082b4729162b352a742b5328532813265a152a1a8618761a26182613241a82187218421632153216340714021407120b287a186a1656194 box26365_8_gram19_run32_eq (box26365_8_gram19_run64_eq))

def box26365_8_gram19 : Tree 12 := .close 84 0xb8718761875175415421b17087ba85baa7b871b8a8b7b087b1a681a6a186b1a5a165a7b46194b074b683b4838043b382b082b4729162b352a742b5328532813265a152a1a8618761a26182613241a82187218421632153216340714021407120b287a186a16561942194876465935293804387b27642714270426042a82184609340634091409130b287a16563946094a27487646593749291629642764290428432a26132402140
private theorem box26365_8_gram19_checked : box26365_8_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram19_run (by decide +kernel)

private def box26365_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram18_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a2618261324187216321532163402140b287b1a6a186a1656194219487646593529360428761a821762184609340634091407140913071206094a274749296427642714290427042a261))).map Grid.toRows)
private def box26365_8_gram20_run0 : Option (Grid 12) := box26365_8_gram20_run0Rows.map Grid.ofRows
private theorem box26365_8_gram20_run0_eq : (box26365_8_gram18_right.bind (run row26365Orientation.signs 32 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a2618261324187216321532163402140b287b1a6a186a1656194219487646593529360428761a821762184609340634091407140913071206094a274749296427642714290427042a261)) = box26365_8_gram20_run0 := by decide +kernel

private def box26365_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram20_run0.bind (run row26365Orientation.signs 18 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a2618261324187216321))).map Grid.toRows)
private def box26365_8_gram20_run32 : Option (Grid 12) := box26365_8_gram20_run32Rows.map Grid.ofRows
private theorem box26365_8_gram20_run32_eq : (box26365_8_gram20_run0.bind (run row26365Orientation.signs 18 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a2618261324187216321)) = box26365_8_gram20_run32 := by decide +kernel

private theorem box26365_8_gram20_run : box26365_8_gram18_right.bind (run row26365Orientation.signs 50 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a2618261324187216321532163402140b287b1a6a186a1656194219487646593529360428761a821762184609340634091407140913071206094a274749296427642714290427042a261) = box26365_8_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a2618261324187216321532163402140b287b1a6a186a1656194219487646593529360428761a821762184609340634091407140913071206094a274749296427642714290427042a261 box26365_8_gram20_run0_eq (box26365_8_gram20_run32_eq)

def box26365_8_gram20 : Tree 12 := .close 50 0x81b7b1a5a165b563b682b382b182b3527142813265a152a18761a2618261324187216321532163402140b287b1a6a186a1656194219487646593529360428761a821762184609340634091407140913071206094a274749296427642714290427042a261
private theorem box26365_8_gram20_checked : box26365_8_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram20_run (by decide +kernel)

def box26365_8_gram18 : Tree 12 := .split 18 0xa18687b2a821b287a2616340a186a16560946593907287427042a821a165a27474929642 2 4 (-117490626544691) box26365_8_gram19 box26365_8_gram20
private theorem box26365_8_gram18_checked : box26365_8_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram18_run box26365_8_gram18_left_eq box26365_8_gram18_right_eq box26365_8_gram19_checked box26365_8_gram20_checked

def box26365_8_gram14 : Tree 12 := .split 0 0x0 2 9 (-195557695556982) box26365_8_gram15 box26365_8_gram18
private theorem box26365_8_gram14_checked : box26365_8_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram14_run box26365_8_gram14_left_eq box26365_8_gram14_right_eq box26365_8_gram15_checked box26365_8_gram18_checked

def box26365_8_gram6 : Tree 12 := .split 4 0x7364769274929642 2 4 (-126075666209001) box26365_8_gram7 box26365_8_gram14
theorem box26365_8_gram6_checked : box26365_8_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram6_run box26365_8_gram6_left_eq box26365_8_gram6_right_eq box26365_8_gram7_checked box26365_8_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
