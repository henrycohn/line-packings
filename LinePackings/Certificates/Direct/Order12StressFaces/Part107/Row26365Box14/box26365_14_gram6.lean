module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_14_gram6_run : box26365_14_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram5_left

private def box26365_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram5_left 0 0 2 4 (-121637103537784) false).map Grid.toRows)
private def box26365_14_gram6_left : Option (Grid 12) := box26365_14_gram6_leftRows.map Grid.ofRows
private theorem box26365_14_gram6_left_eq : splitChild? row26365Orientation.signs box26365_14_gram5_left 0 0 2 4 (-121637103537784) false = box26365_14_gram6_left := by decide +kernel

private def box26365_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram5_left 0 0 2 4 (-121637103537784) true).map Grid.toRows)
private def box26365_14_gram6_right : Option (Grid 12) := box26365_14_gram6_rightRows.map Grid.ofRows
private theorem box26365_14_gram6_right_eq : splitChild? row26365Orientation.signs box26365_14_gram5_left 0 0 2 4 (-121637103537784) true = box26365_14_gram6_right := by decide +kernel

private def box26365_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram6_left.bind (run row26365Orientation.signs 4 0x6521529332402140))).map Grid.toRows)
private def box26365_14_gram7_run0 : Option (Grid 12) := box26365_14_gram7_run0Rows.map Grid.ofRows
private theorem box26365_14_gram7_run0_eq : (box26365_14_gram6_left.bind (run row26365Orientation.signs 4 0x6521529332402140)) = box26365_14_gram7_run0 := by decide +kernel

private theorem box26365_14_gram7_run : box26365_14_gram6_left.bind (run row26365Orientation.signs 4 0x6521529332402140) = box26365_14_gram7_run0 :=
  box26365_14_gram7_run0_eq

private def box26365_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram7_run0 0 0 2 9 (-198044980524769) false).map Grid.toRows)
private def box26365_14_gram7_left : Option (Grid 12) := box26365_14_gram7_leftRows.map Grid.ofRows
private theorem box26365_14_gram7_left_eq : splitChild? row26365Orientation.signs box26365_14_gram7_run0 0 0 2 9 (-198044980524769) false = box26365_14_gram7_left := by decide +kernel

private def box26365_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram7_run0 0 0 2 9 (-198044980524769) true).map Grid.toRows)
private def box26365_14_gram7_right : Option (Grid 12) := box26365_14_gram7_rightRows.map Grid.ofRows
private theorem box26365_14_gram7_right_eq : splitChild? row26365Orientation.signs box26365_14_gram7_run0 0 0 2 9 (-198044980524769) true = box26365_14_gram7_right := by decide +kernel

private def box26365_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram7_left.bind (run row26365Orientation.signs 11 0x5293532161949140a165907270429165a29474929642))).map Grid.toRows)
private def box26365_14_gram8_run0 : Option (Grid 12) := box26365_14_gram8_run0Rows.map Grid.ofRows
private theorem box26365_14_gram8_run0_eq : (box26365_14_gram7_left.bind (run row26365Orientation.signs 11 0x5293532161949140a165907270429165a29474929642)) = box26365_14_gram8_run0 := by decide +kernel

private theorem box26365_14_gram8_run : box26365_14_gram7_left.bind (run row26365Orientation.signs 11 0x5293532161949140a165907270429165a29474929642) = box26365_14_gram8_run0 :=
  box26365_14_gram8_run0_eq

private def box26365_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram8_run0 0 0 2 4 (-129134351804322) false).map Grid.toRows)
private def box26365_14_gram8_left : Option (Grid 12) := box26365_14_gram8_leftRows.map Grid.ofRows
private theorem box26365_14_gram8_left_eq : splitChild? row26365Orientation.signs box26365_14_gram8_run0 0 0 2 4 (-129134351804322) false = box26365_14_gram8_left := by decide +kernel

private def box26365_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram8_run0 0 0 2 4 (-129134351804322) true).map Grid.toRows)
private def box26365_14_gram8_right : Option (Grid 12) := box26365_14_gram8_rightRows.map Grid.ofRows
private theorem box26365_14_gram8_right_eq : splitChild? row26365Orientation.signs box26365_14_gram8_run0 0 0 2 4 (-129134351804322) true = box26365_14_gram8_right := by decide +kernel

private def box26365_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram8_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_14_gram9_run0 : Option (Grid 12) := box26365_14_gram9_run0Rows.map Grid.ofRows
private theorem box26365_14_gram9_run0_eq : (box26365_14_gram8_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_14_gram9_run0 := by decide +kernel

private theorem box26365_14_gram9_run : box26365_14_gram8_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_14_gram9_run0 :=
  box26365_14_gram9_run0_eq

def box26365_14_gram9 : Tree 12 := .close 1 0x4120
private theorem box26365_14_gram9_checked : box26365_14_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram9_run (by decide +kernel)

private def box26365_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram8_right.bind (run row26365Orientation.signs 32 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6b1a5a16587b2b5a265a1b681b281b6a8b287b1a5a265a165529387b2b5a265a1a8618761a26182615261a82153217160b287b1a6a186a265a16561949364529387b276427142704265a1876182615261532171609340634091407120b287a186a1656194876474929642764271429042604284325261a8216521632132402140))).map Grid.toRows)
private def box26365_14_gram10_run0 : Option (Grid 12) := box26365_14_gram10_run0Rows.map Grid.ofRows
private theorem box26365_14_gram10_run0_eq : (box26365_14_gram8_right.bind (run row26365Orientation.signs 32 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6b1a5a16587b2b5a265a1b681b281b6a8b287b1a5a265a165529387b2b5a265a1a8618761a26182615261a82153217160b287b1a6a186a265a16561949364529387b276427142704265a1876182615261532171609340634091407120b287a186a1656194876474929642764271429042604284325261a8216521632132402140)) = box26365_14_gram10_run0 := by decide +kernel

private def box26365_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram10_run0.bind (run row26365Orientation.signs 32 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6b1a5a16587b2b5a265a1b681b281b6a8b287b1a5a265a165529387b2b5a265a1a8618761a26182615261a82153217160b287b1a6a186a265a165619493645293))).map Grid.toRows)
private def box26365_14_gram10_run32 : Option (Grid 12) := box26365_14_gram10_run32Rows.map Grid.ofRows
private theorem box26365_14_gram10_run32_eq : (box26365_14_gram10_run0.bind (run row26365Orientation.signs 32 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6b1a5a16587b2b5a265a1b681b281b6a8b287b1a5a265a165529387b2b5a265a1a8618761a26182615261a82153217160b287b1a6a186a265a165619493645293)) = box26365_14_gram10_run32 := by decide +kernel

private def box26365_14_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram10_run32.bind (run row26365Orientation.signs 21 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6))).map Grid.toRows)
private def box26365_14_gram10_run64 : Option (Grid 12) := box26365_14_gram10_run64Rows.map Grid.ofRows
private theorem box26365_14_gram10_run64_eq : (box26365_14_gram10_run32.bind (run row26365Orientation.signs 21 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6)) = box26365_14_gram10_run64 := by decide +kernel

private theorem box26365_14_gram10_run : box26365_14_gram8_right.bind (run row26365Orientation.signs 85 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6b1a5a16587b2b5a265a1b681b281b6a8b287b1a5a265a165529387b2b5a265a1a8618761a26182615261a82153217160b287b1a6a186a265a16561949364529387b276427142704265a1876182615261532171609340634091407120b287a186a1656194876474929642764271429042604284325261a8216521632132402140) = box26365_14_gram10_run64 :=
  run_from_eq row26365Orientation.signs 32 53 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6b1a5a16587b2b5a265a1b681b281b6a8b287b1a5a265a165529387b2b5a265a1a8618761a26182615261a82153217160b287b1a6a186a265a16561949364529387b276427142704265a1876182615261532171609340634091407120b287a186a1656194876474929642764271429042604284325261a8216521632132402140 box26365_14_gram10_run0_eq (run_from_eq row26365Orientation.signs 32 21 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6b1a5a16587b2b5a265a1b681b281b6a8b287b1a5a265a165529387b2b5a265a1a8618761a26182615261a82153217160b287b1a6a186a265a165619493645293 box26365_14_gram10_run32_eq (box26365_14_gram10_run64_eq))

def box26365_14_gram10 : Tree 12 := .close 85 0x87b187217140712021b882b7b29771b6b1a5b964b972b472b6a1b681b2818761b521b28771b6b4a6b1a6b1a5a16587b2b5a265a1b681b281b6a8b287b1a5a265a165529387b2b5a265a1a8618761a26182615261a82153217160b287b1a6a186a265a16561949364529387b276427142704265a1876182615261532171609340634091407120b287a186a1656194876474929642764271429042604284325261a8216521632132402140
private theorem box26365_14_gram10_checked : box26365_14_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram10_run (by decide +kernel)

def box26365_14_gram8 : Tree 12 := .split 11 0x5293532161949140a165907270429165a29474929642 2 4 (-129134351804322) box26365_14_gram9 box26365_14_gram10
private theorem box26365_14_gram8_checked : box26365_14_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram8_run box26365_14_gram8_left_eq box26365_14_gram8_right_eq box26365_14_gram9_checked box26365_14_gram10_checked

private def box26365_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_14_gram11_run0 : Option (Grid 12) := box26365_14_gram11_run0Rows.map Grid.ofRows
private theorem box26365_14_gram11_run0_eq : (box26365_14_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_14_gram11_run0 := by decide +kernel

private theorem box26365_14_gram11_run : box26365_14_gram7_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_14_gram11_run0 :=
  box26365_14_gram11_run0_eq

private def box26365_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram11_run0 0 0 2 4 (-129134351804322) false).map Grid.toRows)
private def box26365_14_gram11_left : Option (Grid 12) := box26365_14_gram11_leftRows.map Grid.ofRows
private theorem box26365_14_gram11_left_eq : splitChild? row26365Orientation.signs box26365_14_gram11_run0 0 0 2 4 (-129134351804322) false = box26365_14_gram11_left := by decide +kernel

private def box26365_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram11_run0 0 0 2 4 (-129134351804322) true).map Grid.toRows)
private def box26365_14_gram11_right : Option (Grid 12) := box26365_14_gram11_rightRows.map Grid.ofRows
private theorem box26365_14_gram11_right_eq : splitChild? row26365Orientation.signs box26365_14_gram11_run0 0 0 2 4 (-129134351804322) true = box26365_14_gram11_right := by decide +kernel

private def box26365_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram11_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_14_gram12_run0 : Option (Grid 12) := box26365_14_gram12_run0Rows.map Grid.ofRows
private theorem box26365_14_gram12_run0_eq : (box26365_14_gram11_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_14_gram12_run0 := by decide +kernel

private theorem box26365_14_gram12_run : box26365_14_gram11_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_14_gram12_run0 :=
  box26365_14_gram12_run0_eq

def box26365_14_gram12 : Tree 12 := .close 1 0x4120
private theorem box26365_14_gram12_checked : box26365_14_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram12_run (by decide +kernel)

private def box26365_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram11_right.bind (run row26365Orientation.signs 32 0xb287a165936487b265a153216340b287a16565a18761826152618521632171607130a186619487647364764271427042a82163219140a1659165a2747492964290426042843232402140))).map Grid.toRows)
private def box26365_14_gram13_run0 : Option (Grid 12) := box26365_14_gram13_run0Rows.map Grid.ofRows
private theorem box26365_14_gram13_run0_eq : (box26365_14_gram11_right.bind (run row26365Orientation.signs 32 0xb287a165936487b265a153216340b287a16565a18761826152618521632171607130a186619487647364764271427042a82163219140a1659165a2747492964290426042843232402140)) = box26365_14_gram13_run0 := by decide +kernel

private def box26365_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram13_run0.bind (run row26365Orientation.signs 5 0xb287a165936487b265a1))).map Grid.toRows)
private def box26365_14_gram13_run32 : Option (Grid 12) := box26365_14_gram13_run32Rows.map Grid.ofRows
private theorem box26365_14_gram13_run32_eq : (box26365_14_gram13_run0.bind (run row26365Orientation.signs 5 0xb287a165936487b265a1)) = box26365_14_gram13_run32 := by decide +kernel

private theorem box26365_14_gram13_run : box26365_14_gram11_right.bind (run row26365Orientation.signs 37 0xb287a165936487b265a153216340b287a16565a18761826152618521632171607130a186619487647364764271427042a82163219140a1659165a2747492964290426042843232402140) = box26365_14_gram13_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xb287a165936487b265a153216340b287a16565a18761826152618521632171607130a186619487647364764271427042a82163219140a1659165a2747492964290426042843232402140 box26365_14_gram13_run0_eq (box26365_14_gram13_run32_eq)

private def box26365_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram13_run32 0 0 2 9 (-192402759915901) false).map Grid.toRows)
private def box26365_14_gram13_left : Option (Grid 12) := box26365_14_gram13_leftRows.map Grid.ofRows
private theorem box26365_14_gram13_left_eq : splitChild? row26365Orientation.signs box26365_14_gram13_run32 0 0 2 9 (-192402759915901) false = box26365_14_gram13_left := by decide +kernel

private def box26365_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram13_run32 0 0 2 9 (-192402759915901) true).map Grid.toRows)
private def box26365_14_gram13_right : Option (Grid 12) := box26365_14_gram13_rightRows.map Grid.ofRows
private theorem box26365_14_gram13_right_eq : splitChild? row26365Orientation.signs box26365_14_gram13_run32 0 0 2 9 (-192402759915901) true = box26365_14_gram13_right := by decide +kernel

private def box26365_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram13_left.bind (run row26365Orientation.signs 32 0xb186b1a5b674b483b582b382b472b372b532b2815261b321532185bab6a882b7b287b1a6a186b1a56194529387b2b5a2b382a8618761a26182615261a82191407140b287a1866194a274876493647364529387b2b69276927492b97290729642))).map Grid.toRows)
private def box26365_14_gram14_run0 : Option (Grid 12) := box26365_14_gram14_run0Rows.map Grid.ofRows
private theorem box26365_14_gram14_run0_eq : (box26365_14_gram13_left.bind (run row26365Orientation.signs 32 0xb186b1a5b674b483b582b382b472b372b532b2815261b321532185bab6a882b7b287b1a6a186b1a56194529387b2b5a2b382a8618761a26182615261a82191407140b287a1866194a274876493647364529387b2b69276927492b97290729642)) = box26365_14_gram14_run0 := by decide +kernel

private def box26365_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram14_run0.bind (run row26365Orientation.signs 16 0xb186b1a5b674b483b582b382b472b372b532b2815261b321532185bab6a882b7))).map Grid.toRows)
private def box26365_14_gram14_run32 : Option (Grid 12) := box26365_14_gram14_run32Rows.map Grid.ofRows
private theorem box26365_14_gram14_run32_eq : (box26365_14_gram14_run0.bind (run row26365Orientation.signs 16 0xb186b1a5b674b483b582b382b472b372b532b2815261b321532185bab6a882b7)) = box26365_14_gram14_run32 := by decide +kernel

private theorem box26365_14_gram14_run : box26365_14_gram13_left.bind (run row26365Orientation.signs 48 0xb186b1a5b674b483b582b382b472b372b532b2815261b321532185bab6a882b7b287b1a6a186b1a56194529387b2b5a2b382a8618761a26182615261a82191407140b287a1866194a274876493647364529387b2b69276927492b97290729642) = box26365_14_gram14_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xb186b1a5b674b483b582b382b472b372b532b2815261b321532185bab6a882b7b287b1a6a186b1a56194529387b2b5a2b382a8618761a26182615261a82191407140b287a1866194a274876493647364529387b2b69276927492b97290729642 box26365_14_gram14_run0_eq (box26365_14_gram14_run32_eq)

def box26365_14_gram14 : Tree 12 := .close 48 0xb186b1a5b674b483b582b382b472b372b532b2815261b321532185bab6a882b7b287b1a6a186b1a56194529387b2b5a2b382a8618761a26182615261a82191407140b287a1866194a274876493647364529387b2b69276927492b97290729642
private theorem box26365_14_gram14_checked : box26365_14_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram14_run (by decide +kernel)

private def box26365_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram13_right.bind (run row26365Orientation.signs 32 0xb982b972987287b1b281b271b961986171b882b7b1a6a186b1a5a165b532813265a1b6818761b32153217140b6a882b7b287b1a6a186b1a5a1656194529387b2916271427042b53265a1a86187618261a821b3215321914071407130b287b1a6a186a276b1a561949864876493647364529387b2b69276927492b97290729642b532a261))).map Grid.toRows)
private def box26365_14_gram15_run0 : Option (Grid 12) := box26365_14_gram15_run0Rows.map Grid.ofRows
private theorem box26365_14_gram15_run0_eq : (box26365_14_gram13_right.bind (run row26365Orientation.signs 32 0xb982b972987287b1b281b271b961986171b882b7b1a6a186b1a5a165b532813265a1b6818761b32153217140b6a882b7b287b1a6a186b1a5a1656194529387b2916271427042b53265a1a86187618261a821b3215321914071407130b287b1a6a186a276b1a561949864876493647364529387b2b69276927492b97290729642b532a261)) = box26365_14_gram15_run0 := by decide +kernel

private def box26365_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram15_run0.bind (run row26365Orientation.signs 32 0xb982b972987287b1b281b271b961986171b882b7b1a6a186b1a5a165b532813265a1b6818761b32153217140b6a882b7b287b1a6a186b1a5a1656194529387b291627142))).map Grid.toRows)
private def box26365_14_gram15_run32 : Option (Grid 12) := box26365_14_gram15_run32Rows.map Grid.ofRows
private theorem box26365_14_gram15_run32_eq : (box26365_14_gram15_run0.bind (run row26365Orientation.signs 32 0xb982b972987287b1b281b271b961986171b882b7b1a6a186b1a5a165b532813265a1b6818761b32153217140b6a882b7b287b1a6a186b1a5a1656194529387b291627142)) = box26365_14_gram15_run32 := by decide +kernel

private def box26365_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram15_run32.bind (run row26365Orientation.signs 2 0xb982b972))).map Grid.toRows)
private def box26365_14_gram15_run64 : Option (Grid 12) := box26365_14_gram15_run64Rows.map Grid.ofRows
private theorem box26365_14_gram15_run64_eq : (box26365_14_gram15_run32.bind (run row26365Orientation.signs 2 0xb982b972)) = box26365_14_gram15_run64 := by decide +kernel

private theorem box26365_14_gram15_run : box26365_14_gram13_right.bind (run row26365Orientation.signs 66 0xb982b972987287b1b281b271b961986171b882b7b1a6a186b1a5a165b532813265a1b6818761b32153217140b6a882b7b287b1a6a186b1a5a1656194529387b2916271427042b53265a1a86187618261a821b3215321914071407130b287b1a6a186a276b1a561949864876493647364529387b2b69276927492b97290729642b532a261) = box26365_14_gram15_run64 :=
  run_from_eq row26365Orientation.signs 32 34 0xb982b972987287b1b281b271b961986171b882b7b1a6a186b1a5a165b532813265a1b6818761b32153217140b6a882b7b287b1a6a186b1a5a1656194529387b2916271427042b53265a1a86187618261a821b3215321914071407130b287b1a6a186a276b1a561949864876493647364529387b2b69276927492b97290729642b532a261 box26365_14_gram15_run0_eq (run_from_eq row26365Orientation.signs 32 2 0xb982b972987287b1b281b271b961986171b882b7b1a6a186b1a5a165b532813265a1b6818761b32153217140b6a882b7b287b1a6a186b1a5a1656194529387b291627142 box26365_14_gram15_run32_eq (box26365_14_gram15_run64_eq))

def box26365_14_gram15 : Tree 12 := .close 66 0xb982b972987287b1b281b271b961986171b882b7b1a6a186b1a5a165b532813265a1b6818761b32153217140b6a882b7b287b1a6a186b1a5a1656194529387b2916271427042b53265a1a86187618261a821b3215321914071407130b287b1a6a186a276b1a561949864876493647364529387b2b69276927492b97290729642b532a261
private theorem box26365_14_gram15_checked : box26365_14_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram15_run (by decide +kernel)

def box26365_14_gram13 : Tree 12 := .split 37 0xb287a165936487b265a153216340b287a16565a18761826152618521632171607130a186619487647364764271427042a82163219140a1659165a2747492964290426042843232402140 2 9 (-192402759915901) box26365_14_gram14 box26365_14_gram15
private theorem box26365_14_gram13_checked : box26365_14_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram13_run box26365_14_gram13_left_eq box26365_14_gram13_right_eq box26365_14_gram14_checked box26365_14_gram15_checked

def box26365_14_gram11 : Tree 12 := .split 3 0x907270427492 2 4 (-129134351804322) box26365_14_gram12 box26365_14_gram13
private theorem box26365_14_gram11_checked : box26365_14_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram11_run box26365_14_gram11_left_eq box26365_14_gram11_right_eq box26365_14_gram12_checked box26365_14_gram13_checked

def box26365_14_gram7 : Tree 12 := .split 4 0x6521529332402140 2 9 (-198044980524769) box26365_14_gram8 box26365_14_gram11
private theorem box26365_14_gram7_checked : box26365_14_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram7_run box26365_14_gram7_left_eq box26365_14_gram7_right_eq box26365_14_gram8_checked box26365_14_gram11_checked

private theorem box26365_14_gram16_run : box26365_14_gram6_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram6_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram6_right

private def box26365_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram6_right 0 0 2 9 (-198044980524769) false).map Grid.toRows)
private def box26365_14_gram16_left : Option (Grid 12) := box26365_14_gram16_leftRows.map Grid.ofRows
private theorem box26365_14_gram16_left_eq : splitChild? row26365Orientation.signs box26365_14_gram6_right 0 0 2 9 (-198044980524769) false = box26365_14_gram16_left := by decide +kernel

private def box26365_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram6_right 0 0 2 9 (-198044980524769) true).map Grid.toRows)
private def box26365_14_gram16_right : Option (Grid 12) := box26365_14_gram16_rightRows.map Grid.ofRows
private theorem box26365_14_gram16_right_eq : splitChild? row26365Orientation.signs box26365_14_gram6_right 0 0 2 9 (-198044980524769) true = box26365_14_gram16_right := by decide +kernel

private def box26365_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram16_left.bind (run row26365Orientation.signs 32 0xb287a165619465a1a261a186a1659165619465a1a186a1659165619465a1a165916565a1a1866194a82185219140a186a165619490727042a8216521a1659165a2946593529374929642))).map Grid.toRows)
private def box26365_14_gram17_run0 : Option (Grid 12) := box26365_14_gram17_run0Rows.map Grid.ofRows
private theorem box26365_14_gram17_run0_eq : (box26365_14_gram16_left.bind (run row26365Orientation.signs 32 0xb287a165619465a1a261a186a1659165619465a1a186a1659165619465a1a165916565a1a1866194a82185219140a186a165619490727042a8216521a1659165a2946593529374929642)) = box26365_14_gram17_run0 := by decide +kernel

private def box26365_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram17_run0.bind (run row26365Orientation.signs 5 0xb287a165619465a1a261))).map Grid.toRows)
private def box26365_14_gram17_run32 : Option (Grid 12) := box26365_14_gram17_run32Rows.map Grid.ofRows
private theorem box26365_14_gram17_run32_eq : (box26365_14_gram17_run0.bind (run row26365Orientation.signs 5 0xb287a165619465a1a261)) = box26365_14_gram17_run32 := by decide +kernel

private theorem box26365_14_gram17_run : box26365_14_gram16_left.bind (run row26365Orientation.signs 37 0xb287a165619465a1a261a186a1659165619465a1a186a1659165619465a1a165916565a1a1866194a82185219140a186a165619490727042a8216521a1659165a2946593529374929642) = box26365_14_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xb287a165619465a1a261a186a1659165619465a1a186a1659165619465a1a165916565a1a1866194a82185219140a186a165619490727042a8216521a1659165a2946593529374929642 box26365_14_gram17_run0_eq (box26365_14_gram17_run32_eq)

private def box26365_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram17_run32 0 0 2 4 (-114139855271246) false).map Grid.toRows)
private def box26365_14_gram17_left : Option (Grid 12) := box26365_14_gram17_leftRows.map Grid.ofRows
private theorem box26365_14_gram17_left_eq : splitChild? row26365Orientation.signs box26365_14_gram17_run32 0 0 2 4 (-114139855271246) false = box26365_14_gram17_left := by decide +kernel

private def box26365_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram17_run32 0 0 2 4 (-114139855271246) true).map Grid.toRows)
private def box26365_14_gram17_right : Option (Grid 12) := box26365_14_gram17_rightRows.map Grid.ofRows
private theorem box26365_14_gram17_right_eq : splitChild? row26365Orientation.signs box26365_14_gram17_run32 0 0 2 4 (-114139855271246) true = box26365_14_gram17_right := by decide +kernel

private def box26365_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram17_left.bind (run row26365Orientation.signs 27 0x6581856185baa861b561b1a6a186b1a5a1656194b5a2b6a165a1b681b6a8b1a6a186b1a5916561945293b5a29642a861a82132402140))).map Grid.toRows)
private def box26365_14_gram18_run0 : Option (Grid 12) := box26365_14_gram18_run0Rows.map Grid.ofRows
private theorem box26365_14_gram18_run0_eq : (box26365_14_gram17_left.bind (run row26365Orientation.signs 27 0x6581856185baa861b561b1a6a186b1a5a1656194b5a2b6a165a1b681b6a8b1a6a186b1a5916561945293b5a29642a861a82132402140)) = box26365_14_gram18_run0 := by decide +kernel

private theorem box26365_14_gram18_run : box26365_14_gram17_left.bind (run row26365Orientation.signs 27 0x6581856185baa861b561b1a6a186b1a5a1656194b5a2b6a165a1b681b6a8b1a6a186b1a5916561945293b5a29642a861a82132402140) = box26365_14_gram18_run0 :=
  box26365_14_gram18_run0_eq

def box26365_14_gram18 : Tree 12 := .close 27 0x6581856185baa861b561b1a6a186b1a5a1656194b5a2b6a165a1b681b6a8b1a6a186b1a5916561945293b5a29642a861a82132402140
private theorem box26365_14_gram18_checked : box26365_14_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram18_run (by decide +kernel)

private def box26365_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram17_right.bind (run row26365Orientation.signs 32 0xb074b483b382b472b372b072b2818261324173402140b28781a6b1a5a1656194219487647364b5a2704265a16381a26184609140a186619460947492964276429042))).map Grid.toRows)
private def box26365_14_gram19_run0 : Option (Grid 12) := box26365_14_gram19_run0Rows.map Grid.ofRows
private theorem box26365_14_gram19_run0_eq : (box26365_14_gram17_right.bind (run row26365Orientation.signs 32 0xb074b483b382b472b372b072b2818261324173402140b28781a6b1a5a1656194219487647364b5a2704265a16381a26184609140a186619460947492964276429042)) = box26365_14_gram19_run0 := by decide +kernel

private def box26365_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram19_run0.bind (run row26365Orientation.signs 1 0xb074))).map Grid.toRows)
private def box26365_14_gram19_run32 : Option (Grid 12) := box26365_14_gram19_run32Rows.map Grid.ofRows
private theorem box26365_14_gram19_run32_eq : (box26365_14_gram19_run0.bind (run row26365Orientation.signs 1 0xb074)) = box26365_14_gram19_run32 := by decide +kernel

private theorem box26365_14_gram19_run : box26365_14_gram17_right.bind (run row26365Orientation.signs 33 0xb074b483b382b472b372b072b2818261324173402140b28781a6b1a5a1656194219487647364b5a2704265a16381a26184609140a186619460947492964276429042) = box26365_14_gram19_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0xb074b483b382b472b372b072b2818261324173402140b28781a6b1a5a1656194219487647364b5a2704265a16381a26184609140a186619460947492964276429042 box26365_14_gram19_run0_eq (box26365_14_gram19_run32_eq)

def box26365_14_gram19 : Tree 12 := .close 33 0xb074b483b382b472b372b072b2818261324173402140b28781a6b1a5a1656194219487647364b5a2704265a16381a26184609140a186619460947492964276429042
private theorem box26365_14_gram19_checked : box26365_14_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram19_run (by decide +kernel)

def box26365_14_gram17 : Tree 12 := .split 37 0xb287a165619465a1a261a186a1659165619465a1a186a1659165619465a1a165916565a1a1866194a82185219140a186a165619490727042a8216521a1659165a2946593529374929642 2 4 (-114139855271246) box26365_14_gram18 box26365_14_gram19
private theorem box26365_14_gram17_checked : box26365_14_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram17_run box26365_14_gram17_left_eq box26365_14_gram17_right_eq box26365_14_gram18_checked box26365_14_gram19_checked

private def box26365_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram16_right.bind (run row26365Orientation.signs 7 0x90727042a165a274659374929642))).map Grid.toRows)
private def box26365_14_gram20_run0 : Option (Grid 12) := box26365_14_gram20_run0Rows.map Grid.ofRows
private theorem box26365_14_gram20_run0_eq : (box26365_14_gram16_right.bind (run row26365Orientation.signs 7 0x90727042a165a274659374929642)) = box26365_14_gram20_run0 := by decide +kernel

private theorem box26365_14_gram20_run : box26365_14_gram16_right.bind (run row26365Orientation.signs 7 0x90727042a165a274659374929642) = box26365_14_gram20_run0 :=
  box26365_14_gram20_run0_eq

private def box26365_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram20_run0 0 0 2 4 (-114139855271246) false).map Grid.toRows)
private def box26365_14_gram20_left : Option (Grid 12) := box26365_14_gram20_leftRows.map Grid.ofRows
private theorem box26365_14_gram20_left_eq : splitChild? row26365Orientation.signs box26365_14_gram20_run0 0 0 2 4 (-114139855271246) false = box26365_14_gram20_left := by decide +kernel

private def box26365_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram20_run0 0 0 2 4 (-114139855271246) true).map Grid.toRows)
private def box26365_14_gram20_right : Option (Grid 12) := box26365_14_gram20_rightRows.map Grid.ofRows
private theorem box26365_14_gram20_right_eq : splitChild? row26365Orientation.signs box26365_14_gram20_run0 0 0 2 4 (-114139855271246) true = box26365_14_gram20_right := by decide +kernel

private def box26365_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram20_left.bind (run row26365Orientation.signs 32 0xa16565a1a16565a1a165a74265a1a261a186a16565a1a8218521a186a1656194a261a82165219140a186a1659165a27465935293749296429042a82132402140))).map Grid.toRows)
private def box26365_14_gram21_run0 : Option (Grid 12) := box26365_14_gram21_run0Rows.map Grid.ofRows
private theorem box26365_14_gram21_run0_eq : (box26365_14_gram20_left.bind (run row26365Orientation.signs 32 0xa16565a1a16565a1a165a74265a1a261a186a16565a1a8218521a186a1656194a261a82165219140a186a1659165a27465935293749296429042a82132402140)) = box26365_14_gram21_run0 := by decide +kernel

private theorem box26365_14_gram21_run : box26365_14_gram20_left.bind (run row26365Orientation.signs 32 0xa16565a1a16565a1a165a74265a1a261a186a16565a1a8218521a186a1656194a261a82165219140a186a1659165a27465935293749296429042a82132402140) = box26365_14_gram21_run0 :=
  box26365_14_gram21_run0_eq

private def box26365_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram21_run0 0 0 2 9 (-192402759915901) false).map Grid.toRows)
private def box26365_14_gram21_left : Option (Grid 12) := box26365_14_gram21_leftRows.map Grid.ofRows
private theorem box26365_14_gram21_left_eq : splitChild? row26365Orientation.signs box26365_14_gram21_run0 0 0 2 9 (-192402759915901) false = box26365_14_gram21_left := by decide +kernel

private def box26365_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram21_run0 0 0 2 9 (-192402759915901) true).map Grid.toRows)
private def box26365_14_gram21_right : Option (Grid 12) := box26365_14_gram21_rightRows.map Grid.ofRows
private theorem box26365_14_gram21_right_eq : splitChild? row26365Orientation.signs box26365_14_gram21_run0 0 0 2 9 (-192402759915901) true = box26365_14_gram21_right := by decide +kernel

private def box26365_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram21_left.bind (run row26365Orientation.signs 26 0x6581856185baa861b561b1a6b6a165a1b681b6a8b1a6a186b1a5a165b5a265a1a861a261a821a297b287a1866194529391629642))).map Grid.toRows)
private def box26365_14_gram22_run0 : Option (Grid 12) := box26365_14_gram22_run0Rows.map Grid.ofRows
private theorem box26365_14_gram22_run0_eq : (box26365_14_gram21_left.bind (run row26365Orientation.signs 26 0x6581856185baa861b561b1a6b6a165a1b681b6a8b1a6a186b1a5a165b5a265a1a861a261a821a297b287a1866194529391629642)) = box26365_14_gram22_run0 := by decide +kernel

private theorem box26365_14_gram22_run : box26365_14_gram21_left.bind (run row26365Orientation.signs 26 0x6581856185baa861b561b1a6b6a165a1b681b6a8b1a6a186b1a5a165b5a265a1a861a261a821a297b287a1866194529391629642) = box26365_14_gram22_run0 :=
  box26365_14_gram22_run0_eq

def box26365_14_gram22 : Tree 12 := .close 26 0x6581856185baa861b561b1a6b6a165a1b681b6a8b1a6a186b1a5a165b5a265a1a861a261a821a297b287a1866194529391629642
private theorem box26365_14_gram22_checked : box26365_14_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram22_run (by decide +kernel)

private def box26365_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram21_right.bind (run row26365Orientation.signs 32 0x658185bab586b6a165a1b681b561856185bab1a6b1a5b681a861b561b6a8b1a6a186b1a5a1656194b5a2916265a1a861a261b6a8b287a186a165619465a1a8618761a8219140a297a18671946194876476927492907291629642a821))).map Grid.toRows)
private def box26365_14_gram23_run0 : Option (Grid 12) := box26365_14_gram23_run0Rows.map Grid.ofRows
private theorem box26365_14_gram23_run0_eq : (box26365_14_gram21_right.bind (run row26365Orientation.signs 32 0x658185bab586b6a165a1b681b561856185bab1a6b1a5b681a861b561b6a8b1a6a186b1a5a1656194b5a2916265a1a861a261b6a8b287a186a165619465a1a8618761a8219140a297a18671946194876476927492907291629642a821)) = box26365_14_gram23_run0 := by decide +kernel

private def box26365_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram23_run0.bind (run row26365Orientation.signs 14 0x658185bab586b6a165a1b681b561856185bab1a6b1a5b681a861b561))).map Grid.toRows)
private def box26365_14_gram23_run32 : Option (Grid 12) := box26365_14_gram23_run32Rows.map Grid.ofRows
private theorem box26365_14_gram23_run32_eq : (box26365_14_gram23_run0.bind (run row26365Orientation.signs 14 0x658185bab586b6a165a1b681b561856185bab1a6b1a5b681a861b561)) = box26365_14_gram23_run32 := by decide +kernel

private theorem box26365_14_gram23_run : box26365_14_gram21_right.bind (run row26365Orientation.signs 46 0x658185bab586b6a165a1b681b561856185bab1a6b1a5b681a861b561b6a8b1a6a186b1a5a1656194b5a2916265a1a861a261b6a8b287a186a165619465a1a8618761a8219140a297a18671946194876476927492907291629642a821) = box26365_14_gram23_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x658185bab586b6a165a1b681b561856185bab1a6b1a5b681a861b561b6a8b1a6a186b1a5a1656194b5a2916265a1a861a261b6a8b287a186a165619465a1a8618761a8219140a297a18671946194876476927492907291629642a821 box26365_14_gram23_run0_eq (box26365_14_gram23_run32_eq)

def box26365_14_gram23 : Tree 12 := .close 46 0x658185bab586b6a165a1b681b561856185bab1a6b1a5b681a861b561b6a8b1a6a186b1a5a1656194b5a2916265a1a861a261b6a8b287a186a165619465a1a8618761a8219140a297a18671946194876476927492907291629642a821
private theorem box26365_14_gram23_checked : box26365_14_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram23_run (by decide +kernel)

def box26365_14_gram21 : Tree 12 := .split 32 0xa16565a1a16565a1a165a74265a1a261a186a16565a1a8218521a186a1656194a261a82165219140a186a1659165a27465935293749296429042a82132402140 2 9 (-192402759915901) box26365_14_gram22 box26365_14_gram23
private theorem box26365_14_gram21_checked : box26365_14_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram21_run box26365_14_gram21_left_eq box26365_14_gram21_right_eq box26365_14_gram22_checked box26365_14_gram23_checked

private def box26365_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram20_right.bind (run row26365Orientation.signs 32 0xb182b172b2818261b287b1a6b1a5a1657142b532813265a152a18761a2618261526132418721532171402140b287a186a165719461942194876465935293a82184606340914091306094a274a264749270929642764271429042))).map Grid.toRows)
private def box26365_14_gram24_run0 : Option (Grid 12) := box26365_14_gram24_run0Rows.map Grid.ofRows
private theorem box26365_14_gram24_run0_eq : (box26365_14_gram20_right.bind (run row26365Orientation.signs 32 0xb182b172b2818261b287b1a6b1a5a1657142b532813265a152a18761a2618261526132418721532171402140b287a186a165719461942194876465935293a82184606340914091306094a274a264749270929642764271429042)) = box26365_14_gram24_run0 := by decide +kernel

private def box26365_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram24_run0.bind (run row26365Orientation.signs 13 0xb182b172b2818261b287b1a6b1a5a1657142b532813265a152a1))).map Grid.toRows)
private def box26365_14_gram24_run32 : Option (Grid 12) := box26365_14_gram24_run32Rows.map Grid.ofRows
private theorem box26365_14_gram24_run32_eq : (box26365_14_gram24_run0.bind (run row26365Orientation.signs 13 0xb182b172b2818261b287b1a6b1a5a1657142b532813265a152a1)) = box26365_14_gram24_run32 := by decide +kernel

private theorem box26365_14_gram24_run : box26365_14_gram20_right.bind (run row26365Orientation.signs 45 0xb182b172b2818261b287b1a6b1a5a1657142b532813265a152a18761a2618261526132418721532171402140b287a186a165719461942194876465935293a82184606340914091306094a274a264749270929642764271429042) = box26365_14_gram24_run32 :=
  run_from_eq row26365Orientation.signs 32 13 0xb182b172b2818261b287b1a6b1a5a1657142b532813265a152a18761a2618261526132418721532171402140b287a186a165719461942194876465935293a82184606340914091306094a274a264749270929642764271429042 box26365_14_gram24_run0_eq (box26365_14_gram24_run32_eq)

def box26365_14_gram24 : Tree 12 := .close 45 0xb182b172b2818261b287b1a6b1a5a1657142b532813265a152a18761a2618261526132418721532171402140b287a186a165719461942194876465935293a82184606340914091306094a274a264749270929642764271429042
private theorem box26365_14_gram24_checked : box26365_14_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram24_run (by decide +kernel)

def box26365_14_gram20 : Tree 12 := .split 7 0x90727042a165a274659374929642 2 4 (-114139855271246) box26365_14_gram21 box26365_14_gram24
private theorem box26365_14_gram20_checked : box26365_14_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram20_run box26365_14_gram20_left_eq box26365_14_gram20_right_eq box26365_14_gram21_checked box26365_14_gram24_checked

def box26365_14_gram16 : Tree 12 := .split 0 0x0 2 9 (-198044980524769) box26365_14_gram17 box26365_14_gram20
private theorem box26365_14_gram16_checked : box26365_14_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram16_run box26365_14_gram16_left_eq box26365_14_gram16_right_eq box26365_14_gram17_checked box26365_14_gram20_checked

def box26365_14_gram6 : Tree 12 := .split 0 0x0 2 4 (-121637103537784) box26365_14_gram7 box26365_14_gram16
theorem box26365_14_gram6_checked : box26365_14_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram6_run box26365_14_gram6_left_eq box26365_14_gram6_right_eq box26365_14_gram7_checked box26365_14_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
