module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram5_left.bind (run row26365Orientation.signs 1 0x5293))).map Grid.toRows)
private def box26365_15_gram6_run0 : Option (Grid 12) := box26365_15_gram6_run0Rows.map Grid.ofRows
private theorem box26365_15_gram6_run0_eq : (box26365_15_gram5_left.bind (run row26365Orientation.signs 1 0x5293)) = box26365_15_gram6_run0 := by decide +kernel

private theorem box26365_15_gram6_run : box26365_15_gram5_left.bind (run row26365Orientation.signs 1 0x5293) = box26365_15_gram6_run0 :=
  box26365_15_gram6_run0_eq

private def box26365_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram6_run0 0 0 2 4 (-120865473948360) false).map Grid.toRows)
private def box26365_15_gram6_left : Option (Grid 12) := box26365_15_gram6_leftRows.map Grid.ofRows
private theorem box26365_15_gram6_left_eq : splitChild? row26365Orientation.signs box26365_15_gram6_run0 0 0 2 4 (-120865473948360) false = box26365_15_gram6_left := by decide +kernel

private def box26365_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram6_run0 0 0 2 4 (-120865473948360) true).map Grid.toRows)
private def box26365_15_gram6_right : Option (Grid 12) := box26365_15_gram6_rightRows.map Grid.ofRows
private theorem box26365_15_gram6_right_eq : splitChild? row26365Orientation.signs box26365_15_gram6_run0 0 0 2 4 (-120865473948360) true = box26365_15_gram6_right := by decide +kernel

private def box26365_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram6_left.bind (run row26365Orientation.signs 3 0x652132402140))).map Grid.toRows)
private def box26365_15_gram7_run0 : Option (Grid 12) := box26365_15_gram7_run0Rows.map Grid.ofRows
private theorem box26365_15_gram7_run0_eq : (box26365_15_gram6_left.bind (run row26365Orientation.signs 3 0x652132402140)) = box26365_15_gram7_run0 := by decide +kernel

private theorem box26365_15_gram7_run : box26365_15_gram6_left.bind (run row26365Orientation.signs 3 0x652132402140) = box26365_15_gram7_run0 :=
  box26365_15_gram7_run0_eq

private def box26365_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram7_run0 0 0 2 9 (-198459952293450) false).map Grid.toRows)
private def box26365_15_gram7_left : Option (Grid 12) := box26365_15_gram7_leftRows.map Grid.ofRows
private theorem box26365_15_gram7_left_eq : splitChild? row26365Orientation.signs box26365_15_gram7_run0 0 0 2 9 (-198459952293450) false = box26365_15_gram7_left := by decide +kernel

private def box26365_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram7_run0 0 0 2 9 (-198459952293450) true).map Grid.toRows)
private def box26365_15_gram7_right : Option (Grid 12) := box26365_15_gram7_rightRows.map Grid.ofRows
private theorem box26365_15_gram7_right_eq : splitChild? row26365Orientation.signs box26365_15_gram7_run0 0 0 2 9 (-198459952293450) true = box26365_15_gram7_right := by decide +kernel

private def box26365_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram7_left.bind (run row26365Orientation.signs 12 0xa16552935261532161949140907270429165a29474929642))).map Grid.toRows)
private def box26365_15_gram8_run0 : Option (Grid 12) := box26365_15_gram8_run0Rows.map Grid.ofRows
private theorem box26365_15_gram8_run0_eq : (box26365_15_gram7_left.bind (run row26365Orientation.signs 12 0xa16552935261532161949140907270429165a29474929642)) = box26365_15_gram8_run0 := by decide +kernel

private theorem box26365_15_gram8_run : box26365_15_gram7_left.bind (run row26365Orientation.signs 12 0xa16552935261532161949140907270429165a29474929642) = box26365_15_gram8_run0 :=
  box26365_15_gram8_run0_eq

private def box26365_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram8_run0 0 0 2 4 (-128178432041289) false).map Grid.toRows)
private def box26365_15_gram8_left : Option (Grid 12) := box26365_15_gram8_leftRows.map Grid.ofRows
private theorem box26365_15_gram8_left_eq : splitChild? row26365Orientation.signs box26365_15_gram8_run0 0 0 2 4 (-128178432041289) false = box26365_15_gram8_left := by decide +kernel

private def box26365_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram8_run0 0 0 2 4 (-128178432041289) true).map Grid.toRows)
private def box26365_15_gram8_right : Option (Grid 12) := box26365_15_gram8_rightRows.map Grid.ofRows
private theorem box26365_15_gram8_right_eq : splitChild? row26365Orientation.signs box26365_15_gram8_run0 0 0 2 4 (-128178432041289) true = box26365_15_gram8_right := by decide +kernel

private def box26365_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram8_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_15_gram9_run0 : Option (Grid 12) := box26365_15_gram9_run0Rows.map Grid.ofRows
private theorem box26365_15_gram9_run0_eq : (box26365_15_gram8_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_15_gram9_run0 := by decide +kernel

private theorem box26365_15_gram9_run : box26365_15_gram8_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_15_gram9_run0 :=
  box26365_15_gram9_run0_eq

def box26365_15_gram9 : Tree 12 := .close 1 0x4120
private theorem box26365_15_gram9_checked : box26365_15_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram9_run (by decide +kernel)

private def box26365_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram8_right.bind (run row26365Orientation.signs 32 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b28771b6b4a6b1a6a186b1a56194529387b2b5a2b681b2818761a26182617160b6a8b287b1a6a186b1a5a265a165916561949364529387b2b5a2764271427042a8618761a26182615261a821652153217160934063407120b287a186a265a16591656194876452937492964276427142904260425261a82165216321532132402140))).map Grid.toRows)
private def box26365_15_gram10_run0 : Option (Grid 12) := box26365_15_gram10_run0Rows.map Grid.ofRows
private theorem box26365_15_gram10_run0_eq : (box26365_15_gram8_right.bind (run row26365Orientation.signs 32 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b28771b6b4a6b1a6a186b1a56194529387b2b5a2b681b2818761a26182617160b6a8b287b1a6a186b1a5a265a165916561949364529387b2b5a2764271427042a8618761a26182615261a821652153217160934063407120b287a186a265a16591656194876452937492964276427142904260425261a82165216321532132402140)) = box26365_15_gram10_run0 := by decide +kernel

private def box26365_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram10_run0.bind (run row26365Orientation.signs 32 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b28771b6b4a6b1a6a186b1a56194529387b2b5a2b681b2818761a26182617160b6a8b287b1a6a186b1a5a265a165916561949364529387b2b5a2764271427042a861))).map Grid.toRows)
private def box26365_15_gram10_run32 : Option (Grid 12) := box26365_15_gram10_run32Rows.map Grid.ofRows
private theorem box26365_15_gram10_run32_eq : (box26365_15_gram10_run0.bind (run row26365Orientation.signs 32 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b28771b6b4a6b1a6a186b1a56194529387b2b5a2b681b2818761a26182617160b6a8b287b1a6a186b1a5a265a165916561949364529387b2b5a2764271427042a861)) = box26365_15_gram10_run32 := by decide +kernel

private def box26365_15_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram10_run32.bind (run row26365Orientation.signs 22 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b287))).map Grid.toRows)
private def box26365_15_gram10_run64 : Option (Grid 12) := box26365_15_gram10_run64Rows.map Grid.ofRows
private theorem box26365_15_gram10_run64_eq : (box26365_15_gram10_run32.bind (run row26365Orientation.signs 22 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b287)) = box26365_15_gram10_run64 := by decide +kernel

private theorem box26365_15_gram10_run : box26365_15_gram8_right.bind (run row26365Orientation.signs 86 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b28771b6b4a6b1a6a186b1a56194529387b2b5a2b681b2818761a26182617160b6a8b287b1a6a186b1a5a265a165916561949364529387b2b5a2764271427042a8618761a26182615261a821652153217160934063407120b287a186a265a16591656194876452937492964276427142904260425261a82165216321532132402140) = box26365_15_gram10_run64 :=
  run_from_eq row26365Orientation.signs 32 54 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b28771b6b4a6b1a6a186b1a56194529387b2b5a2b681b2818761a26182617160b6a8b287b1a6a186b1a5a265a165916561949364529387b2b5a2764271427042a8618761a26182615261a821652153217160934063407120b287a186a265a16591656194876452937492964276427142904260425261a82165216321532132402140 box26365_15_gram10_run0_eq (run_from_eq row26365Orientation.signs 32 22 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b28771b6b4a6b1a6a186b1a56194529387b2b5a2b681b2818761a26182617160b6a8b287b1a6a186b1a5a265a165916561949364529387b2b5a2764271427042a861 box26365_15_gram10_run32_eq (box26365_15_gram10_run64_eq))

def box26365_15_gram10 : Tree 12 := .close 86 0x746276b1b6817140712021b882b7b297b176b1a5a165b964b972b472b6a1b681b28187618261b5216521b28771b6b4a6b1a6a186b1a56194529387b2b5a2b681b2818761a26182617160b6a8b287b1a6a186b1a5a265a165916561949364529387b2b5a2764271427042a8618761a26182615261a821652153217160934063407120b287a186a265a16591656194876452937492964276427142904260425261a82165216321532132402140
private theorem box26365_15_gram10_checked : box26365_15_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram10_run (by decide +kernel)

def box26365_15_gram8 : Tree 12 := .split 12 0xa16552935261532161949140907270429165a29474929642 2 4 (-128178432041289) box26365_15_gram9 box26365_15_gram10
private theorem box26365_15_gram8_checked : box26365_15_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram8_run box26365_15_gram8_left_eq box26365_15_gram8_right_eq box26365_15_gram9_checked box26365_15_gram10_checked

private def box26365_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram7_right.bind (run row26365Orientation.signs 7 0x6194914090727042916574929642))).map Grid.toRows)
private def box26365_15_gram11_run0 : Option (Grid 12) := box26365_15_gram11_run0Rows.map Grid.ofRows
private theorem box26365_15_gram11_run0_eq : (box26365_15_gram7_right.bind (run row26365Orientation.signs 7 0x6194914090727042916574929642)) = box26365_15_gram11_run0 := by decide +kernel

private theorem box26365_15_gram11_run : box26365_15_gram7_right.bind (run row26365Orientation.signs 7 0x6194914090727042916574929642) = box26365_15_gram11_run0 :=
  box26365_15_gram11_run0_eq

private def box26365_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram11_run0 0 0 2 4 (-128178432041289) false).map Grid.toRows)
private def box26365_15_gram11_left : Option (Grid 12) := box26365_15_gram11_leftRows.map Grid.ofRows
private theorem box26365_15_gram11_left_eq : splitChild? row26365Orientation.signs box26365_15_gram11_run0 0 0 2 4 (-128178432041289) false = box26365_15_gram11_left := by decide +kernel

private def box26365_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram11_run0 0 0 2 4 (-128178432041289) true).map Grid.toRows)
private def box26365_15_gram11_right : Option (Grid 12) := box26365_15_gram11_rightRows.map Grid.ofRows
private theorem box26365_15_gram11_right_eq : splitChild? row26365Orientation.signs box26365_15_gram11_run0 0 0 2 4 (-128178432041289) true = box26365_15_gram11_right := by decide +kernel

private def box26365_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram11_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_15_gram12_run0 : Option (Grid 12) := box26365_15_gram12_run0Rows.map Grid.ofRows
private theorem box26365_15_gram12_run0_eq : (box26365_15_gram11_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_15_gram12_run0 := by decide +kernel

private theorem box26365_15_gram12_run : box26365_15_gram11_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_15_gram12_run0 :=
  box26365_15_gram12_run0_eq

def box26365_15_gram12 : Tree 12 := .close 1 0x4120
private theorem box26365_15_gram12_checked : box26365_15_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram12_run (by decide +kernel)

private def box26365_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram11_right.bind (run row26365Orientation.signs 32 0xa821b287a16587b265a15321b287a16587b2a74265a18761a261b287a186a16561949364764271427042876182615261a82165217160634091407120a297a1656194876452937492a742964276427142904260428432a2616321532132402140))).map Grid.toRows)
private def box26365_15_gram13_run0 : Option (Grid 12) := box26365_15_gram13_run0Rows.map Grid.ofRows
private theorem box26365_15_gram13_run0_eq : (box26365_15_gram11_right.bind (run row26365Orientation.signs 32 0xa821b287a16587b265a15321b287a16587b2a74265a18761a261b287a186a16561949364764271427042876182615261a82165217160634091407120a297a1656194876452937492a742964276427142904260428432a2616321532132402140)) = box26365_15_gram13_run0 := by decide +kernel

private def box26365_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram13_run0.bind (run row26365Orientation.signs 16 0xa821b287a16587b265a15321b287a16587b2a74265a18761a261b287a186a165))).map Grid.toRows)
private def box26365_15_gram13_run32 : Option (Grid 12) := box26365_15_gram13_run32Rows.map Grid.ofRows
private theorem box26365_15_gram13_run32_eq : (box26365_15_gram13_run0.bind (run row26365Orientation.signs 16 0xa821b287a16587b265a15321b287a16587b2a74265a18761a261b287a186a165)) = box26365_15_gram13_run32 := by decide +kernel

private theorem box26365_15_gram13_run : box26365_15_gram11_right.bind (run row26365Orientation.signs 48 0xa821b287a16587b265a15321b287a16587b2a74265a18761a261b287a186a16561949364764271427042876182615261a82165217160634091407120a297a1656194876452937492a742964276427142904260428432a2616321532132402140) = box26365_15_gram13_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xa821b287a16587b265a15321b287a16587b2a74265a18761a261b287a186a16561949364764271427042876182615261a82165217160634091407120a297a1656194876452937492a742964276427142904260428432a2616321532132402140 box26365_15_gram13_run0_eq (box26365_15_gram13_run32_eq)

private def box26365_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram13_run32 0 0 2 9 (-192840499615455) false).map Grid.toRows)
private def box26365_15_gram13_left : Option (Grid 12) := box26365_15_gram13_leftRows.map Grid.ofRows
private theorem box26365_15_gram13_left_eq : splitChild? row26365Orientation.signs box26365_15_gram13_run32 0 0 2 9 (-192840499615455) false = box26365_15_gram13_left := by decide +kernel

private def box26365_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram13_run32 0 0 2 9 (-192840499615455) true).map Grid.toRows)
private def box26365_15_gram13_right : Option (Grid 12) := box26365_15_gram13_rightRows.map Grid.ofRows
private theorem box26365_15_gram13_right_eq : splitChild? row26365Orientation.signs box26365_15_gram13_run32 0 0 2 9 (-192840499615455) true = box26365_15_gram13_right := by decide +kernel

private def box26365_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram13_left.bind (run row26365Orientation.signs 32 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6a186b1a5a165619487b2b5a2b692b97265a1a8618761a2618261a82191407140a297b287a186619487647364529387b276927492907296429042))).map Grid.toRows)
private def box26365_15_gram14_run0 : Option (Grid 12) := box26365_15_gram14_run0Rows.map Grid.ofRows
private theorem box26365_15_gram14_run0_eq : (box26365_15_gram13_left.bind (run row26365Orientation.signs 32 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6a186b1a5a165619487b2b5a2b692b97265a1a8618761a2618261a82191407140a297b287a186619487647364529387b276927492907296429042)) = box26365_15_gram14_run0 := by decide +kernel

private def box26365_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram14_run0.bind (run row26365Orientation.signs 9 0xb476b674b483b382b472b372b681b281b6a8))).map Grid.toRows)
private def box26365_15_gram14_run32 : Option (Grid 12) := box26365_15_gram14_run32Rows.map Grid.ofRows
private theorem box26365_15_gram14_run32_eq : (box26365_15_gram14_run0.bind (run row26365Orientation.signs 9 0xb476b674b483b382b472b372b681b281b6a8)) = box26365_15_gram14_run32 := by decide +kernel

private theorem box26365_15_gram14_run : box26365_15_gram13_left.bind (run row26365Orientation.signs 41 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6a186b1a5a165619487b2b5a2b692b97265a1a8618761a2618261a82191407140a297b287a186619487647364529387b276927492907296429042) = box26365_15_gram14_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6a186b1a5a165619487b2b5a2b692b97265a1a8618761a2618261a82191407140a297b287a186619487647364529387b276927492907296429042 box26365_15_gram14_run0_eq (box26365_15_gram14_run32_eq)

def box26365_15_gram14 : Tree 12 := .close 41 0xb476b674b483b382b472b372b681b281b6a882b7b287b1a6a186b1a5a165619487b2b5a2b692b97265a1a8618761a2618261a82191407140a297b287a186619487647364529387b276927492907296429042
private theorem box26365_15_gram14_checked : box26365_15_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram14_run (by decide +kernel)

private def box26365_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram13_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b27171b882b7b4a6b1a6a186b1a5b5328132b68187615261b3217140b6a882b7b287b1a6a186b1a5a1656194529371427042b53265a1a8618761a82191407140a297b287a1866194876487b2b6927692749290729642))).map Grid.toRows)
private def box26365_15_gram15_run0 : Option (Grid 12) := box26365_15_gram15_run0Rows.map Grid.ofRows
private theorem box26365_15_gram15_run0_eq : (box26365_15_gram13_right.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b281b27171b882b7b4a6b1a6a186b1a5b5328132b68187615261b3217140b6a882b7b287b1a6a186b1a5a1656194529371427042b53265a1a8618761a82191407140a297b287a1866194876487b2b6927692749290729642)) = box26365_15_gram15_run0 := by decide +kernel

private def box26365_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram15_run0.bind (run row26365Orientation.signs 19 0xb043b392b382b082b972b472b072b281b27171b882b7b4a6b1a6a186b1a5b5328132b6818761))).map Grid.toRows)
private def box26365_15_gram15_run32 : Option (Grid 12) := box26365_15_gram15_run32Rows.map Grid.ofRows
private theorem box26365_15_gram15_run32_eq : (box26365_15_gram15_run0.bind (run row26365Orientation.signs 19 0xb043b392b382b082b972b472b072b281b27171b882b7b4a6b1a6a186b1a5b5328132b6818761)) = box26365_15_gram15_run32 := by decide +kernel

private theorem box26365_15_gram15_run : box26365_15_gram13_right.bind (run row26365Orientation.signs 51 0xb043b392b382b082b972b472b072b281b27171b882b7b4a6b1a6a186b1a5b5328132b68187615261b3217140b6a882b7b287b1a6a186b1a5a1656194529371427042b53265a1a8618761a82191407140a297b287a1866194876487b2b6927692749290729642) = box26365_15_gram15_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xb043b392b382b082b972b472b072b281b27171b882b7b4a6b1a6a186b1a5b5328132b68187615261b3217140b6a882b7b287b1a6a186b1a5a1656194529371427042b53265a1a8618761a82191407140a297b287a1866194876487b2b6927692749290729642 box26365_15_gram15_run0_eq (box26365_15_gram15_run32_eq)

def box26365_15_gram15 : Tree 12 := .close 51 0xb043b392b382b082b972b472b072b281b27171b882b7b4a6b1a6a186b1a5b5328132b68187615261b3217140b6a882b7b287b1a6a186b1a5a1656194529371427042b53265a1a8618761a82191407140a297b287a1866194876487b2b6927692749290729642
private theorem box26365_15_gram15_checked : box26365_15_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram15_run (by decide +kernel)

def box26365_15_gram13 : Tree 12 := .split 48 0xa821b287a16587b265a15321b287a16587b2a74265a18761a261b287a186a16561949364764271427042876182615261a82165217160634091407120a297a1656194876452937492a742964276427142904260428432a2616321532132402140 2 9 (-192840499615455) box26365_15_gram14 box26365_15_gram15
private theorem box26365_15_gram13_checked : box26365_15_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram13_run box26365_15_gram13_left_eq box26365_15_gram13_right_eq box26365_15_gram14_checked box26365_15_gram15_checked

def box26365_15_gram11 : Tree 12 := .split 7 0x6194914090727042916574929642 2 4 (-128178432041289) box26365_15_gram12 box26365_15_gram13
private theorem box26365_15_gram11_checked : box26365_15_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram11_run box26365_15_gram11_left_eq box26365_15_gram11_right_eq box26365_15_gram12_checked box26365_15_gram13_checked

def box26365_15_gram7 : Tree 12 := .split 3 0x652132402140 2 9 (-198459952293450) box26365_15_gram8 box26365_15_gram11
private theorem box26365_15_gram7_checked : box26365_15_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram7_run box26365_15_gram7_left_eq box26365_15_gram7_right_eq box26365_15_gram8_checked box26365_15_gram11_checked

private def box26365_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram6_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_15_gram16_run0 : Option (Grid 12) := box26365_15_gram16_run0Rows.map Grid.ofRows
private theorem box26365_15_gram16_run0_eq : (box26365_15_gram6_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_15_gram16_run0 := by decide +kernel

private theorem box26365_15_gram16_run : box26365_15_gram6_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_15_gram16_run0 :=
  box26365_15_gram16_run0_eq

private def box26365_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram16_run0 0 0 2 9 (-198459952293450) false).map Grid.toRows)
private def box26365_15_gram16_left : Option (Grid 12) := box26365_15_gram16_leftRows.map Grid.ofRows
private theorem box26365_15_gram16_left_eq : splitChild? row26365Orientation.signs box26365_15_gram16_run0 0 0 2 9 (-198459952293450) false = box26365_15_gram16_left := by decide +kernel

private def box26365_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram16_run0 0 0 2 9 (-198459952293450) true).map Grid.toRows)
private def box26365_15_gram16_right : Option (Grid 12) := box26365_15_gram16_rightRows.map Grid.ofRows
private theorem box26365_15_gram16_right_eq : splitChild? row26365Orientation.signs box26365_15_gram16_run0 0 0 2 9 (-198459952293450) true = box26365_15_gram16_right := by decide +kernel

private def box26365_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram16_left.bind (run row26365Orientation.signs 32 0x51baa1b8b1a6a186b1a56185a1658165b6816581b561856185bab1a6b1a5b681a861b561b1a6b681b6a8b1a5a165b5a2b6a165a1a861a821b287b1a5a165b5a265a1a261b1a6a186a165619465a18761a186a165916571a4619465a185219140b287a18691656194907271427042a82165219140a1659165a29487646593529376927492907296429042))).map Grid.toRows)
private def box26365_15_gram17_run0 : Option (Grid 12) := box26365_15_gram17_run0Rows.map Grid.ofRows
private theorem box26365_15_gram17_run0_eq : (box26365_15_gram16_left.bind (run row26365Orientation.signs 32 0x51baa1b8b1a6a186b1a56185a1658165b6816581b561856185bab1a6b1a5b681a861b561b1a6b681b6a8b1a5a165b5a2b6a165a1a861a821b287b1a5a165b5a265a1a261b1a6a186a165619465a18761a186a165916571a4619465a185219140b287a18691656194907271427042a82165219140a1659165a29487646593529376927492907296429042)) = box26365_15_gram17_run0 := by decide +kernel

private def box26365_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram17_run0.bind (run row26365Orientation.signs 32 0x51baa1b8b1a6a186b1a56185a1658165b6816581b561856185bab1a6b1a5b681a861b561b1a6b681b6a8b1a5a165b5a2b6a165a1a861a821b287b1a5a165b5a265a1a261b1a6a186a165))).map Grid.toRows)
private def box26365_15_gram17_run32 : Option (Grid 12) := box26365_15_gram17_run32Rows.map Grid.ofRows
private theorem box26365_15_gram17_run32_eq : (box26365_15_gram17_run0.bind (run row26365Orientation.signs 32 0x51baa1b8b1a6a186b1a56185a1658165b6816581b561856185bab1a6b1a5b681a861b561b1a6b681b6a8b1a5a165b5a2b6a165a1a861a821b287b1a5a165b5a265a1a261b1a6a186a165)) = box26365_15_gram17_run32 := by decide +kernel

private def box26365_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram17_run32.bind (run row26365Orientation.signs 5 0x51baa1b8b1a6a186b1a5))).map Grid.toRows)
private def box26365_15_gram17_run64 : Option (Grid 12) := box26365_15_gram17_run64Rows.map Grid.ofRows
private theorem box26365_15_gram17_run64_eq : (box26365_15_gram17_run32.bind (run row26365Orientation.signs 5 0x51baa1b8b1a6a186b1a5)) = box26365_15_gram17_run64 := by decide +kernel

private theorem box26365_15_gram17_run : box26365_15_gram16_left.bind (run row26365Orientation.signs 69 0x51baa1b8b1a6a186b1a56185a1658165b6816581b561856185bab1a6b1a5b681a861b561b1a6b681b6a8b1a5a165b5a2b6a165a1a861a821b287b1a5a165b5a265a1a261b1a6a186a165619465a18761a186a165916571a4619465a185219140b287a18691656194907271427042a82165219140a1659165a29487646593529376927492907296429042) = box26365_15_gram17_run64 :=
  run_from_eq row26365Orientation.signs 32 37 0x51baa1b8b1a6a186b1a56185a1658165b6816581b561856185bab1a6b1a5b681a861b561b1a6b681b6a8b1a5a165b5a2b6a165a1a861a821b287b1a5a165b5a265a1a261b1a6a186a165619465a18761a186a165916571a4619465a185219140b287a18691656194907271427042a82165219140a1659165a29487646593529376927492907296429042 box26365_15_gram17_run0_eq (run_from_eq row26365Orientation.signs 32 5 0x51baa1b8b1a6a186b1a56185a1658165b6816581b561856185bab1a6b1a5b681a861b561b1a6b681b6a8b1a5a165b5a2b6a165a1a861a821b287b1a5a165b5a265a1a261b1a6a186a165 box26365_15_gram17_run32_eq (box26365_15_gram17_run64_eq))

def box26365_15_gram17 : Tree 12 := .close 69 0x51baa1b8b1a6a186b1a56185a1658165b6816581b561856185bab1a6b1a5b681a861b561b1a6b681b6a8b1a5a165b5a2b6a165a1a861a821b287b1a5a165b5a265a1a261b1a6a186a165619465a18761a186a165916571a4619465a185219140b287a18691656194907271427042a82165219140a1659165a29487646593529376927492907296429042
private theorem box26365_15_gram17_checked : box26365_15_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram17_run (by decide +kernel)

private def box26365_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram16_right.bind (run row26365Orientation.signs 17 0x9140a1869165619465939072635270426381a821a297a165916565937492a7429642))).map Grid.toRows)
private def box26365_15_gram18_run0 : Option (Grid 12) := box26365_15_gram18_run0Rows.map Grid.ofRows
private theorem box26365_15_gram18_run0_eq : (box26365_15_gram16_right.bind (run row26365Orientation.signs 17 0x9140a1869165619465939072635270426381a821a297a165916565937492a7429642)) = box26365_15_gram18_run0 := by decide +kernel

private theorem box26365_15_gram18_run : box26365_15_gram16_right.bind (run row26365Orientation.signs 17 0x9140a1869165619465939072635270426381a821a297a165916565937492a7429642) = box26365_15_gram18_run0 :=
  box26365_15_gram18_run0_eq

private def box26365_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram18_run0 0 0 2 4 (-113552515855432) false).map Grid.toRows)
private def box26365_15_gram18_left : Option (Grid 12) := box26365_15_gram18_leftRows.map Grid.ofRows
private theorem box26365_15_gram18_left_eq : splitChild? row26365Orientation.signs box26365_15_gram18_run0 0 0 2 4 (-113552515855432) false = box26365_15_gram18_left := by decide +kernel

private def box26365_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram18_run0 0 0 2 4 (-113552515855432) true).map Grid.toRows)
private def box26365_15_gram18_right : Option (Grid 12) := box26365_15_gram18_rightRows.map Grid.ofRows
private theorem box26365_15_gram18_right_eq : splitChild? row26365Orientation.signs box26365_15_gram18_run0 0 0 2 4 (-113552515855432) true = box26365_15_gram18_right := by decide +kernel

private def box26365_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram18_left.bind (run row26365Orientation.signs 27 0xa16565a1a165a74265a1a261a186a165619465a1a8219140a297a186a1656194529374929162a74296429042a261a821852132402140))).map Grid.toRows)
private def box26365_15_gram19_run0 : Option (Grid 12) := box26365_15_gram19_run0Rows.map Grid.ofRows
private theorem box26365_15_gram19_run0_eq : (box26365_15_gram18_left.bind (run row26365Orientation.signs 27 0xa16565a1a165a74265a1a261a186a165619465a1a8219140a297a186a1656194529374929162a74296429042a261a821852132402140)) = box26365_15_gram19_run0 := by decide +kernel

private theorem box26365_15_gram19_run : box26365_15_gram18_left.bind (run row26365Orientation.signs 27 0xa16565a1a165a74265a1a261a186a165619465a1a8219140a297a186a1656194529374929162a74296429042a261a821852132402140) = box26365_15_gram19_run0 :=
  box26365_15_gram19_run0_eq

private def box26365_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram19_run0 0 0 2 9 (-192840499615455) false).map Grid.toRows)
private def box26365_15_gram19_left : Option (Grid 12) := box26365_15_gram19_leftRows.map Grid.ofRows
private theorem box26365_15_gram19_left_eq : splitChild? row26365Orientation.signs box26365_15_gram19_run0 0 0 2 9 (-192840499615455) false = box26365_15_gram19_left := by decide +kernel

private def box26365_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram19_run0 0 0 2 9 (-192840499615455) true).map Grid.toRows)
private def box26365_15_gram19_right : Option (Grid 12) := box26365_15_gram19_rightRows.map Grid.ofRows
private theorem box26365_15_gram19_right_eq : splitChild? row26365Orientation.signs box26365_15_gram19_run0 0 0 2 9 (-192840499615455) true = box26365_15_gram19_right := by decide +kernel

private def box26365_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram19_left.bind (run row26365Orientation.signs 27 0x6581856185bab561b1a6b6a165a1b681b6a8b1a5a165b5a265a1a861a261a821a297b287b1a6a186619487645293b692769291629642))).map Grid.toRows)
private def box26365_15_gram20_run0 : Option (Grid 12) := box26365_15_gram20_run0Rows.map Grid.ofRows
private theorem box26365_15_gram20_run0_eq : (box26365_15_gram19_left.bind (run row26365Orientation.signs 27 0x6581856185bab561b1a6b6a165a1b681b6a8b1a5a165b5a265a1a861a261a821a297b287b1a6a186619487645293b692769291629642)) = box26365_15_gram20_run0 := by decide +kernel

private theorem box26365_15_gram20_run : box26365_15_gram19_left.bind (run row26365Orientation.signs 27 0x6581856185bab561b1a6b6a165a1b681b6a8b1a5a165b5a265a1a861a261a821a297b287b1a6a186619487645293b692769291629642) = box26365_15_gram20_run0 :=
  box26365_15_gram20_run0_eq

def box26365_15_gram20 : Tree 12 := .close 27 0x6581856185bab561b1a6b6a165a1b681b6a8b1a5a165b5a265a1a861a261a821a297b287b1a6a186619487645293b692769291629642
private theorem box26365_15_gram20_checked : box26365_15_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram20_run (by decide +kernel)

private def box26365_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram19_right.bind (run row26365Orientation.signs 32 0x658185bab586b6a165a1b681b561856185bab1a6b1a5a165b681b561b1a665a1b681b6a8b1a6a186b1a5a1656194b5a265a1a861a261a8219140a297b287a18661948764b69276927492907291629642))).map Grid.toRows)
private def box26365_15_gram21_run0 : Option (Grid 12) := box26365_15_gram21_run0Rows.map Grid.ofRows
private theorem box26365_15_gram21_run0_eq : (box26365_15_gram19_right.bind (run row26365Orientation.signs 32 0x658185bab586b6a165a1b681b561856185bab1a6b1a5a165b681b561b1a665a1b681b6a8b1a6a186b1a5a1656194b5a265a1a861a261a8219140a297b287a18661948764b69276927492907291629642)) = box26365_15_gram21_run0 := by decide +kernel

private def box26365_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram21_run0.bind (run row26365Orientation.signs 8 0x658185bab586b6a165a1b681b5618561))).map Grid.toRows)
private def box26365_15_gram21_run32 : Option (Grid 12) := box26365_15_gram21_run32Rows.map Grid.ofRows
private theorem box26365_15_gram21_run32_eq : (box26365_15_gram21_run0.bind (run row26365Orientation.signs 8 0x658185bab586b6a165a1b681b5618561)) = box26365_15_gram21_run32 := by decide +kernel

private theorem box26365_15_gram21_run : box26365_15_gram19_right.bind (run row26365Orientation.signs 40 0x658185bab586b6a165a1b681b561856185bab1a6b1a5a165b681b561b1a665a1b681b6a8b1a6a186b1a5a1656194b5a265a1a861a261a8219140a297b287a18661948764b69276927492907291629642) = box26365_15_gram21_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0x658185bab586b6a165a1b681b561856185bab1a6b1a5a165b681b561b1a665a1b681b6a8b1a6a186b1a5a1656194b5a265a1a861a261a8219140a297b287a18661948764b69276927492907291629642 box26365_15_gram21_run0_eq (box26365_15_gram21_run32_eq)

def box26365_15_gram21 : Tree 12 := .close 40 0x658185bab586b6a165a1b681b561856185bab1a6b1a5a165b681b561b1a665a1b681b6a8b1a6a186b1a5a1656194b5a265a1a861a261a8219140a297b287a18661948764b69276927492907291629642
private theorem box26365_15_gram21_checked : box26365_15_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram21_run (by decide +kernel)

def box26365_15_gram19 : Tree 12 := .split 27 0xa16565a1a165a74265a1a261a186a165619465a1a8219140a297a186a1656194529374929162a74296429042a261a821852132402140 2 9 (-192840499615455) box26365_15_gram20 box26365_15_gram21
private theorem box26365_15_gram19_checked : box26365_15_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram19_run box26365_15_gram19_left_eq box26365_15_gram19_right_eq box26365_15_gram20_checked box26365_15_gram21_checked

private def box26365_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram18_right.bind (run row26365Orientation.signs 32 0x71b881b7b1a5a165b5a2b1827142813265a152a18761a26182613241714021407120b287b1a6a186619421948764b692764271427042a821846021609140a297b287a1656194609465937492a742964290426042a261))).map Grid.toRows)
private def box26365_15_gram22_run0 : Option (Grid 12) := box26365_15_gram22_run0Rows.map Grid.ofRows
private theorem box26365_15_gram22_run0_eq : (box26365_15_gram18_right.bind (run row26365Orientation.signs 32 0x71b881b7b1a5a165b5a2b1827142813265a152a18761a26182613241714021407120b287b1a6a186619421948764b692764271427042a821846021609140a297b287a1656194609465937492a742964290426042a261)) = box26365_15_gram22_run0 := by decide +kernel

private def box26365_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram22_run0.bind (run row26365Orientation.signs 11 0x71b881b7b1a5a165b5a2b1827142813265a152a18761))).map Grid.toRows)
private def box26365_15_gram22_run32 : Option (Grid 12) := box26365_15_gram22_run32Rows.map Grid.ofRows
private theorem box26365_15_gram22_run32_eq : (box26365_15_gram22_run0.bind (run row26365Orientation.signs 11 0x71b881b7b1a5a165b5a2b1827142813265a152a18761)) = box26365_15_gram22_run32 := by decide +kernel

private theorem box26365_15_gram22_run : box26365_15_gram18_right.bind (run row26365Orientation.signs 43 0x71b881b7b1a5a165b5a2b1827142813265a152a18761a26182613241714021407120b287b1a6a186619421948764b692764271427042a821846021609140a297b287a1656194609465937492a742964290426042a261) = box26365_15_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0x71b881b7b1a5a165b5a2b1827142813265a152a18761a26182613241714021407120b287b1a6a186619421948764b692764271427042a821846021609140a297b287a1656194609465937492a742964290426042a261 box26365_15_gram22_run0_eq (box26365_15_gram22_run32_eq)

def box26365_15_gram22 : Tree 12 := .close 43 0x71b881b7b1a5a165b5a2b1827142813265a152a18761a26182613241714021407120b287b1a6a186619421948764b692764271427042a821846021609140a297b287a1656194609465937492a742964290426042a261
private theorem box26365_15_gram22_checked : box26365_15_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram22_run (by decide +kernel)

def box26365_15_gram18 : Tree 12 := .split 17 0x9140a1869165619465939072635270426381a821a297a165916565937492a7429642 2 4 (-113552515855432) box26365_15_gram19 box26365_15_gram22
private theorem box26365_15_gram18_checked : box26365_15_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram18_run box26365_15_gram18_left_eq box26365_15_gram18_right_eq box26365_15_gram19_checked box26365_15_gram22_checked

def box26365_15_gram16 : Tree 12 := .split 2 0x70427492 2 9 (-198459952293450) box26365_15_gram17 box26365_15_gram18
private theorem box26365_15_gram16_checked : box26365_15_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram16_run box26365_15_gram16_left_eq box26365_15_gram16_right_eq box26365_15_gram17_checked box26365_15_gram18_checked

def box26365_15_gram6 : Tree 12 := .split 1 0x5293 2 4 (-120865473948360) box26365_15_gram7 box26365_15_gram16
theorem box26365_15_gram6_checked : box26365_15_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram6_run box26365_15_gram6_left_eq box26365_15_gram6_right_eq box26365_15_gram7_checked box26365_15_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
