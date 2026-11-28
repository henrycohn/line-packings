module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05.Bounds

/-! # Gram checks for row 26365 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_5_gram3_run : box26365_5_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram2_left

private def box26365_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram2_left 0 0 2 4 (-146416071061255) false).map Grid.toRows)
private def box26365_5_gram3_left : Option (Grid 12) := box26365_5_gram3_leftRows.map Grid.ofRows
private theorem box26365_5_gram3_left_eq : splitChild? row26365Orientation.signs box26365_5_gram2_left 0 0 2 4 (-146416071061255) false = box26365_5_gram3_left := by decide +kernel

private def box26365_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram2_left 0 0 2 4 (-146416071061255) true).map Grid.toRows)
private def box26365_5_gram3_right : Option (Grid 12) := box26365_5_gram3_rightRows.map Grid.ofRows
private theorem box26365_5_gram3_right_eq : splitChild? row26365Orientation.signs box26365_5_gram2_left 0 0 2 4 (-146416071061255) true = box26365_5_gram3_right := by decide +kernel

private def box26365_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram3_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_5_gram4_run0 : Option (Grid 12) := box26365_5_gram4_run0Rows.map Grid.ofRows
private theorem box26365_5_gram4_run0_eq : (box26365_5_gram3_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_5_gram4_run0 := by decide +kernel

private theorem box26365_5_gram4_run : box26365_5_gram3_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_5_gram4_run0 :=
  box26365_5_gram4_run0_eq

def box26365_5_gram4 : Tree 12 := .close 1 0x4120
private theorem box26365_5_gram4_checked : box26365_5_gram4.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram4_run (by decide +kernel)

private theorem box26365_5_gram5_run : box26365_5_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram3_right

private def box26365_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram3_right 0 0 2 9 (-182626880537307) false).map Grid.toRows)
private def box26365_5_gram5_left : Option (Grid 12) := box26365_5_gram5_leftRows.map Grid.ofRows
private theorem box26365_5_gram5_left_eq : splitChild? row26365Orientation.signs box26365_5_gram3_right 0 0 2 9 (-182626880537307) false = box26365_5_gram5_left := by decide +kernel

private def box26365_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram3_right 0 0 2 9 (-182626880537307) true).map Grid.toRows)
private def box26365_5_gram5_right : Option (Grid 12) := box26365_5_gram5_rightRows.map Grid.ofRows
private theorem box26365_5_gram5_right_eq : splitChild? row26365Orientation.signs box26365_5_gram3_right 0 0 2 9 (-182626880537307) true = box26365_5_gram5_right := by decide +kernel

private theorem box26365_5_gram6_run : box26365_5_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram5_left

private def box26365_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram5_left 0 0 2 4 (-128178946977923) false).map Grid.toRows)
private def box26365_5_gram6_left : Option (Grid 12) := box26365_5_gram6_leftRows.map Grid.ofRows
private theorem box26365_5_gram6_left_eq : splitChild? row26365Orientation.signs box26365_5_gram5_left 0 0 2 4 (-128178946977923) false = box26365_5_gram6_left := by decide +kernel

private def box26365_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram5_left 0 0 2 4 (-128178946977923) true).map Grid.toRows)
private def box26365_5_gram6_right : Option (Grid 12) := box26365_5_gram6_rightRows.map Grid.ofRows
private theorem box26365_5_gram6_right_eq : splitChild? row26365Orientation.signs box26365_5_gram5_left 0 0 2 4 (-128178946977923) true = box26365_5_gram6_right := by decide +kernel

private def box26365_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram6_left.bind (run row26365Orientation.signs 23 0xa261b287a18687b2a821b28787b2a261b287a1868761a821a1657642714270426521712052937492604232402140))).map Grid.toRows)
private def box26365_5_gram7_run0 : Option (Grid 12) := box26365_5_gram7_run0Rows.map Grid.ofRows
private theorem box26365_5_gram7_run0_eq : (box26365_5_gram6_left.bind (run row26365Orientation.signs 23 0xa261b287a18687b2a821b28787b2a261b287a1868761a821a1657642714270426521712052937492604232402140)) = box26365_5_gram7_run0 := by decide +kernel

private theorem box26365_5_gram7_run : box26365_5_gram6_left.bind (run row26365Orientation.signs 23 0xa261b287a18687b2a821b28787b2a261b287a1868761a821a1657642714270426521712052937492604232402140) = box26365_5_gram7_run0 :=
  box26365_5_gram7_run0_eq

private def box26365_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram7_run0 0 0 2 9 (-194315689558709) false).map Grid.toRows)
private def box26365_5_gram7_left : Option (Grid 12) := box26365_5_gram7_leftRows.map Grid.ofRows
private theorem box26365_5_gram7_left_eq : splitChild? row26365Orientation.signs box26365_5_gram7_run0 0 0 2 9 (-194315689558709) false = box26365_5_gram7_left := by decide +kernel

private def box26365_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram7_run0 0 0 2 9 (-194315689558709) true).map Grid.toRows)
private def box26365_5_gram7_right : Option (Grid 12) := box26365_5_gram7_rightRows.map Grid.ofRows
private theorem box26365_5_gram7_right_eq : splitChild? row26365Orientation.signs box26365_5_gram7_run0 0 0 2 9 (-194315689558709) true = box26365_5_gram7_right := by decide +kernel

private def box26365_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram7_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b287b1a6a186b1a587b2b382b532b2818761a82182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a8219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a2745293769274929072916290629642))).map Grid.toRows)
private def box26365_5_gram8_run0 : Option (Grid 12) := box26365_5_gram8_run0Rows.map Grid.ofRows
private theorem box26365_5_gram8_run0_eq : (box26365_5_gram7_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b287b1a6a186b1a587b2b382b532b2818761a82182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a8219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a2745293769274929072916290629642)) = box26365_5_gram8_run0 := by decide +kernel

private def box26365_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram8_run0.bind (run row26365Orientation.signs 25 0xb392b382b972b932b28182b7b287b1a6a186b1a587b2b382b532b2818761a82182b7b287b1a6a186b1a5a1656194219487b2))).map Grid.toRows)
private def box26365_5_gram8_run32 : Option (Grid 12) := box26365_5_gram8_run32Rows.map Grid.ofRows
private theorem box26365_5_gram8_run32_eq : (box26365_5_gram8_run0.bind (run row26365Orientation.signs 25 0xb392b382b972b932b28182b7b287b1a6a186b1a587b2b382b532b2818761a82182b7b287b1a6a186b1a5a1656194219487b2)) = box26365_5_gram8_run32 := by decide +kernel

private theorem box26365_5_gram8_run : box26365_5_gram7_left.bind (run row26365Orientation.signs 57 0xb392b382b972b932b28182b7b287b1a6a186b1a587b2b382b532b2818761a82182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a8219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a2745293769274929072916290629642) = box26365_5_gram8_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0xb392b382b972b932b28182b7b287b1a6a186b1a587b2b382b532b2818761a82182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a8219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a2745293769274929072916290629642 box26365_5_gram8_run0_eq (box26365_5_gram8_run32_eq)

def box26365_5_gram8 : Tree 12 := .close 57 0xb392b382b972b932b28182b7b287b1a6a186b1a587b2b382b532b2818761a82182b7b287b1a6a186b1a5a1656194219487b29162b53265a1b28187618261a8219140b287b1a6a186b1a5a16561949072764271427042b5328761a821652191409130a2745293769274929072916290629642
private theorem box26365_5_gram8_checked : box26365_5_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram8_run (by decide +kernel)

private def box26365_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram7_right.bind (run row26365Orientation.signs 32 0xb287b1a6a186b1a5b5328761a821719461942194529387b2a26153219140b287a186619421949072714270428761a82191409130a2745293769274929072916290629642))).map Grid.toRows)
private def box26365_5_gram9_run0 : Option (Grid 12) := box26365_5_gram9_run0Rows.map Grid.ofRows
private theorem box26365_5_gram9_run0_eq : (box26365_5_gram7_right.bind (run row26365Orientation.signs 32 0xb287b1a6a186b1a5b5328761a821719461942194529387b2a26153219140b287a186619421949072714270428761a82191409130a2745293769274929072916290629642)) = box26365_5_gram9_run0 := by decide +kernel

private def box26365_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram9_run0.bind (run row26365Orientation.signs 2 0xb287b1a6))).map Grid.toRows)
private def box26365_5_gram9_run32 : Option (Grid 12) := box26365_5_gram9_run32Rows.map Grid.ofRows
private theorem box26365_5_gram9_run32_eq : (box26365_5_gram9_run0.bind (run row26365Orientation.signs 2 0xb287b1a6)) = box26365_5_gram9_run32 := by decide +kernel

private theorem box26365_5_gram9_run : box26365_5_gram7_right.bind (run row26365Orientation.signs 34 0xb287b1a6a186b1a5b5328761a821719461942194529387b2a26153219140b287a186619421949072714270428761a82191409130a2745293769274929072916290629642) = box26365_5_gram9_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0xb287b1a6a186b1a5b5328761a821719461942194529387b2a26153219140b287a186619421949072714270428761a82191409130a2745293769274929072916290629642 box26365_5_gram9_run0_eq (box26365_5_gram9_run32_eq)

private def box26365_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram9_run32 0 0 2 4 (-137297509019589) false).map Grid.toRows)
private def box26365_5_gram9_left : Option (Grid 12) := box26365_5_gram9_leftRows.map Grid.ofRows
private theorem box26365_5_gram9_left_eq : splitChild? row26365Orientation.signs box26365_5_gram9_run32 0 0 2 4 (-137297509019589) false = box26365_5_gram9_left := by decide +kernel

private def box26365_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram9_run32 0 0 2 4 (-137297509019589) true).map Grid.toRows)
private def box26365_5_gram9_right : Option (Grid 12) := box26365_5_gram9_rightRows.map Grid.ofRows
private theorem box26365_5_gram9_right_eq : splitChild? row26365Orientation.signs box26365_5_gram9_run32 0 0 2 4 (-137297509019589) true = box26365_5_gram9_right := by decide +kernel

private def box26365_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram9_left.bind (run row26365Orientation.signs 24 0xb186b1a5b1a46194b674b4837492b392b382b972b472916296427642b932b53284328132b2818261b321532132402140))).map Grid.toRows)
private def box26365_5_gram10_run0 : Option (Grid 12) := box26365_5_gram10_run0Rows.map Grid.ofRows
private theorem box26365_5_gram10_run0_eq : (box26365_5_gram9_left.bind (run row26365Orientation.signs 24 0xb186b1a5b1a46194b674b4837492b392b382b972b472916296427642b932b53284328132b2818261b321532132402140)) = box26365_5_gram10_run0 := by decide +kernel

private theorem box26365_5_gram10_run : box26365_5_gram9_left.bind (run row26365Orientation.signs 24 0xb186b1a5b1a46194b674b4837492b392b382b972b472916296427642b932b53284328132b2818261b321532132402140) = box26365_5_gram10_run0 :=
  box26365_5_gram10_run0_eq

def box26365_5_gram10 : Tree 12 := .close 24 0xb186b1a5b1a46194b674b4837492b392b382b972b472916296427642b932b53284328132b2818261b321532132402140
private theorem box26365_5_gram10_checked : box26365_5_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram10_run (by decide +kernel)

private def box26365_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram9_right.bind (run row26365Orientation.signs 10 0x82b7b2818761b1a67196a186b1a5619496427642))).map Grid.toRows)
private def box26365_5_gram11_run0 : Option (Grid 12) := box26365_5_gram11_run0Rows.map Grid.ofRows
private theorem box26365_5_gram11_run0_eq : (box26365_5_gram9_right.bind (run row26365Orientation.signs 10 0x82b7b2818761b1a67196a186b1a5619496427642)) = box26365_5_gram11_run0 := by decide +kernel

private theorem box26365_5_gram11_run : box26365_5_gram9_right.bind (run row26365Orientation.signs 10 0x82b7b2818761b1a67196a186b1a5619496427642) = box26365_5_gram11_run0 :=
  box26365_5_gram11_run0_eq

def box26365_5_gram11 : Tree 12 := .close 10 0x82b7b2818761b1a67196a186b1a5619496427642
private theorem box26365_5_gram11_checked : box26365_5_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram11_run (by decide +kernel)

def box26365_5_gram9 : Tree 12 := .split 34 0xb287b1a6a186b1a5b5328761a821719461942194529387b2a26153219140b287a186619421949072714270428761a82191409130a2745293769274929072916290629642 2 4 (-137297509019589) box26365_5_gram10 box26365_5_gram11
private theorem box26365_5_gram9_checked : box26365_5_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram9_run box26365_5_gram9_left_eq box26365_5_gram9_right_eq box26365_5_gram10_checked box26365_5_gram11_checked

def box26365_5_gram7 : Tree 12 := .split 23 0xa261b287a18687b2a821b28787b2a261b287a1868761a821a1657642714270426521712052937492604232402140 2 9 (-194315689558709) box26365_5_gram8 box26365_5_gram9
private theorem box26365_5_gram7_checked : box26365_5_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram7_run box26365_5_gram7_left_eq box26365_5_gram7_right_eq box26365_5_gram8_checked box26365_5_gram9_checked

private def box26365_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram6_right.bind (run row26365Orientation.signs 1 0xa264))).map Grid.toRows)
private def box26365_5_gram12_run0 : Option (Grid 12) := box26365_5_gram12_run0Rows.map Grid.ofRows
private theorem box26365_5_gram12_run0_eq : (box26365_5_gram6_right.bind (run row26365Orientation.signs 1 0xa264)) = box26365_5_gram12_run0 := by decide +kernel

private theorem box26365_5_gram12_run : box26365_5_gram6_right.bind (run row26365Orientation.signs 1 0xa264) = box26365_5_gram12_run0 :=
  box26365_5_gram12_run0_eq

private def box26365_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram12_run0 0 0 2 9 (-194315689558709) false).map Grid.toRows)
private def box26365_5_gram12_left : Option (Grid 12) := box26365_5_gram12_leftRows.map Grid.ofRows
private theorem box26365_5_gram12_left_eq : splitChild? row26365Orientation.signs box26365_5_gram12_run0 0 0 2 9 (-194315689558709) false = box26365_5_gram12_left := by decide +kernel

private def box26365_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram12_run0 0 0 2 9 (-194315689558709) true).map Grid.toRows)
private def box26365_5_gram12_right : Option (Grid 12) := box26365_5_gram12_rightRows.map Grid.ofRows
private theorem box26365_5_gram12_right_eq : splitChild? row26365Orientation.signs box26365_5_gram12_run0 0 0 2 9 (-194315689558709) true = box26365_5_gram12_right := by decide +kernel

private def box26365_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram12_left.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a18691a5a165619487b2b082916265a16381a86187618261a821b28781a6a186a1657194619421949864804387b2916265a18761a2618261a821846063409140b287a186a1657194619421948764659387b290626042a821846063409140913060949042a261b287a186b07290728742764271427042a821a165a274659374929642))).map Grid.toRows)
private def box26365_5_gram13_run0 : Option (Grid 12) := box26365_5_gram13_run0Rows.map Grid.ofRows
private theorem box26365_5_gram13_run0_eq : (box26365_5_gram12_left.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a18691a5a165619487b2b082916265a16381a86187618261a821b28781a6a186a1657194619421949864804387b2916265a18761a2618261a821846063409140b287a186a1657194619421948764659387b290626042a821846063409140913060949042a261b287a186b07290728742764271427042a821a165a274659374929642)) = box26365_5_gram13_run0 := by decide +kernel

private def box26365_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram13_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a18691a5a165619487b2b082916265a16381a86187618261a821b28781a6a186a1657194619421949864804387b2916265a18761a2618261a821846063409140b287))).map Grid.toRows)
private def box26365_5_gram13_run32 : Option (Grid 12) := box26365_5_gram13_run32Rows.map Grid.ofRows
private theorem box26365_5_gram13_run32_eq : (box26365_5_gram13_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a18691a5a165619487b2b082916265a16381a86187618261a821b28781a6a186a1657194619421949864804387b2916265a18761a2618261a821846063409140b287)) = box26365_5_gram13_run32 := by decide +kernel

private def box26365_5_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram13_run32.bind (run row26365Orientation.signs 31 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a186))).map Grid.toRows)
private def box26365_5_gram13_run64 : Option (Grid 12) := box26365_5_gram13_run64Rows.map Grid.ofRows
private theorem box26365_5_gram13_run64_eq : (box26365_5_gram13_run32.bind (run row26365Orientation.signs 31 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a186)) = box26365_5_gram13_run64 := by decide +kernel

private theorem box26365_5_gram13_run : box26365_5_gram12_left.bind (run row26365Orientation.signs 95 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a18691a5a165619487b2b082916265a16381a86187618261a821b28781a6a186a1657194619421949864804387b2916265a18761a2618261a821846063409140b287a186a1657194619421948764659387b290626042a821846063409140913060949042a261b287a186b07290728742764271427042a821a165a274659374929642) = box26365_5_gram13_run64 :=
  run_from_eq row26365Orientation.signs 32 63 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a18691a5a165619487b2b082916265a16381a86187618261a821b28781a6a186a1657194619421949864804387b2916265a18761a2618261a821846063409140b287a186a1657194619421948764659387b290626042a821846063409140913060949042a261b287a186b07290728742764271427042a821a165a274659374929642 box26365_5_gram13_run0_eq (run_from_eq row26365Orientation.signs 32 31 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a18691a5a165619487b2b082916265a16381a86187618261a821b28781a6a186a1657194619421949864804387b2916265a18761a2618261a821846063409140b287 box26365_5_gram13_run32_eq (box26365_5_gram13_run64_eq))

def box26365_5_gram13 : Tree 12 := .close 95 0xb043b392b382b082b972b472b072b28182612180b297b4a6b1a681a6b1a5a1656194b5638043b382b97265a16381536182618431b980b6a8b28781a6a18691a5a165619487b2b082916265a16381a86187618261a821b28781a6a186a1657194619421949864804387b2916265a18761a2618261a821846063409140b287a186a1657194619421948764659387b290626042a821846063409140913060949042a261b287a186b07290728742764271427042a821a165a274659374929642
private theorem box26365_5_gram13_checked : box26365_5_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram13_run (by decide +kernel)

private def box26365_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram12_right.bind (run row26365Orientation.signs 32 0x612021b8b297b1a5a165b563b382b97265a18261b980b6a8b287b1a681a6a186a165219487b2b08265a16381a861a82163409140b287a186a1659864804387b2906265a18761a2618261a8218460b287a1867194619421946042a82191409130a165609465939042b0729072874271427042769274929642))).map Grid.toRows)
private def box26365_5_gram14_run0 : Option (Grid 12) := box26365_5_gram14_run0Rows.map Grid.ofRows
private theorem box26365_5_gram14_run0_eq : (box26365_5_gram12_right.bind (run row26365Orientation.signs 32 0x612021b8b297b1a5a165b563b382b97265a18261b980b6a8b287b1a681a6a186a165219487b2b08265a16381a861a82163409140b287a186a1659864804387b2906265a18761a2618261a8218460b287a1867194619421946042a82191409130a165609465939042b0729072874271427042769274929642)) = box26365_5_gram14_run0 := by decide +kernel

private def box26365_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram14_run0.bind (run row26365Orientation.signs 28 0x612021b8b297b1a5a165b563b382b97265a18261b980b6a8b287b1a681a6a186a165219487b2b08265a16381a861a82163409140b287a186))).map Grid.toRows)
private def box26365_5_gram14_run32 : Option (Grid 12) := box26365_5_gram14_run32Rows.map Grid.ofRows
private theorem box26365_5_gram14_run32_eq : (box26365_5_gram14_run0.bind (run row26365Orientation.signs 28 0x612021b8b297b1a5a165b563b382b97265a18261b980b6a8b287b1a681a6a186a165219487b2b08265a16381a861a82163409140b287a186)) = box26365_5_gram14_run32 := by decide +kernel

private theorem box26365_5_gram14_run : box26365_5_gram12_right.bind (run row26365Orientation.signs 60 0x612021b8b297b1a5a165b563b382b97265a18261b980b6a8b287b1a681a6a186a165219487b2b08265a16381a861a82163409140b287a186a1659864804387b2906265a18761a2618261a8218460b287a1867194619421946042a82191409130a165609465939042b0729072874271427042769274929642) = box26365_5_gram14_run32 :=
  run_from_eq row26365Orientation.signs 32 28 0x612021b8b297b1a5a165b563b382b97265a18261b980b6a8b287b1a681a6a186a165219487b2b08265a16381a861a82163409140b287a186a1659864804387b2906265a18761a2618261a8218460b287a1867194619421946042a82191409130a165609465939042b0729072874271427042769274929642 box26365_5_gram14_run0_eq (box26365_5_gram14_run32_eq)

def box26365_5_gram14 : Tree 12 := .close 60 0x612021b8b297b1a5a165b563b382b97265a18261b980b6a8b287b1a681a6a186a165219487b2b08265a16381a861a82163409140b287a186a1659864804387b2906265a18761a2618261a8218460b287a1867194619421946042a82191409130a165609465939042b0729072874271427042769274929642
private theorem box26365_5_gram14_checked : box26365_5_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram14_run (by decide +kernel)

def box26365_5_gram12 : Tree 12 := .split 1 0xa264 2 9 (-194315689558709) box26365_5_gram13 box26365_5_gram14
private theorem box26365_5_gram12_checked : box26365_5_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram12_run box26365_5_gram12_left_eq box26365_5_gram12_right_eq box26365_5_gram13_checked box26365_5_gram14_checked

def box26365_5_gram6 : Tree 12 := .split 0 0x0 2 4 (-128178946977923) box26365_5_gram7 box26365_5_gram12
private theorem box26365_5_gram6_checked : box26365_5_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram6_run box26365_5_gram6_left_eq box26365_5_gram6_right_eq box26365_5_gram7_checked box26365_5_gram12_checked

private def box26365_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram5_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_5_gram15_run0 : Option (Grid 12) := box26365_5_gram15_run0Rows.map Grid.ofRows
private theorem box26365_5_gram15_run0_eq : (box26365_5_gram5_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_5_gram15_run0 := by decide +kernel

private theorem box26365_5_gram15_run : box26365_5_gram5_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_5_gram15_run0 :=
  box26365_5_gram15_run0_eq

private def box26365_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram15_run0 0 0 2 4 (-128178946977923) false).map Grid.toRows)
private def box26365_5_gram15_left : Option (Grid 12) := box26365_5_gram15_leftRows.map Grid.ofRows
private theorem box26365_5_gram15_left_eq : splitChild? row26365Orientation.signs box26365_5_gram15_run0 0 0 2 4 (-128178946977923) false = box26365_5_gram15_left := by decide +kernel

private def box26365_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram15_run0 0 0 2 4 (-128178946977923) true).map Grid.toRows)
private def box26365_5_gram15_right : Option (Grid 12) := box26365_5_gram15_rightRows.map Grid.ofRows
private theorem box26365_5_gram15_right_eq : splitChild? row26365Orientation.signs box26365_5_gram15_run0 0 0 2 4 (-128178946977923) true = box26365_5_gram15_right := by decide +kernel

private def box26365_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram15_left.bind (run row26365Orientation.signs 21 0x5321a165529387b2b2878761a26190416521532191409130712052939072764271427042843232402140))).map Grid.toRows)
private def box26365_5_gram16_run0 : Option (Grid 12) := box26365_5_gram16_run0Rows.map Grid.ofRows
private theorem box26365_5_gram16_run0_eq : (box26365_5_gram15_left.bind (run row26365Orientation.signs 21 0x5321a165529387b2b2878761a26190416521532191409130712052939072764271427042843232402140)) = box26365_5_gram16_run0 := by decide +kernel

private theorem box26365_5_gram16_run : box26365_5_gram15_left.bind (run row26365Orientation.signs 21 0x5321a165529387b2b2878761a26190416521532191409130712052939072764271427042843232402140) = box26365_5_gram16_run0 :=
  box26365_5_gram16_run0_eq

private def box26365_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram16_run0 0 0 2 9 (-170938071515906) false).map Grid.toRows)
private def box26365_5_gram16_left : Option (Grid 12) := box26365_5_gram16_leftRows.map Grid.ofRows
private theorem box26365_5_gram16_left_eq : splitChild? row26365Orientation.signs box26365_5_gram16_run0 0 0 2 9 (-170938071515906) false = box26365_5_gram16_left := by decide +kernel

private def box26365_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram16_run0 0 0 2 9 (-170938071515906) true).map Grid.toRows)
private def box26365_5_gram16_right : Option (Grid 12) := box26365_5_gram16_rightRows.map Grid.ofRows
private theorem box26365_5_gram16_right_eq : splitChild? row26365Orientation.signs box26365_5_gram16_run0 0 0 2 9 (-170938071515906) true = box26365_5_gram16_right := by decide +kernel

private def box26365_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram16_left.bind (run row26365Orientation.signs 22 0x85baa821b532a251b287a186a16552938761a821652153217194219471429140a27652937692749290729642))).map Grid.toRows)
private def box26365_5_gram17_run0 : Option (Grid 12) := box26365_5_gram17_run0Rows.map Grid.ofRows
private theorem box26365_5_gram17_run0_eq : (box26365_5_gram16_left.bind (run row26365Orientation.signs 22 0x85baa821b532a251b287a186a16552938761a821652153217194219471429140a27652937692749290729642)) = box26365_5_gram17_run0 := by decide +kernel

private theorem box26365_5_gram17_run : box26365_5_gram16_left.bind (run row26365Orientation.signs 22 0x85baa821b532a251b287a186a16552938761a821652153217194219471429140a27652937692749290729642) = box26365_5_gram17_run0 :=
  box26365_5_gram17_run0_eq

private def box26365_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram17_run0 0 0 2 4 (-137297509019589) false).map Grid.toRows)
private def box26365_5_gram17_left : Option (Grid 12) := box26365_5_gram17_leftRows.map Grid.ofRows
private theorem box26365_5_gram17_left_eq : splitChild? row26365Orientation.signs box26365_5_gram17_run0 0 0 2 4 (-137297509019589) false = box26365_5_gram17_left := by decide +kernel

private def box26365_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram17_run0 0 0 2 4 (-137297509019589) true).map Grid.toRows)
private def box26365_5_gram17_right : Option (Grid 12) := box26365_5_gram17_rightRows.map Grid.ofRows
private theorem box26365_5_gram17_right_eq : splitChild? row26365Orientation.signs box26365_5_gram17_run0 0 0 2 4 (-137297509019589) true = box26365_5_gram17_right := by decide +kernel

private def box26365_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram17_left.bind (run row26365Orientation.signs 16 0x82b7b2858764529352838253769274929642b532853284328261532132402140))).map Grid.toRows)
private def box26365_5_gram18_run0 : Option (Grid 12) := box26365_5_gram18_run0Rows.map Grid.ofRows
private theorem box26365_5_gram18_run0_eq : (box26365_5_gram17_left.bind (run row26365Orientation.signs 16 0x82b7b2858764529352838253769274929642b532853284328261532132402140)) = box26365_5_gram18_run0 := by decide +kernel

private theorem box26365_5_gram18_run : box26365_5_gram17_left.bind (run row26365Orientation.signs 16 0x82b7b2858764529352838253769274929642b532853284328261532132402140) = box26365_5_gram18_run0 :=
  box26365_5_gram18_run0_eq

def box26365_5_gram18 : Tree 12 := .close 16 0x82b7b2858764529352838253769274929642b532853284328261532132402140
private theorem box26365_5_gram18_checked : box26365_5_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram18_run (by decide +kernel)

private def box26365_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram17_right.bind (run row26365Orientation.signs 20 0x82b7b2818761b1a67196a186b1a561942194764271428261a8219140a1866194a274749296429042))).map Grid.toRows)
private def box26365_5_gram19_run0 : Option (Grid 12) := box26365_5_gram19_run0Rows.map Grid.ofRows
private theorem box26365_5_gram19_run0_eq : (box26365_5_gram17_right.bind (run row26365Orientation.signs 20 0x82b7b2818761b1a67196a186b1a561942194764271428261a8219140a1866194a274749296429042)) = box26365_5_gram19_run0 := by decide +kernel

private theorem box26365_5_gram19_run : box26365_5_gram17_right.bind (run row26365Orientation.signs 20 0x82b7b2818761b1a67196a186b1a561942194764271428261a8219140a1866194a274749296429042) = box26365_5_gram19_run0 :=
  box26365_5_gram19_run0_eq

def box26365_5_gram19 : Tree 12 := .close 20 0x82b7b2818761b1a67196a186b1a561942194764271428261a8219140a1866194a274749296429042
private theorem box26365_5_gram19_checked : box26365_5_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram19_run (by decide +kernel)

def box26365_5_gram17 : Tree 12 := .split 22 0x85baa821b532a251b287a186a16552938761a821652153217194219471429140a27652937692749290729642 2 4 (-137297509019589) box26365_5_gram18 box26365_5_gram19
private theorem box26365_5_gram17_checked : box26365_5_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram17_run box26365_5_gram17_left_eq box26365_5_gram17_right_eq box26365_5_gram18_checked box26365_5_gram19_checked

private def box26365_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram16_right.bind (run row26365Orientation.signs 32 0x42868253843185ba8152b532528185bab5325281a821532185baa297b287a165529387b2a742b53265a1a251a82185215321a297b287a186a165529387b2a74265a18761a251a8215321a297b2877196a186a16521945293a742714265a18761a251a82153219140a2977196a18652937692749290729642a821))).map Grid.toRows)
private def box26365_5_gram20_run0 : Option (Grid 12) := box26365_5_gram20_run0Rows.map Grid.ofRows
private theorem box26365_5_gram20_run0_eq : (box26365_5_gram16_right.bind (run row26365Orientation.signs 32 0x42868253843185ba8152b532528185bab5325281a821532185baa297b287a165529387b2a742b53265a1a251a82185215321a297b287a186a165529387b2a74265a18761a251a8215321a297b2877196a186a16521945293a742714265a18761a251a82153219140a2977196a18652937692749290729642a821)) = box26365_5_gram20_run0 := by decide +kernel

private def box26365_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram20_run0.bind (run row26365Orientation.signs 29 0x42868253843185ba8152b532528185bab5325281a821532185baa297b287a165529387b2a742b53265a1a251a82185215321a297b287a186a165))).map Grid.toRows)
private def box26365_5_gram20_run32 : Option (Grid 12) := box26365_5_gram20_run32Rows.map Grid.ofRows
private theorem box26365_5_gram20_run32_eq : (box26365_5_gram20_run0.bind (run row26365Orientation.signs 29 0x42868253843185ba8152b532528185bab5325281a821532185baa297b287a165529387b2a742b53265a1a251a82185215321a297b287a186a165)) = box26365_5_gram20_run32 := by decide +kernel

private theorem box26365_5_gram20_run : box26365_5_gram16_right.bind (run row26365Orientation.signs 61 0x42868253843185ba8152b532528185bab5325281a821532185baa297b287a165529387b2a742b53265a1a251a82185215321a297b287a186a165529387b2a74265a18761a251a8215321a297b2877196a186a16521945293a742714265a18761a251a82153219140a2977196a18652937692749290729642a821) = box26365_5_gram20_run32 :=
  run_from_eq row26365Orientation.signs 32 29 0x42868253843185ba8152b532528185bab5325281a821532185baa297b287a165529387b2a742b53265a1a251a82185215321a297b287a186a165529387b2a74265a18761a251a8215321a297b2877196a186a16521945293a742714265a18761a251a82153219140a2977196a18652937692749290729642a821 box26365_5_gram20_run0_eq (box26365_5_gram20_run32_eq)

def box26365_5_gram20 : Tree 12 := .close 61 0x42868253843185ba8152b532528185bab5325281a821532185baa297b287a165529387b2a742b53265a1a251a82185215321a297b287a186a165529387b2a74265a18761a251a8215321a297b2877196a186a16521945293a742714265a18761a251a82153219140a2977196a18652937692749290729642a821
private theorem box26365_5_gram20_checked : box26365_5_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram20_run (by decide +kernel)

def box26365_5_gram16 : Tree 12 := .split 21 0x5321a165529387b2b2878761a26190416521532191409130712052939072764271427042843232402140 2 9 (-170938071515906) box26365_5_gram17 box26365_5_gram20
private theorem box26365_5_gram16_checked : box26365_5_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram16_run box26365_5_gram16_left_eq box26365_5_gram16_right_eq box26365_5_gram17_checked box26365_5_gram20_checked

private theorem box26365_5_gram21_run : box26365_5_gram15_right.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram15_right :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram15_right

private def box26365_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram15_right 0 0 2 9 (-170938071515906) false).map Grid.toRows)
private def box26365_5_gram21_left : Option (Grid 12) := box26365_5_gram21_leftRows.map Grid.ofRows
private theorem box26365_5_gram21_left_eq : splitChild? row26365Orientation.signs box26365_5_gram15_right 0 0 2 9 (-170938071515906) false = box26365_5_gram21_left := by decide +kernel

private def box26365_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram15_right 0 0 2 9 (-170938071515906) true).map Grid.toRows)
private def box26365_5_gram21_right : Option (Grid 12) := box26365_5_gram21_rightRows.map Grid.ofRows
private theorem box26365_5_gram21_right_eq : splitChild? row26365Orientation.signs box26365_5_gram15_right 0 0 2 9 (-170938071515906) true = box26365_5_gram21_right := by decide +kernel

private def box26365_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram21_left.bind (run row26365Orientation.signs 32 0xb182b172b152b532813252a1b281b3213240b287b1a6a186b1a5a165b6827142b53265a152a18761a26182613241a821872153212140b287a186a1657194619421946593529387b28761a82193406340914091307120b2879042a261a1869072874271427042a821a1656394a2746593769274929642))).map Grid.toRows)
private def box26365_5_gram22_run0 : Option (Grid 12) := box26365_5_gram22_run0Rows.map Grid.ofRows
private theorem box26365_5_gram22_run0_eq : (box26365_5_gram21_left.bind (run row26365Orientation.signs 32 0xb182b172b152b532813252a1b281b3213240b287b1a6a186b1a5a165b6827142b53265a152a18761a26182613241a821872153212140b287a186a1657194619421946593529387b28761a82193406340914091307120b2879042a261a1869072874271427042a821a1656394a2746593769274929642)) = box26365_5_gram22_run0 := by decide +kernel

private def box26365_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram22_run0.bind (run row26365Orientation.signs 27 0xb182b172b152b532813252a1b281b3213240b287b1a6a186b1a5a165b6827142b53265a152a18761a26182613241a821872153212140))).map Grid.toRows)
private def box26365_5_gram22_run32 : Option (Grid 12) := box26365_5_gram22_run32Rows.map Grid.ofRows
private theorem box26365_5_gram22_run32_eq : (box26365_5_gram22_run0.bind (run row26365Orientation.signs 27 0xb182b172b152b532813252a1b281b3213240b287b1a6a186b1a5a165b6827142b53265a152a18761a26182613241a821872153212140)) = box26365_5_gram22_run32 := by decide +kernel

private theorem box26365_5_gram22_run : box26365_5_gram21_left.bind (run row26365Orientation.signs 59 0xb182b172b152b532813252a1b281b3213240b287b1a6a186b1a5a165b6827142b53265a152a18761a26182613241a821872153212140b287a186a1657194619421946593529387b28761a82193406340914091307120b2879042a261a1869072874271427042a821a1656394a2746593769274929642) = box26365_5_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0xb182b172b152b532813252a1b281b3213240b287b1a6a186b1a5a165b6827142b53265a152a18761a26182613241a821872153212140b287a186a1657194619421946593529387b28761a82193406340914091307120b2879042a261a1869072874271427042a821a1656394a2746593769274929642 box26365_5_gram22_run0_eq (box26365_5_gram22_run32_eq)

def box26365_5_gram22 : Tree 12 := .close 59 0xb182b172b152b532813252a1b281b3213240b287b1a6a186b1a5a165b6827142b53265a152a18761a26182613241a821872153212140b287a186a1657194619421946593529387b28761a82193406340914091307120b2879042a261a1869072874271427042a821a1656394a2746593769274929642
private theorem box26365_5_gram22_checked : box26365_5_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram22_run (by decide +kernel)

private def box26365_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram21_right.bind (run row26365Orientation.signs 12 0xa261a297a186a82191409130a16590727042659374929642))).map Grid.toRows)
private def box26365_5_gram23_run0 : Option (Grid 12) := box26365_5_gram23_run0Rows.map Grid.ofRows
private theorem box26365_5_gram23_run0_eq : (box26365_5_gram21_right.bind (run row26365Orientation.signs 12 0xa261a297a186a82191409130a16590727042659374929642)) = box26365_5_gram23_run0 := by decide +kernel

private theorem box26365_5_gram23_run : box26365_5_gram21_right.bind (run row26365Orientation.signs 12 0xa261a297a186a82191409130a16590727042659374929642) = box26365_5_gram23_run0 :=
  box26365_5_gram23_run0_eq

private def box26365_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram23_run0 0 0 2 4 (-119060384936257) false).map Grid.toRows)
private def box26365_5_gram23_left : Option (Grid 12) := box26365_5_gram23_leftRows.map Grid.ofRows
private theorem box26365_5_gram23_left_eq : splitChild? row26365Orientation.signs box26365_5_gram23_run0 0 0 2 4 (-119060384936257) false = box26365_5_gram23_left := by decide +kernel

private def box26365_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram23_run0 0 0 2 4 (-119060384936257) true).map Grid.toRows)
private def box26365_5_gram23_right : Option (Grid 12) := box26365_5_gram23_rightRows.map Grid.ofRows
private theorem box26365_5_gram23_right_eq : splitChild? row26365Orientation.signs box26365_5_gram23_run0 0 0 2 4 (-119060384936257) true = box26365_5_gram23_right := by decide +kernel

private def box26365_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram23_left.bind (run row26365Orientation.signs 12 0x61a5659393406340a18663946194609496429042a8212140))).map Grid.toRows)
private def box26365_5_gram24_run0 : Option (Grid 12) := box26365_5_gram24_run0Rows.map Grid.ofRows
private theorem box26365_5_gram24_run0_eq : (box26365_5_gram23_left.bind (run row26365Orientation.signs 12 0x61a5659393406340a18663946194609496429042a8212140)) = box26365_5_gram24_run0 := by decide +kernel

private theorem box26365_5_gram24_run : box26365_5_gram23_left.bind (run row26365Orientation.signs 12 0x61a5659393406340a18663946194609496429042a8212140) = box26365_5_gram24_run0 :=
  box26365_5_gram24_run0_eq

def box26365_5_gram24 : Tree 12 := .close 12 0x61a5659393406340a18663946194609496429042a8212140
private theorem box26365_5_gram24_checked : box26365_5_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram24_run (by decide +kernel)

private def box26365_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram23_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821))).map Grid.toRows)
private def box26365_5_gram25_run0 : Option (Grid 12) := box26365_5_gram25_run0Rows.map Grid.ofRows
private theorem box26365_5_gram25_run0_eq : (box26365_5_gram23_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821)) = box26365_5_gram25_run0 := by decide +kernel

private theorem box26365_5_gram25_run : box26365_5_gram23_right.bind (run row26365Orientation.signs 11 0x61a5659393406340a18663946194609496429042a821) = box26365_5_gram25_run0 :=
  box26365_5_gram25_run0_eq

def box26365_5_gram25 : Tree 12 := .close 11 0x61a5659393406340a18663946194609496429042a821
private theorem box26365_5_gram25_checked : box26365_5_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram25_run (by decide +kernel)

def box26365_5_gram23 : Tree 12 := .split 12 0xa261a297a186a82191409130a16590727042659374929642 2 4 (-119060384936257) box26365_5_gram24 box26365_5_gram25
private theorem box26365_5_gram23_checked : box26365_5_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram23_run box26365_5_gram23_left_eq box26365_5_gram23_right_eq box26365_5_gram24_checked box26365_5_gram25_checked

def box26365_5_gram21 : Tree 12 := .split 0 0x0 2 9 (-170938071515906) box26365_5_gram22 box26365_5_gram23
private theorem box26365_5_gram21_checked : box26365_5_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram21_run box26365_5_gram21_left_eq box26365_5_gram21_right_eq box26365_5_gram22_checked box26365_5_gram23_checked

def box26365_5_gram15 : Tree 12 := .split 1 0x7492 2 4 (-128178946977923) box26365_5_gram16 box26365_5_gram21
private theorem box26365_5_gram15_checked : box26365_5_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram15_run box26365_5_gram15_left_eq box26365_5_gram15_right_eq box26365_5_gram16_checked box26365_5_gram21_checked

def box26365_5_gram5 : Tree 12 := .split 0 0x0 2 9 (-182626880537307) box26365_5_gram6 box26365_5_gram15
private theorem box26365_5_gram5_checked : box26365_5_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram5_run box26365_5_gram5_left_eq box26365_5_gram5_right_eq box26365_5_gram6_checked box26365_5_gram15_checked

def box26365_5_gram3 : Tree 12 := .split 0 0x0 2 4 (-146416071061255) box26365_5_gram4 box26365_5_gram5
theorem box26365_5_gram3_checked : box26365_5_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram3_run box26365_5_gram3_left_eq box26365_5_gram3_right_eq box26365_5_gram4_checked box26365_5_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
