module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds

/-! # Gram checks for row 11439 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram0_left.bind (run row11439Orientation.signs 24 0x324140318230213043203241403121304320324140312130432032414031213043203241403121304320321042532153))).map Grid.toRows)
private def box11439_7_gram1_run0 : Option (Grid 12) := box11439_7_gram1_run0Rows.map Grid.ofRows
private theorem box11439_7_gram1_run0_eq : (box11439_7_gram0_left.bind (run row11439Orientation.signs 24 0x324140318230213043203241403121304320324140312130432032414031213043203241403121304320321042532153)) = box11439_7_gram1_run0 := by decide +kernel

private theorem box11439_7_gram1_run : box11439_7_gram0_left.bind (run row11439Orientation.signs 24 0x324140318230213043203241403121304320324140312130432032414031213043203241403121304320321042532153) = box11439_7_gram1_run0 :=
  box11439_7_gram1_run0_eq

private def box11439_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram1_run0 0 0 3 10 (-119931167043964) false).map Grid.toRows)
private def box11439_7_gram1_left : Option (Grid 12) := box11439_7_gram1_leftRows.map Grid.ofRows
private theorem box11439_7_gram1_left_eq : splitChild? row11439Orientation.signs box11439_7_gram1_run0 0 0 3 10 (-119931167043964) false = box11439_7_gram1_left := by decide +kernel

private def box11439_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram1_run0 0 0 3 10 (-119931167043964) true).map Grid.toRows)
private def box11439_7_gram1_right : Option (Grid 12) := box11439_7_gram1_rightRows.map Grid.ofRows
private theorem box11439_7_gram1_right_eq : splitChild? row11439Orientation.signs box11439_7_gram1_run0 0 0 3 10 (-119931167043964) true = box11439_7_gram1_right := by decide +kernel

private def box11439_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram1_left.bind (run row11439Orientation.signs 32 0x50434031402143205310321050434031214021304320531032104031402121402130432032105043403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140432040314021214021304320))).map Grid.toRows)
private def box11439_7_gram2_run0 : Option (Grid 12) := box11439_7_gram2_run0Rows.map Grid.ofRows
private theorem box11439_7_gram2_run0_eq : (box11439_7_gram1_left.bind (run row11439Orientation.signs 32 0x50434031402143205310321050434031214021304320531032104031402121402130432032105043403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140432040314021214021304320)) = box11439_7_gram2_run0 := by decide +kernel

private def box11439_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram2_run0.bind (run row11439Orientation.signs 32 0x504340314021432053103210504340312140213043205310321040314021214021304320321050434031402121402130432032104031402121402130432032104031402121402130432032104031))).map Grid.toRows)
private def box11439_7_gram2_run32 : Option (Grid 12) := box11439_7_gram2_run32Rows.map Grid.ofRows
private theorem box11439_7_gram2_run32_eq : (box11439_7_gram2_run0.bind (run row11439Orientation.signs 32 0x504340314021432053103210504340312140213043205310321040314021214021304320321050434031402121402130432032104031402121402130432032104031402121402130432032104031)) = box11439_7_gram2_run32 := by decide +kernel

private def box11439_7_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram2_run32.bind (run row11439Orientation.signs 7 0x5043403140214320531032105043))).map Grid.toRows)
private def box11439_7_gram2_run64 : Option (Grid 12) := box11439_7_gram2_run64Rows.map Grid.ofRows
private theorem box11439_7_gram2_run64_eq : (box11439_7_gram2_run32.bind (run row11439Orientation.signs 7 0x5043403140214320531032105043)) = box11439_7_gram2_run64 := by decide +kernel

private theorem box11439_7_gram2_run : box11439_7_gram1_left.bind (run row11439Orientation.signs 71 0x50434031402143205310321050434031214021304320531032104031402121402130432032105043403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140432040314021214021304320) = box11439_7_gram2_run64 :=
  run_from_eq row11439Orientation.signs 32 39 0x50434031402143205310321050434031214021304320531032104031402121402130432032105043403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140432040314021214021304320 box11439_7_gram2_run0_eq (run_from_eq row11439Orientation.signs 32 7 0x504340314021432053103210504340312140213043205310321040314021214021304320321050434031402121402130432032104031402121402130432032104031402121402130432032104031 box11439_7_gram2_run32_eq (box11439_7_gram2_run64_eq))

private def box11439_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram2_run64 0 0 0 5 (65247773994078) false).map Grid.toRows)
private def box11439_7_gram2_left : Option (Grid 12) := box11439_7_gram2_leftRows.map Grid.ofRows
private theorem box11439_7_gram2_left_eq : splitChild? row11439Orientation.signs box11439_7_gram2_run64 0 0 0 5 (65247773994078) false = box11439_7_gram2_left := by decide +kernel

private def box11439_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram2_run64 0 0 0 5 (65247773994078) true).map Grid.toRows)
private def box11439_7_gram2_right : Option (Grid 12) := box11439_7_gram2_rightRows.map Grid.ofRows
private theorem box11439_7_gram2_right_eq : splitChild? row11439Orientation.signs box11439_7_gram2_run64 0 0 0 5 (65247773994078) true = box11439_7_gram2_right := by decide +kernel

private def box11439_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram2_left.bind (run row11439Orientation.signs 10 0x5132703221303210a24321303210215085305310))).map Grid.toRows)
private def box11439_7_gram3_run0 : Option (Grid 12) := box11439_7_gram3_run0Rows.map Grid.ofRows
private theorem box11439_7_gram3_run0_eq : (box11439_7_gram2_left.bind (run row11439Orientation.signs 10 0x5132703221303210a24321303210215085305310)) = box11439_7_gram3_run0 := by decide +kernel

private theorem box11439_7_gram3_run : box11439_7_gram2_left.bind (run row11439Orientation.signs 10 0x5132703221303210a24321303210215085305310) = box11439_7_gram3_run0 :=
  box11439_7_gram3_run0_eq

private def box11439_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram3_run0 0 0 3 10 (-163337268718970) false).map Grid.toRows)
private def box11439_7_gram3_left : Option (Grid 12) := box11439_7_gram3_leftRows.map Grid.ofRows
private theorem box11439_7_gram3_left_eq : splitChild? row11439Orientation.signs box11439_7_gram3_run0 0 0 3 10 (-163337268718970) false = box11439_7_gram3_left := by decide +kernel

private def box11439_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram3_run0 0 0 3 10 (-163337268718970) true).map Grid.toRows)
private def box11439_7_gram3_right : Option (Grid 12) := box11439_7_gram3_rightRows.map Grid.ofRows
private theorem box11439_7_gram3_right_eq : splitChild? row11439Orientation.signs box11439_7_gram3_run0 0 0 3 10 (-163337268718970) true = box11439_7_gram3_right := by decide +kernel

private def box11439_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram3_left.bind (run row11439Orientation.signs 32 0x873272818231872121303210218787a582a572a5a785a7838753873285328132823185a082a5a043a05285328132a27182318150432082a5a783a183a0838073875387328532a271823140318150432085a3a783a183a7538143a15240314320))).map Grid.toRows)
private def box11439_7_gram4_run0 : Option (Grid 12) := box11439_7_gram4_run0Rows.map Grid.ofRows
private theorem box11439_7_gram4_run0_eq : (box11439_7_gram3_left.bind (run row11439Orientation.signs 32 0x873272818231872121303210218787a582a572a5a785a7838753873285328132823185a082a5a043a05285328132a27182318150432082a5a783a183a0838073875387328532a271823140318150432085a3a783a183a7538143a15240314320)) = box11439_7_gram4_run0 := by decide +kernel

private def box11439_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram4_run0.bind (run row11439Orientation.signs 16 0x873272818231872121303210218787a582a572a5a785a7838753873285328132))).map Grid.toRows)
private def box11439_7_gram4_run32 : Option (Grid 12) := box11439_7_gram4_run32Rows.map Grid.ofRows
private theorem box11439_7_gram4_run32_eq : (box11439_7_gram4_run0.bind (run row11439Orientation.signs 16 0x873272818231872121303210218787a582a572a5a785a7838753873285328132)) = box11439_7_gram4_run32 := by decide +kernel

private theorem box11439_7_gram4_run : box11439_7_gram3_left.bind (run row11439Orientation.signs 48 0x873272818231872121303210218787a582a572a5a785a7838753873285328132823185a082a5a043a05285328132a27182318150432082a5a783a183a0838073875387328532a271823140318150432085a3a783a183a7538143a15240314320) = box11439_7_gram4_run32 :=
  run_from_eq row11439Orientation.signs 32 16 0x873272818231872121303210218787a582a572a5a785a7838753873285328132823185a082a5a043a05285328132a27182318150432082a5a783a183a0838073875387328532a271823140318150432085a3a783a183a7538143a15240314320 box11439_7_gram4_run0_eq (box11439_7_gram4_run32_eq)

def box11439_7_gram4 : Tree 12 := .close 48 0x873272818231872121303210218787a582a572a5a785a7838753873285328132823185a082a5a043a05285328132a27182318150432082a5a783a183a0838073875387328532a271823140318150432085a3a783a183a7538143a15240314320
private theorem box11439_7_gram4_checked : box11439_7_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram4_run (by decide +kernel)

private def box11439_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram3_right.bind (run row11439Orientation.signs 17 0xa1525132a2512130321021a5a1838172a15287328231815082a587a385a3a753a243))).map Grid.toRows)
private def box11439_7_gram5_run0 : Option (Grid 12) := box11439_7_gram5_run0Rows.map Grid.ofRows
private theorem box11439_7_gram5_run0_eq : (box11439_7_gram3_right.bind (run row11439Orientation.signs 17 0xa1525132a2512130321021a5a1838172a15287328231815082a587a385a3a753a243)) = box11439_7_gram5_run0 := by decide +kernel

private theorem box11439_7_gram5_run : box11439_7_gram3_right.bind (run row11439Orientation.signs 17 0xa1525132a2512130321021a5a1838172a15287328231815082a587a385a3a753a243) = box11439_7_gram5_run0 :=
  box11439_7_gram5_run0_eq

def box11439_7_gram5 : Tree 12 := .close 17 0xa1525132a2512130321021a5a1838172a15287328231815082a587a385a3a753a243
private theorem box11439_7_gram5_checked : box11439_7_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram5_run (by decide +kernel)

def box11439_7_gram3 : Tree 12 := .split 10 0x5132703221303210a24321303210215085305310 3 10 (-163337268718970) box11439_7_gram4 box11439_7_gram5
private theorem box11439_7_gram3_checked : box11439_7_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram3_run box11439_7_gram3_left_eq box11439_7_gram3_right_eq box11439_7_gram4_checked box11439_7_gram5_checked

private def box11439_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram2_right.bind (run row11439Orientation.signs 9 0x531053a85043405240314350425085305310))).map Grid.toRows)
private def box11439_7_gram6_run0 : Option (Grid 12) := box11439_7_gram6_run0Rows.map Grid.ofRows
private theorem box11439_7_gram6_run0_eq : (box11439_7_gram2_right.bind (run row11439Orientation.signs 9 0x531053a85043405240314350425085305310)) = box11439_7_gram6_run0 := by decide +kernel

private theorem box11439_7_gram6_run : box11439_7_gram2_right.bind (run row11439Orientation.signs 9 0x531053a85043405240314350425085305310) = box11439_7_gram6_run0 :=
  box11439_7_gram6_run0_eq

def box11439_7_gram6 : Tree 12 := .close 9 0x531053a85043405240314350425085305310
private theorem box11439_7_gram6_checked : box11439_7_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram6_run (by decide +kernel)

def box11439_7_gram2 : Tree 12 := .split 71 0x50434031402143205310321050434031214021304320531032104031402121402130432032105043403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203210403140212140432040314021214021304320 0 5 (65247773994078) box11439_7_gram3 box11439_7_gram6
private theorem box11439_7_gram2_checked : box11439_7_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram2_run box11439_7_gram2_left_eq box11439_7_gram2_right_eq box11439_7_gram3_checked box11439_7_gram6_checked

private def box11439_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram1_right.bind (run row11439Orientation.signs 20 0xa2435043403121404320531032105043403121304320531032105043214040314021214021304320))).map Grid.toRows)
private def box11439_7_gram7_run0 : Option (Grid 12) := box11439_7_gram7_run0Rows.map Grid.ofRows
private theorem box11439_7_gram7_run0_eq : (box11439_7_gram1_right.bind (run row11439Orientation.signs 20 0xa2435043403121404320531032105043403121304320531032105043214040314021214021304320)) = box11439_7_gram7_run0 := by decide +kernel

private theorem box11439_7_gram7_run : box11439_7_gram1_right.bind (run row11439Orientation.signs 20 0xa2435043403121404320531032105043403121304320531032105043214040314021214021304320) = box11439_7_gram7_run0 :=
  box11439_7_gram7_run0_eq

private def box11439_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram7_run0 0 0 0 5 (65247773994078) false).map Grid.toRows)
private def box11439_7_gram7_left : Option (Grid 12) := box11439_7_gram7_leftRows.map Grid.ofRows
private theorem box11439_7_gram7_left_eq : splitChild? row11439Orientation.signs box11439_7_gram7_run0 0 0 0 5 (65247773994078) false = box11439_7_gram7_left := by decide +kernel

private def box11439_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram7_run0 0 0 0 5 (65247773994078) true).map Grid.toRows)
private def box11439_7_gram7_right : Option (Grid 12) := box11439_7_gram7_rightRows.map Grid.ofRows
private theorem box11439_7_gram7_right_eq : splitChild? row11439Orientation.signs box11439_7_gram7_run0 0 0 0 5 (65247773994078) true = box11439_7_gram7_right := by decide +kernel

private def box11439_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram7_left.bind (run row11439Orientation.signs 32 0xa432513240312130432042103210a243a043a0626052a43240314021a24365a22130432042103210a243a342a43240312130432042103210403121304320321021505310))).map Grid.toRows)
private def box11439_7_gram8_run0 : Option (Grid 12) := box11439_7_gram8_run0Rows.map Grid.ofRows
private theorem box11439_7_gram8_run0_eq : (box11439_7_gram7_left.bind (run row11439Orientation.signs 32 0xa432513240312130432042103210a243a043a0626052a43240314021a24365a22130432042103210a243a342a43240312130432042103210403121304320321021505310)) = box11439_7_gram8_run0 := by decide +kernel

private def box11439_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram8_run0.bind (run row11439Orientation.signs 2 0xa4325132))).map Grid.toRows)
private def box11439_7_gram8_run32 : Option (Grid 12) := box11439_7_gram8_run32Rows.map Grid.ofRows
private theorem box11439_7_gram8_run32_eq : (box11439_7_gram8_run0.bind (run row11439Orientation.signs 2 0xa4325132)) = box11439_7_gram8_run32 := by decide +kernel

private theorem box11439_7_gram8_run : box11439_7_gram7_left.bind (run row11439Orientation.signs 34 0xa432513240312130432042103210a243a043a0626052a43240314021a24365a22130432042103210a243a342a43240312130432042103210403121304320321021505310) = box11439_7_gram8_run32 :=
  run_from_eq row11439Orientation.signs 32 2 0xa432513240312130432042103210a243a043a0626052a43240314021a24365a22130432042103210a243a342a43240312130432042103210403121304320321021505310 box11439_7_gram8_run0_eq (box11439_7_gram8_run32_eq)

private def box11439_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram8_run32 0 0 3 10 (-88944314129463) false).map Grid.toRows)
private def box11439_7_gram8_left : Option (Grid 12) := box11439_7_gram8_leftRows.map Grid.ofRows
private theorem box11439_7_gram8_left_eq : splitChild? row11439Orientation.signs box11439_7_gram8_run32 0 0 3 10 (-88944314129463) false = box11439_7_gram8_left := by decide +kernel

private def box11439_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram8_run32 0 0 3 10 (-88944314129463) true).map Grid.toRows)
private def box11439_7_gram8_right : Option (Grid 12) := box11439_7_gram8_rightRows.map Grid.ofRows
private theorem box11439_7_gram8_right_eq : splitChild? row11439Orientation.signs box11439_7_gram8_run32 0 0 3 10 (-88944314129463) true = box11439_7_gram8_right := by decide +kernel

private def box11439_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram8_left.bind (run row11439Orientation.signs 10 0x32a12130321021a3a183a2438143a15284a04320))).map Grid.toRows)
private def box11439_7_gram9_run0 : Option (Grid 12) := box11439_7_gram9_run0Rows.map Grid.ofRows
private theorem box11439_7_gram9_run0_eq : (box11439_7_gram8_left.bind (run row11439Orientation.signs 10 0x32a12130321021a3a183a2438143a15284a04320)) = box11439_7_gram9_run0 := by decide +kernel

private theorem box11439_7_gram9_run : box11439_7_gram8_left.bind (run row11439Orientation.signs 10 0x32a12130321021a3a183a2438143a15284a04320) = box11439_7_gram9_run0 :=
  box11439_7_gram9_run0_eq

def box11439_7_gram9 : Tree 12 := .close 10 0x32a12130321021a3a183a2438143a15284a04320
private theorem box11439_7_gram9_checked : box11439_7_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram9_run (by decide +kernel)

private def box11439_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram8_right.bind (run row11439Orientation.signs 3 0xa45343a2a432))).map Grid.toRows)
private def box11439_7_gram10_run0 : Option (Grid 12) := box11439_7_gram10_run0Rows.map Grid.ofRows
private theorem box11439_7_gram10_run0_eq : (box11439_7_gram8_right.bind (run row11439Orientation.signs 3 0xa45343a2a432)) = box11439_7_gram10_run0 := by decide +kernel

private theorem box11439_7_gram10_run : box11439_7_gram8_right.bind (run row11439Orientation.signs 3 0xa45343a2a432) = box11439_7_gram10_run0 :=
  box11439_7_gram10_run0_eq

def box11439_7_gram10 : Tree 12 := .close 3 0xa45343a2a432
private theorem box11439_7_gram10_checked : box11439_7_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram10_run (by decide +kernel)

def box11439_7_gram8 : Tree 12 := .split 34 0xa432513240312130432042103210a243a043a0626052a43240314021a24365a22130432042103210a243a342a43240312130432042103210403121304320321021505310 3 10 (-88944314129463) box11439_7_gram9 box11439_7_gram10
private theorem box11439_7_gram8_checked : box11439_7_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram8_run box11439_7_gram8_left_eq box11439_7_gram8_right_eq box11439_7_gram9_checked box11439_7_gram10_checked

private def box11439_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram7_right.bind (run row11439Orientation.signs 10 0xa043a0524052a342324140314350425021303210))).map Grid.toRows)
private def box11439_7_gram11_run0 : Option (Grid 12) := box11439_7_gram11_run0Rows.map Grid.ofRows
private theorem box11439_7_gram11_run0_eq : (box11439_7_gram7_right.bind (run row11439Orientation.signs 10 0xa043a0524052a342324140314350425021303210)) = box11439_7_gram11_run0 := by decide +kernel

private theorem box11439_7_gram11_run : box11439_7_gram7_right.bind (run row11439Orientation.signs 10 0xa043a0524052a342324140314350425021303210) = box11439_7_gram11_run0 :=
  box11439_7_gram11_run0_eq

def box11439_7_gram11 : Tree 12 := .close 10 0xa043a0524052a342324140314350425021303210
private theorem box11439_7_gram11_checked : box11439_7_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram11_run (by decide +kernel)

def box11439_7_gram7 : Tree 12 := .split 20 0xa2435043403121404320531032105043403121304320531032105043214040314021214021304320 0 5 (65247773994078) box11439_7_gram8 box11439_7_gram11
private theorem box11439_7_gram7_checked : box11439_7_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram7_run box11439_7_gram7_left_eq box11439_7_gram7_right_eq box11439_7_gram8_checked box11439_7_gram11_checked

def box11439_7_gram1 : Tree 12 := .split 24 0x324140318230213043203241403121304320324140312130432032414031213043203241403121304320321042532153 3 10 (-119931167043964) box11439_7_gram2 box11439_7_gram7
theorem box11439_7_gram1_checked : box11439_7_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram1_run box11439_7_gram1_left_eq box11439_7_gram1_right_eq box11439_7_gram2_checked box11439_7_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
