module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box19025_10_start : Option (Grid 12) := box19025_10_startRows.map Grid.ofRows
private theorem box19025_10_start_eq : (some (angleStart row19025Pattern row19025Cuts (207482242207841, 207851678114774))) = box19025_10_start := by decide +kernel

private def box19025_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_start.bind (run row19025Orientation.signs 7 0x213032102153321065a221303210))).map Grid.toRows)
private def box19025_10_gram0_run0 : Option (Grid 12) := box19025_10_gram0_run0Rows.map Grid.ofRows
private theorem box19025_10_gram0_run0_eq : (box19025_10_start.bind (run row19025Orientation.signs 7 0x213032102153321065a221303210)) = box19025_10_gram0_run0 := by decide +kernel

private theorem box19025_10_gram0_run : box19025_10_start.bind (run row19025Orientation.signs 7 0x213032102153321065a221303210) = box19025_10_gram0_run0 :=
  box19025_10_gram0_run0_eq

private def box19025_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram0_run0 0 0 3 10 (-107825354443449) false).map Grid.toRows)
private def box19025_10_gram0_left : Option (Grid 12) := box19025_10_gram0_leftRows.map Grid.ofRows
private theorem box19025_10_gram0_left_eq : splitChild? row19025Orientation.signs box19025_10_gram0_run0 0 0 3 10 (-107825354443449) false = box19025_10_gram0_left := by decide +kernel

private def box19025_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram0_run0 0 0 3 10 (-107825354443449) true).map Grid.toRows)
private def box19025_10_gram0_right : Option (Grid 12) := box19025_10_gram0_rightRows.map Grid.ofRows
private theorem box19025_10_gram0_right_eq : splitChild? row19025Orientation.signs box19025_10_gram0_run0 0 0 3 10 (-107825354443449) true = box19025_10_gram0_right := by decide +kernel

private def box19025_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram0_left.bind (run row19025Orientation.signs 11 0x52b3b253b352b2313210b3a721a5ba53a13221303210))).map Grid.toRows)
private def box19025_10_gram1_run0 : Option (Grid 12) := box19025_10_gram1_run0Rows.map Grid.ofRows
private theorem box19025_10_gram1_run0_eq : (box19025_10_gram0_left.bind (run row19025Orientation.signs 11 0x52b3b253b352b2313210b3a721a5ba53a13221303210)) = box19025_10_gram1_run0 := by decide +kernel

private theorem box19025_10_gram1_run : box19025_10_gram0_left.bind (run row19025Orientation.signs 11 0x52b3b253b352b2313210b3a721a5ba53a13221303210) = box19025_10_gram1_run0 :=
  box19025_10_gram1_run0_eq

def box19025_10_gram1 : Tree 12 := .close 11 0x52b3b253b352b2313210b3a721a5ba53a13221303210
private theorem box19025_10_gram1_checked : box19025_10_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_10_gram1_run (by decide +kernel)

private def box19025_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram0_right.bind (run row19025Orientation.signs 14 0x3210a152605250218230213032102153213032102153213032102153))).map Grid.toRows)
private def box19025_10_gram2_run0 : Option (Grid 12) := box19025_10_gram2_run0Rows.map Grid.ofRows
private theorem box19025_10_gram2_run0_eq : (box19025_10_gram0_right.bind (run row19025Orientation.signs 14 0x3210a152605250218230213032102153213032102153213032102153)) = box19025_10_gram2_run0 := by decide +kernel

private theorem box19025_10_gram2_run : box19025_10_gram0_right.bind (run row19025Orientation.signs 14 0x3210a152605250218230213032102153213032102153213032102153) = box19025_10_gram2_run0 :=
  box19025_10_gram2_run0_eq

private def box19025_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram2_run0 0 0 1 10 (128934552084489) false).map Grid.toRows)
private def box19025_10_gram2_left : Option (Grid 12) := box19025_10_gram2_leftRows.map Grid.ofRows
private theorem box19025_10_gram2_left_eq : splitChild? row19025Orientation.signs box19025_10_gram2_run0 0 0 1 10 (128934552084489) false = box19025_10_gram2_left := by decide +kernel

private def box19025_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram2_run0 0 0 1 10 (128934552084489) true).map Grid.toRows)
private def box19025_10_gram2_right : Option (Grid 12) := box19025_10_gram2_rightRows.map Grid.ofRows
private theorem box19025_10_gram2_right_eq : splitChild? row19025Orientation.signs box19025_10_gram2_run0 0 0 1 10 (128934552084489) true = box19025_10_gram2_right := by decide +kernel

private def box19025_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram2_left.bind (run row19025Orientation.signs 32 0xb652653263a06320321063b8a6b7a3b7b3a721a5ba73b352b2a1a051ba21a321a02186a0a6b7a2b5ba73a873a853b352a132b2a1a051ba21a321a021502121303210a3b7b3a787b3b352a132b2a1a051ba21a32121303210a3b7b3a7b352a1526052b2a1ba21a32150212130321021a5))).map Grid.toRows)
private def box19025_10_gram3_run0 : Option (Grid 12) := box19025_10_gram3_run0Rows.map Grid.ofRows
private theorem box19025_10_gram3_run0_eq : (box19025_10_gram2_left.bind (run row19025Orientation.signs 32 0xb652653263a06320321063b8a6b7a3b7b3a721a5ba73b352b2a1a051ba21a321a02186a0a6b7a2b5ba73a873a853b352a132b2a1a051ba21a321a021502121303210a3b7b3a787b3b352a132b2a1a051ba21a32121303210a3b7b3a7b352a1526052b2a1ba21a32150212130321021a5)) = box19025_10_gram3_run0 := by decide +kernel

private def box19025_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram3_run0.bind (run row19025Orientation.signs 24 0xb652653263a06320321063b8a6b7a3b7b3a721a5ba73b352b2a1a051ba21a321a02186a0a6b7a2b5ba73a873a853b352))).map Grid.toRows)
private def box19025_10_gram3_run32 : Option (Grid 12) := box19025_10_gram3_run32Rows.map Grid.ofRows
private theorem box19025_10_gram3_run32_eq : (box19025_10_gram3_run0.bind (run row19025Orientation.signs 24 0xb652653263a06320321063b8a6b7a3b7b3a721a5ba73b352b2a1a051ba21a321a02186a0a6b7a2b5ba73a873a853b352)) = box19025_10_gram3_run32 := by decide +kernel

private theorem box19025_10_gram3_run : box19025_10_gram2_left.bind (run row19025Orientation.signs 56 0xb652653263a06320321063b8a6b7a3b7b3a721a5ba73b352b2a1a051ba21a321a02186a0a6b7a2b5ba73a873a853b352a132b2a1a051ba21a321a021502121303210a3b7b3a787b3b352a132b2a1a051ba21a32121303210a3b7b3a7b352a1526052b2a1ba21a32150212130321021a5) = box19025_10_gram3_run32 :=
  run_from_eq row19025Orientation.signs 32 24 0xb652653263a06320321063b8a6b7a3b7b3a721a5ba73b352b2a1a051ba21a321a02186a0a6b7a2b5ba73a873a853b352a132b2a1a051ba21a321a021502121303210a3b7b3a787b3b352a132b2a1a051ba21a32121303210a3b7b3a7b352a1526052b2a1ba21a32150212130321021a5 box19025_10_gram3_run0_eq (box19025_10_gram3_run32_eq)

def box19025_10_gram3 : Tree 12 := .close 56 0xb652653263a06320321063b8a6b7a3b7b3a721a5ba73b352b2a1a051ba21a321a02186a0a6b7a2b5ba73a873a853b352a132b2a1a051ba21a321a021502121303210a3b7b3a787b3b352a132b2a1a051ba21a32121303210a3b7b3a7b352a1526052b2a1ba21a32150212130321021a5
private theorem box19025_10_gram3_checked : box19025_10_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_10_gram3_run (by decide +kernel)

private def box19025_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051))).map Grid.toRows)
private def box19025_10_gram4_run0 : Option (Grid 12) := box19025_10_gram4_run0Rows.map Grid.ofRows
private theorem box19025_10_gram4_run0_eq : (box19025_10_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051)) = box19025_10_gram4_run0 := by decide +kernel

private theorem box19025_10_gram4_run : box19025_10_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051) = box19025_10_gram4_run0 :=
  box19025_10_gram4_run0_eq

private def box19025_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram4_run0 0 0 3 10 (-66115536653850) false).map Grid.toRows)
private def box19025_10_gram4_left : Option (Grid 12) := box19025_10_gram4_leftRows.map Grid.ofRows
private theorem box19025_10_gram4_left_eq : splitChild? row19025Orientation.signs box19025_10_gram4_run0 0 0 3 10 (-66115536653850) false = box19025_10_gram4_left := by decide +kernel

private def box19025_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram4_run0 0 0 3 10 (-66115536653850) true).map Grid.toRows)
private def box19025_10_gram4_right : Option (Grid 12) := box19025_10_gram4_rightRows.map Grid.ofRows
private theorem box19025_10_gram4_right_eq : splitChild? row19025Orientation.signs box19025_10_gram4_run0 0 0 3 10 (-66115536653850) true = box19025_10_gram4_right := by decide +kernel

private def box19025_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram4_left.bind (run row19025Orientation.signs 32 0x321032a721a572a3a2737263637272b172a0213072b532b570a375837183b21081a587b381a3a183a873b352b05275b1a051b031a031b1a581a587b3b2a3a183a873b07387b163b7b3a781a570a3a873a073a853a132))).map Grid.toRows)
private def box19025_10_gram5_run0 : Option (Grid 12) := box19025_10_gram5_run0Rows.map Grid.ofRows
private theorem box19025_10_gram5_run0_eq : (box19025_10_gram4_left.bind (run row19025Orientation.signs 32 0x321032a721a572a3a2737263637272b172a0213072b532b570a375837183b21081a587b381a3a183a873b352b05275b1a051b031a031b1a581a587b3b2a3a183a873b07387b163b7b3a781a570a3a873a073a853a132)) = box19025_10_gram5_run0 := by decide +kernel

private def box19025_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram5_run0.bind (run row19025Orientation.signs 11 0x321032a721a572a3a2737263637272b172a0213072b5))).map Grid.toRows)
private def box19025_10_gram5_run32 : Option (Grid 12) := box19025_10_gram5_run32Rows.map Grid.ofRows
private theorem box19025_10_gram5_run32_eq : (box19025_10_gram5_run0.bind (run row19025Orientation.signs 11 0x321032a721a572a3a2737263637272b172a0213072b5)) = box19025_10_gram5_run32 := by decide +kernel

private theorem box19025_10_gram5_run : box19025_10_gram4_left.bind (run row19025Orientation.signs 43 0x321032a721a572a3a2737263637272b172a0213072b532b570a375837183b21081a587b381a3a183a873b352b05275b1a051b031a031b1a581a587b3b2a3a183a873b07387b163b7b3a781a570a3a873a073a853a132) = box19025_10_gram5_run32 :=
  run_from_eq row19025Orientation.signs 32 11 0x321032a721a572a3a2737263637272b172a0213072b532b570a375837183b21081a587b381a3a183a873b352b05275b1a051b031a031b1a581a587b3b2a3a183a873b07387b163b7b3a781a570a3a873a073a853a132 box19025_10_gram5_run0_eq (box19025_10_gram5_run32_eq)

def box19025_10_gram5 : Tree 12 := .close 43 0x321032a721a572a3a2737263637272b172a0213072b532b570a375837183b21081a587b381a3a183a873b352b05275b1a051b031a031b1a581a587b3b2a3a183a873b07387b163b7b3a781a570a3a873a073a853a132
private theorem box19025_10_gram5_checked : box19025_10_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_10_gram5_run (by decide +kernel)

private def box19025_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram4_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_10_gram6_run0 : Option (Grid 12) := box19025_10_gram6_run0Rows.map Grid.ofRows
private theorem box19025_10_gram6_run0_eq : (box19025_10_gram4_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_10_gram6_run0 := by decide +kernel

private theorem box19025_10_gram6_run : box19025_10_gram4_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_10_gram6_run0 :=
  box19025_10_gram6_run0_eq

private def box19025_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram6_run0 0 0 1 10 (168393115099631) false).map Grid.toRows)
private def box19025_10_gram6_left : Option (Grid 12) := box19025_10_gram6_leftRows.map Grid.ofRows
private theorem box19025_10_gram6_left_eq : splitChild? row19025Orientation.signs box19025_10_gram6_run0 0 0 1 10 (168393115099631) false = box19025_10_gram6_left := by decide +kernel

private def box19025_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram6_run0 0 0 1 10 (168393115099631) true).map Grid.toRows)
private def box19025_10_gram6_right : Option (Grid 12) := box19025_10_gram6_rightRows.map Grid.ofRows
private theorem box19025_10_gram6_right_eq : splitChild? row19025Orientation.signs box19025_10_gram6_run0 0 0 1 10 (168393115099631) true = box19025_10_gram6_right := by decide +kernel

private def box19025_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram6_left.bind (run row19025Orientation.signs 1 0xa051))).map Grid.toRows)
private def box19025_10_gram7_run0 : Option (Grid 12) := box19025_10_gram7_run0Rows.map Grid.ofRows
private theorem box19025_10_gram7_run0_eq : (box19025_10_gram6_left.bind (run row19025Orientation.signs 1 0xa051)) = box19025_10_gram7_run0 := by decide +kernel

private theorem box19025_10_gram7_run : box19025_10_gram6_left.bind (run row19025Orientation.signs 1 0xa051) = box19025_10_gram7_run0 :=
  box19025_10_gram7_run0_eq

private def box19025_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram7_run0 0 0 3 10 (-45260627759050) false).map Grid.toRows)
private def box19025_10_gram7_left : Option (Grid 12) := box19025_10_gram7_leftRows.map Grid.ofRows
private theorem box19025_10_gram7_left_eq : splitChild? row19025Orientation.signs box19025_10_gram7_run0 0 0 3 10 (-45260627759050) false = box19025_10_gram7_left := by decide +kernel

private def box19025_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram7_run0 0 0 3 10 (-45260627759050) true).map Grid.toRows)
private def box19025_10_gram7_right : Option (Grid 12) := box19025_10_gram7_rightRows.map Grid.ofRows
private theorem box19025_10_gram7_right_eq : splitChild? row19025Orientation.signs box19025_10_gram7_run0 0 0 3 10 (-45260627759050) true = box19025_10_gram7_right := by decide +kernel

private def box19025_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram7_left.bind (run row19025Orientation.signs 6 0x87b3b352b2a3b3a772a3a853))).map Grid.toRows)
private def box19025_10_gram8_run0 : Option (Grid 12) := box19025_10_gram8_run0Rows.map Grid.ofRows
private theorem box19025_10_gram8_run0_eq : (box19025_10_gram7_left.bind (run row19025Orientation.signs 6 0x87b3b352b2a3b3a772a3a853)) = box19025_10_gram8_run0 := by decide +kernel

private theorem box19025_10_gram8_run : box19025_10_gram7_left.bind (run row19025Orientation.signs 6 0x87b3b352b2a3b3a772a3a853) = box19025_10_gram8_run0 :=
  box19025_10_gram8_run0_eq

private def box19025_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram8_run0 0 0 1 10 (148663833592060) false).map Grid.toRows)
private def box19025_10_gram8_left : Option (Grid 12) := box19025_10_gram8_leftRows.map Grid.ofRows
private theorem box19025_10_gram8_left_eq : splitChild? row19025Orientation.signs box19025_10_gram8_run0 0 0 1 10 (148663833592060) false = box19025_10_gram8_left := by decide +kernel

private def box19025_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram8_run0 0 0 1 10 (148663833592060) true).map Grid.toRows)
private def box19025_10_gram8_right : Option (Grid 12) := box19025_10_gram8_rightRows.map Grid.ofRows
private theorem box19025_10_gram8_right_eq : splitChild? row19025Orientation.signs box19025_10_gram8_run0 0 0 1 10 (148663833592060) true = box19025_10_gram8_right := by decide +kernel

private def box19025_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram8_left.bind (run row19025Orientation.signs 32 0x108381a28052a83282b686b58253653263a0321063b8a6b7b3a781a582a3b3526052ba21502186a021303210a6b7a8736052b2a1a051ba2150212130321021a5))).map Grid.toRows)
private def box19025_10_gram9_run0 : Option (Grid 12) := box19025_10_gram9_run0Rows.map Grid.ofRows
private theorem box19025_10_gram9_run0_eq : (box19025_10_gram8_left.bind (run row19025Orientation.signs 32 0x108381a28052a83282b686b58253653263a0321063b8a6b7b3a781a582a3b3526052ba21502186a021303210a6b7a8736052b2a1a051ba2150212130321021a5)) = box19025_10_gram9_run0 := by decide +kernel

private theorem box19025_10_gram9_run : box19025_10_gram8_left.bind (run row19025Orientation.signs 32 0x108381a28052a83282b686b58253653263a0321063b8a6b7b3a781a582a3b3526052ba21502186a021303210a6b7a8736052b2a1a051ba2150212130321021a5) = box19025_10_gram9_run0 :=
  box19025_10_gram9_run0_eq

def box19025_10_gram9 : Tree 12 := .close 32 0x108381a28052a83282b686b58253653263a0321063b8a6b7b3a781a582a3b3526052ba21502186a021303210a6b7a8736052b2a1a051ba2150212130321021a5
private theorem box19025_10_gram9_checked : box19025_10_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_10_gram9_run (by decide +kernel)

private def box19025_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram8_right.bind (run row19025Orientation.signs 32 0xa4966485a6b3a653865364535382637276328532653276b163b172b154a143a182a032a0a480a820b31063b8b3a782b686b5a2b561b5b1a5b265ba73a873b052653263b12130b31063b887b3b2a36172b352b0524351b03172a032a08670b3a761a7b0a7b1a5b2a371a370a354a1ba71a051a031))).map Grid.toRows)
private def box19025_10_gram10_run0 : Option (Grid 12) := box19025_10_gram10_run0Rows.map Grid.ofRows
private theorem box19025_10_gram10_run0_eq : (box19025_10_gram8_right.bind (run row19025Orientation.signs 32 0xa4966485a6b3a653865364535382637276328532653276b163b172b154a143a182a032a0a480a820b31063b8b3a782b686b5a2b561b5b1a5b265ba73a873b052653263b12130b31063b887b3b2a36172b352b0524351b03172a032a08670b3a761a7b0a7b1a5b2a371a370a354a1ba71a051a031)) = box19025_10_gram10_run0 := by decide +kernel

private def box19025_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram10_run0.bind (run row19025Orientation.signs 26 0xa4966485a6b3a653865364535382637276328532653276b163b172b154a143a182a032a0a480a820b31063b8b3a782b686b5a2b5))).map Grid.toRows)
private def box19025_10_gram10_run32 : Option (Grid 12) := box19025_10_gram10_run32Rows.map Grid.ofRows
private theorem box19025_10_gram10_run32_eq : (box19025_10_gram10_run0.bind (run row19025Orientation.signs 26 0xa4966485a6b3a653865364535382637276328532653276b163b172b154a143a182a032a0a480a820b31063b8b3a782b686b5a2b5)) = box19025_10_gram10_run32 := by decide +kernel

private theorem box19025_10_gram10_run : box19025_10_gram8_right.bind (run row19025Orientation.signs 58 0xa4966485a6b3a653865364535382637276328532653276b163b172b154a143a182a032a0a480a820b31063b8b3a782b686b5a2b561b5b1a5b265ba73a873b052653263b12130b31063b887b3b2a36172b352b0524351b03172a032a08670b3a761a7b0a7b1a5b2a371a370a354a1ba71a051a031) = box19025_10_gram10_run32 :=
  run_from_eq row19025Orientation.signs 32 26 0xa4966485a6b3a653865364535382637276328532653276b163b172b154a143a182a032a0a480a820b31063b8b3a782b686b5a2b561b5b1a5b265ba73a873b052653263b12130b31063b887b3b2a36172b352b0524351b03172a032a08670b3a761a7b0a7b1a5b2a371a370a354a1ba71a051a031 box19025_10_gram10_run0_eq (box19025_10_gram10_run32_eq)

def box19025_10_gram10 : Tree 12 := .close 58 0xa4966485a6b3a653865364535382637276328532653276b163b172b154a143a182a032a0a480a820b31063b8b3a782b686b5a2b561b5b1a5b265ba73a873b052653263b12130b31063b887b3b2a36172b352b0524351b03172a032a08670b3a761a7b0a7b1a5b2a371a370a354a1ba71a051a031
private theorem box19025_10_gram10_checked : box19025_10_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_10_gram10_run (by decide +kernel)

def box19025_10_gram8 : Tree 12 := .split 6 0x87b3b352b2a3b3a772a3a853 1 10 (148663833592060) box19025_10_gram9 box19025_10_gram10
private theorem box19025_10_gram8_checked : box19025_10_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box19025_10_gram8_run box19025_10_gram8_left_eq box19025_10_gram8_right_eq box19025_10_gram9_checked box19025_10_gram10_checked

private def box19025_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253))).map Grid.toRows)
private def box19025_10_gram11_run0 : Option (Grid 12) := box19025_10_gram11_run0Rows.map Grid.ofRows
private theorem box19025_10_gram11_run0_eq : (box19025_10_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253)) = box19025_10_gram11_run0 := by decide +kernel

private theorem box19025_10_gram11_run : box19025_10_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253) = box19025_10_gram11_run0 :=
  box19025_10_gram11_run0_eq

private def box19025_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram11_run0 0 0 1 10 (148663833592060) false).map Grid.toRows)
private def box19025_10_gram11_left : Option (Grid 12) := box19025_10_gram11_leftRows.map Grid.ofRows
private theorem box19025_10_gram11_left_eq : splitChild? row19025Orientation.signs box19025_10_gram11_run0 0 0 1 10 (148663833592060) false = box19025_10_gram11_left := by decide +kernel

private def box19025_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_10_gram11_run0 0 0 1 10 (148663833592060) true).map Grid.toRows)
private def box19025_10_gram11_right : Option (Grid 12) := box19025_10_gram11_rightRows.map Grid.ofRows
private theorem box19025_10_gram11_right_eq : splitChild? row19025Orientation.signs box19025_10_gram11_run0 0 0 1 10 (148663833592060) true = box19025_10_gram11_right := by decide +kernel

private def box19025_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram11_left.bind (run row19025Orientation.signs 19 0x8532321082b686a021303210a6b782a321a36052b2a1a051ba21502121303210b1a521a5a031))).map Grid.toRows)
private def box19025_10_gram12_run0 : Option (Grid 12) := box19025_10_gram12_run0Rows.map Grid.ofRows
private theorem box19025_10_gram12_run0_eq : (box19025_10_gram11_left.bind (run row19025Orientation.signs 19 0x8532321082b686a021303210a6b782a321a36052b2a1a051ba21502121303210b1a521a5a031)) = box19025_10_gram12_run0 := by decide +kernel

private theorem box19025_10_gram12_run : box19025_10_gram11_left.bind (run row19025Orientation.signs 19 0x8532321082b686a021303210a6b782a321a36052b2a1a051ba21502121303210b1a521a5a031) = box19025_10_gram12_run0 :=
  box19025_10_gram12_run0_eq

def box19025_10_gram12 : Tree 12 := .close 19 0x8532321082b686a021303210a6b782a321a36052b2a1a051ba21502121303210b1a521a5a031
private theorem box19025_10_gram12_checked : box19025_10_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_10_gram12_run (by decide +kernel)

private def box19025_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram11_right.bind (run row19025Orientation.signs 32 0x8052853250818031813082b681a586a363728052a832502163b882b686a372636372a83272b132a0a840213063b882b6a2538253215386a032a06052b251a0515021213072a682a372a3a253215332a0a6b7b3a7b3a5b1a5ba71a051))).map Grid.toRows)
private def box19025_10_gram13_run0 : Option (Grid 12) := box19025_10_gram13_run0Rows.map Grid.ofRows
private theorem box19025_10_gram13_run0_eq : (box19025_10_gram11_right.bind (run row19025Orientation.signs 32 0x8052853250818031813082b681a586a363728052a832502163b882b686a372636372a83272b132a0a840213063b882b6a2538253215386a032a06052b251a0515021213072a682a372a3a253215332a0a6b7b3a7b3a5b1a5ba71a051)) = box19025_10_gram13_run0 := by decide +kernel

private def box19025_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram13_run0.bind (run row19025Orientation.signs 14 0x8052853250818031813082b681a586a363728052a832502163b882b6))).map Grid.toRows)
private def box19025_10_gram13_run32 : Option (Grid 12) := box19025_10_gram13_run32Rows.map Grid.ofRows
private theorem box19025_10_gram13_run32_eq : (box19025_10_gram13_run0.bind (run row19025Orientation.signs 14 0x8052853250818031813082b681a586a363728052a832502163b882b6)) = box19025_10_gram13_run32 := by decide +kernel

private theorem box19025_10_gram13_run : box19025_10_gram11_right.bind (run row19025Orientation.signs 46 0x8052853250818031813082b681a586a363728052a832502163b882b686a372636372a83272b132a0a840213063b882b6a2538253215386a032a06052b251a0515021213072a682a372a3a253215332a0a6b7b3a7b3a5b1a5ba71a051) = box19025_10_gram13_run32 :=
  run_from_eq row19025Orientation.signs 32 14 0x8052853250818031813082b681a586a363728052a832502163b882b686a372636372a83272b132a0a840213063b882b6a2538253215386a032a06052b251a0515021213072a682a372a3a253215332a0a6b7b3a7b3a5b1a5ba71a051 box19025_10_gram13_run0_eq (box19025_10_gram13_run32_eq)

def box19025_10_gram13 : Tree 12 := .close 46 0x8052853250818031813082b681a586a363728052a832502163b882b686a372636372a83272b132a0a840213063b882b6a2538253215386a032a06052b251a0515021213072a682a372a3a253215332a0a6b7b3a7b3a5b1a5ba71a051
private theorem box19025_10_gram13_checked : box19025_10_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_10_gram13_run (by decide +kernel)

def box19025_10_gram11 : Tree 12 := .split 3 0xa853a873a253 1 10 (148663833592060) box19025_10_gram12 box19025_10_gram13
private theorem box19025_10_gram11_checked : box19025_10_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_10_gram11_run box19025_10_gram11_left_eq box19025_10_gram11_right_eq box19025_10_gram12_checked box19025_10_gram13_checked

def box19025_10_gram7 : Tree 12 := .split 1 0xa051 3 10 (-45260627759050) box19025_10_gram8 box19025_10_gram11
private theorem box19025_10_gram7_checked : box19025_10_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_10_gram7_run box19025_10_gram7_left_eq box19025_10_gram7_right_eq box19025_10_gram8_checked box19025_10_gram11_checked

private def box19025_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_10_gram6_right.bind (run row19025Orientation.signs 27 0xa06360a2a062a3616031613063b8a6b761b7b1a586a371a3a87363a260a276b1a03163b8a6b7b3a761a7a8b6a6b5b3a5ba71a351a051))).map Grid.toRows)
private def box19025_10_gram14_run0 : Option (Grid 12) := box19025_10_gram14_run0Rows.map Grid.ofRows
private theorem box19025_10_gram14_run0_eq : (box19025_10_gram6_right.bind (run row19025Orientation.signs 27 0xa06360a2a062a3616031613063b8a6b761b7b1a586a371a3a87363a260a276b1a03163b8a6b7b3a761a7a8b6a6b5b3a5ba71a351a051)) = box19025_10_gram14_run0 := by decide +kernel

private theorem box19025_10_gram14_run : box19025_10_gram6_right.bind (run row19025Orientation.signs 27 0xa06360a2a062a3616031613063b8a6b761b7b1a586a371a3a87363a260a276b1a03163b8a6b7b3a761a7a8b6a6b5b3a5ba71a351a051) = box19025_10_gram14_run0 :=
  box19025_10_gram14_run0_eq

def box19025_10_gram14 : Tree 12 := .close 27 0xa06360a2a062a3616031613063b8a6b761b7b1a586a371a3a87363a260a276b1a03163b8a6b7b3a761a7a8b6a6b5b3a5ba71a351a051
private theorem box19025_10_gram14_checked : box19025_10_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box19025_10_gram14_run (by decide +kernel)

def box19025_10_gram6 : Tree 12 := .split 1 0x63a7 1 10 (168393115099631) box19025_10_gram7 box19025_10_gram14
private theorem box19025_10_gram6_checked : box19025_10_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_10_gram6_run box19025_10_gram6_left_eq box19025_10_gram6_right_eq box19025_10_gram7_checked box19025_10_gram14_checked

def box19025_10_gram4 : Tree 12 := .split 2 0xba71a051 3 10 (-66115536653850) box19025_10_gram5 box19025_10_gram6
private theorem box19025_10_gram4_checked : box19025_10_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_10_gram4_run box19025_10_gram4_left_eq box19025_10_gram4_right_eq box19025_10_gram5_checked box19025_10_gram6_checked

def box19025_10_gram2 : Tree 12 := .split 14 0x3210a152605250218230213032102153213032102153213032102153 1 10 (128934552084489) box19025_10_gram3 box19025_10_gram4
private theorem box19025_10_gram2_checked : box19025_10_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_10_gram2_run box19025_10_gram2_left_eq box19025_10_gram2_right_eq box19025_10_gram3_checked box19025_10_gram4_checked

def box19025_10_gram0 : Tree 12 := .split 7 0x213032102153321065a221303210 3 10 (-107825354443449) box19025_10_gram1 box19025_10_gram2
private theorem box19025_10_gram0_checked : box19025_10_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_10_start = true :=
  Tree.checkToFrom_split_eq box19025_10_gram0_run box19025_10_gram0_left_eq box19025_10_gram0_right_eq box19025_10_gram1_checked box19025_10_gram2_checked

def box19025_10 : CoherenceTree 12 := .box box19025_10_gram0

theorem box19025_10_checked : box19025_10.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box19025_10_gram0)
    box19025_10_start_eq box19025_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
