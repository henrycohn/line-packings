module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box19025_12_start : Option (Grid 12) := box19025_12_startRows.map Grid.ofRows
private theorem box19025_12_start_eq : (some (angleStart row19025Pattern row19025Cuts (208221114021707, 208590549928640))) = box19025_12_start := by decide +kernel

private def box19025_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_start.bind (run row19025Orientation.signs 7 0x8153215365a287b1814021303210))).map Grid.toRows)
private def box19025_12_gram0_run0 : Option (Grid 12) := box19025_12_gram0_run0Rows.map Grid.ofRows
private theorem box19025_12_gram0_run0_eq : (box19025_12_start.bind (run row19025Orientation.signs 7 0x8153215365a287b1814021303210)) = box19025_12_gram0_run0 := by decide +kernel

private theorem box19025_12_gram0_run : box19025_12_start.bind (run row19025Orientation.signs 7 0x8153215365a287b1814021303210) = box19025_12_gram0_run0 :=
  box19025_12_gram0_run0_eq

private def box19025_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram0_run0 0 0 3 10 (-108547503791234) false).map Grid.toRows)
private def box19025_12_gram0_left : Option (Grid 12) := box19025_12_gram0_leftRows.map Grid.ofRows
private theorem box19025_12_gram0_left_eq : splitChild? row19025Orientation.signs box19025_12_gram0_run0 0 0 3 10 (-108547503791234) false = box19025_12_gram0_left := by decide +kernel

private def box19025_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram0_run0 0 0 3 10 (-108547503791234) true).map Grid.toRows)
private def box19025_12_gram0_right : Option (Grid 12) := box19025_12_gram0_rightRows.map Grid.ofRows
private theorem box19025_12_gram0_right_eq : splitChild? row19025Orientation.signs box19025_12_gram0_run0 0 0 3 10 (-108547503791234) true = box19025_12_gram0_right := by decide +kernel

private def box19025_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram0_left.bind (run row19025Orientation.signs 13 0x52b3b253b352b2313210b3a721a5a183a873ba53a85321303210))).map Grid.toRows)
private def box19025_12_gram1_run0 : Option (Grid 12) := box19025_12_gram1_run0Rows.map Grid.ofRows
private theorem box19025_12_gram1_run0_eq : (box19025_12_gram0_left.bind (run row19025Orientation.signs 13 0x52b3b253b352b2313210b3a721a5a183a873ba53a85321303210)) = box19025_12_gram1_run0 := by decide +kernel

private theorem box19025_12_gram1_run : box19025_12_gram0_left.bind (run row19025Orientation.signs 13 0x52b3b253b352b2313210b3a721a5a183a873ba53a85321303210) = box19025_12_gram1_run0 :=
  box19025_12_gram1_run0_eq

def box19025_12_gram1 : Tree 12 := .close 13 0x52b3b253b352b2313210b3a721a5a183a873ba53a85321303210
private theorem box19025_12_gram1_checked : box19025_12_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_12_gram1_run (by decide +kernel)

private def box19025_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram0_right.bind (run row19025Orientation.signs 19 0x6052321021535021823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19025_12_gram2_run0 : Option (Grid 12) := box19025_12_gram2_run0Rows.map Grid.ofRows
private theorem box19025_12_gram2_run0_eq : (box19025_12_gram0_right.bind (run row19025Orientation.signs 19 0x6052321021535021823021303210215321303210215321303210215321303210215321303210)) = box19025_12_gram2_run0 := by decide +kernel

private theorem box19025_12_gram2_run : box19025_12_gram0_right.bind (run row19025Orientation.signs 19 0x6052321021535021823021303210215321303210215321303210215321303210215321303210) = box19025_12_gram2_run0 :=
  box19025_12_gram2_run0_eq

private def box19025_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram2_run0 0 0 1 10 (129540102165241) false).map Grid.toRows)
private def box19025_12_gram2_left : Option (Grid 12) := box19025_12_gram2_leftRows.map Grid.ofRows
private theorem box19025_12_gram2_left_eq : splitChild? row19025Orientation.signs box19025_12_gram2_run0 0 0 1 10 (129540102165241) false = box19025_12_gram2_left := by decide +kernel

private def box19025_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram2_run0 0 0 1 10 (129540102165241) true).map Grid.toRows)
private def box19025_12_gram2_right : Option (Grid 12) := box19025_12_gram2_rightRows.map Grid.ofRows
private theorem box19025_12_gram2_right_eq : splitChild? row19025Orientation.signs box19025_12_gram2_run0 0 0 1 10 (129540102165241) true = box19025_12_gram2_right := by decide +kernel

private def box19025_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram2_left.bind (run row19025Orientation.signs 32 0x853282b686b582536532321063b8b3a7a32186a0213063203210a6b782a3a873a853b352a132b2a1a051ba21a321a02150212130a3b787b3b352a1323210a3b7b3a7b352b2a1a051ba21a32121303210a1526052b2a150212130321021a5))).map Grid.toRows)
private def box19025_12_gram3_run0 : Option (Grid 12) := box19025_12_gram3_run0Rows.map Grid.ofRows
private theorem box19025_12_gram3_run0_eq : (box19025_12_gram2_left.bind (run row19025Orientation.signs 32 0x853282b686b582536532321063b8b3a7a32186a0213063203210a6b782a3a873a853b352a132b2a1a051ba21a321a02150212130a3b787b3b352a1323210a3b7b3a7b352b2a1a051ba21a32121303210a1526052b2a150212130321021a5)) = box19025_12_gram3_run0 := by decide +kernel

private def box19025_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram3_run0.bind (run row19025Orientation.signs 15 0x853282b686b582536532321063b8b3a7a32186a0213063203210a6b782a3))).map Grid.toRows)
private def box19025_12_gram3_run32 : Option (Grid 12) := box19025_12_gram3_run32Rows.map Grid.ofRows
private theorem box19025_12_gram3_run32_eq : (box19025_12_gram3_run0.bind (run row19025Orientation.signs 15 0x853282b686b582536532321063b8b3a7a32186a0213063203210a6b782a3)) = box19025_12_gram3_run32 := by decide +kernel

private theorem box19025_12_gram3_run : box19025_12_gram2_left.bind (run row19025Orientation.signs 47 0x853282b686b582536532321063b8b3a7a32186a0213063203210a6b782a3a873a853b352a132b2a1a051ba21a321a02150212130a3b787b3b352a1323210a3b7b3a7b352b2a1a051ba21a32121303210a1526052b2a150212130321021a5) = box19025_12_gram3_run32 :=
  run_from_eq row19025Orientation.signs 32 15 0x853282b686b582536532321063b8b3a7a32186a0213063203210a6b782a3a873a853b352a132b2a1a051ba21a321a02150212130a3b787b3b352a1323210a3b7b3a7b352b2a1a051ba21a32121303210a1526052b2a150212130321021a5 box19025_12_gram3_run0_eq (box19025_12_gram3_run32_eq)

def box19025_12_gram3 : Tree 12 := .close 47 0x853282b686b582536532321063b8b3a7a32186a0213063203210a6b782a3a873a853b352a132b2a1a051ba21a321a02150212130a3b787b3b352a1323210a3b7b3a7b352b2a1a051ba21a32121303210a1526052b2a150212130321021a5
private theorem box19025_12_gram3_checked : box19025_12_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_12_gram3_run (by decide +kernel)

private def box19025_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram2_right.bind (run row19025Orientation.signs 1 0xba71))).map Grid.toRows)
private def box19025_12_gram4_run0 : Option (Grid 12) := box19025_12_gram4_run0Rows.map Grid.ofRows
private theorem box19025_12_gram4_run0_eq : (box19025_12_gram2_right.bind (run row19025Orientation.signs 1 0xba71)) = box19025_12_gram4_run0 := by decide +kernel

private theorem box19025_12_gram4_run : box19025_12_gram2_right.bind (run row19025Orientation.signs 1 0xba71) = box19025_12_gram4_run0 :=
  box19025_12_gram4_run0_eq

private def box19025_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram4_run0 0 0 3 10 (-67567832637846) false).map Grid.toRows)
private def box19025_12_gram4_left : Option (Grid 12) := box19025_12_gram4_leftRows.map Grid.ofRows
private theorem box19025_12_gram4_left_eq : splitChild? row19025Orientation.signs box19025_12_gram4_run0 0 0 3 10 (-67567832637846) false = box19025_12_gram4_left := by decide +kernel

private def box19025_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram4_run0 0 0 3 10 (-67567832637846) true).map Grid.toRows)
private def box19025_12_gram4_right : Option (Grid 12) := box19025_12_gram4_rightRows.map Grid.ofRows
private theorem box19025_12_gram4_right_eq : splitChild? row19025Orientation.signs box19025_12_gram4_run0 0 0 3 10 (-67567832637846) true = box19025_12_gram4_right := by decide +kernel

private def box19025_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram4_left.bind (run row19025Orientation.signs 32 0x32b8b3a7b2a782b6a2b572a3ba738673a273b263a3726372ba3272b121b082a072a0b310321063b8a8b7a3b7b3a7a2b532b5b1a521a587b370a3a1837183ba73a073b253b05270b1a03121b08670b310b210321081a521a587b381a370a3a1837183a873b352b052a051b031a03181a587b3b2a381a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031))).map Grid.toRows)
private def box19025_12_gram5_run0 : Option (Grid 12) := box19025_12_gram5_run0Rows.map Grid.ofRows
private theorem box19025_12_gram5_run0_eq : (box19025_12_gram4_left.bind (run row19025Orientation.signs 32 0x32b8b3a7b2a782b6a2b572a3ba738673a273b263a3726372ba3272b121b082a072a0b310321063b8a8b7a3b7b3a7a2b532b5b1a521a587b370a3a1837183ba73a073b253b05270b1a03121b08670b310b210321081a521a587b381a370a3a1837183a873b352b052a051b031a03181a587b3b2a381a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031)) = box19025_12_gram5_run0 := by decide +kernel

private def box19025_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram5_run0.bind (run row19025Orientation.signs 32 0x32b8b3a7b2a782b6a2b572a3ba738673a273b263a3726372ba3272b121b082a072a0b310321063b8a8b7a3b7b3a7a2b532b5b1a521a587b370a3a1837183ba73a073b253b05270b1a03121b08670))).map Grid.toRows)
private def box19025_12_gram5_run32 : Option (Grid 12) := box19025_12_gram5_run32Rows.map Grid.ofRows
private theorem box19025_12_gram5_run32_eq : (box19025_12_gram5_run0.bind (run row19025Orientation.signs 32 0x32b8b3a7b2a782b6a2b572a3ba738673a273b263a3726372ba3272b121b082a072a0b310321063b8a8b7a3b7b3a7a2b532b5b1a521a587b370a3a1837183ba73a073b253b05270b1a03121b08670)) = box19025_12_gram5_run32 := by decide +kernel

private def box19025_12_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram5_run32.bind (run row19025Orientation.signs 7 0x32b8b3a7b2a782b6a2b572a3ba73))).map Grid.toRows)
private def box19025_12_gram5_run64 : Option (Grid 12) := box19025_12_gram5_run64Rows.map Grid.ofRows
private theorem box19025_12_gram5_run64_eq : (box19025_12_gram5_run32.bind (run row19025Orientation.signs 7 0x32b8b3a7b2a782b6a2b572a3ba73)) = box19025_12_gram5_run64 := by decide +kernel

private theorem box19025_12_gram5_run : box19025_12_gram4_left.bind (run row19025Orientation.signs 71 0x32b8b3a7b2a782b6a2b572a3ba738673a273b263a3726372ba3272b121b082a072a0b310321063b8a8b7a3b7b3a7a2b532b5b1a521a587b370a3a1837183ba73a073b253b05270b1a03121b08670b310b210321081a521a587b381a370a3a1837183a873b352b052a051b031a03181a587b3b2a381a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031) = box19025_12_gram5_run64 :=
  run_from_eq row19025Orientation.signs 32 39 0x32b8b3a7b2a782b6a2b572a3ba738673a273b263a3726372ba3272b121b082a072a0b310321063b8a8b7a3b7b3a7a2b532b5b1a521a587b370a3a1837183ba73a073b253b05270b1a03121b08670b310b210321081a521a587b381a370a3a1837183a873b352b052a051b031a03181a587b3b2a381a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031 box19025_12_gram5_run0_eq (run_from_eq row19025Orientation.signs 32 7 0x32b8b3a7b2a782b6a2b572a3ba738673a273b263a3726372ba3272b121b082a072a0b310321063b8a8b7a3b7b3a7a2b532b5b1a521a587b370a3a1837183ba73a073b253b05270b1a03121b08670 box19025_12_gram5_run32_eq (box19025_12_gram5_run64_eq))

def box19025_12_gram5 : Tree 12 := .close 71 0x32b8b3a7b2a782b6a2b572a3ba738673a273b263a3726372ba3272b121b082a072a0b310321063b8a8b7a3b7b3a7a2b532b5b1a521a587b370a3a1837183ba73a073b253b05270b1a03121b08670b310b210321081a521a587b381a370a3a1837183a873b352b052a051b031a03181a587b3b2a381a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031
private theorem box19025_12_gram5_checked : box19025_12_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_12_gram5_run (by decide +kernel)

private def box19025_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram4_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_12_gram6_run0 : Option (Grid 12) := box19025_12_gram6_run0Rows.map Grid.ofRows
private theorem box19025_12_gram6_run0_eq : (box19025_12_gram4_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_12_gram6_run0 := by decide +kernel

private theorem box19025_12_gram6_run : box19025_12_gram4_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_12_gram6_run0 :=
  box19025_12_gram6_run0_eq

private def box19025_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram6_run0 0 0 1 10 (169065326046940) false).map Grid.toRows)
private def box19025_12_gram6_left : Option (Grid 12) := box19025_12_gram6_leftRows.map Grid.ofRows
private theorem box19025_12_gram6_left_eq : splitChild? row19025Orientation.signs box19025_12_gram6_run0 0 0 1 10 (169065326046940) false = box19025_12_gram6_left := by decide +kernel

private def box19025_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram6_run0 0 0 1 10 (169065326046940) true).map Grid.toRows)
private def box19025_12_gram6_right : Option (Grid 12) := box19025_12_gram6_rightRows.map Grid.ofRows
private theorem box19025_12_gram6_right_eq : splitChild? row19025Orientation.signs box19025_12_gram6_run0 0 0 1 10 (169065326046940) true = box19025_12_gram6_right := by decide +kernel

private theorem box19025_12_gram7_run : box19025_12_gram6_left.bind (run row19025Orientation.signs 0 0x0) = box19025_12_gram6_left :=
  run_from_zero row19025Orientation.signs 0 box19025_12_gram6_left

private def box19025_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram6_left 0 0 3 10 (-47077997061152) false).map Grid.toRows)
private def box19025_12_gram7_left : Option (Grid 12) := box19025_12_gram7_leftRows.map Grid.ofRows
private theorem box19025_12_gram7_left_eq : splitChild? row19025Orientation.signs box19025_12_gram6_left 0 0 3 10 (-47077997061152) false = box19025_12_gram7_left := by decide +kernel

private def box19025_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram6_left 0 0 3 10 (-47077997061152) true).map Grid.toRows)
private def box19025_12_gram7_right : Option (Grid 12) := box19025_12_gram7_rightRows.map Grid.ofRows
private theorem box19025_12_gram7_right_eq : splitChild? row19025Orientation.signs box19025_12_gram6_left 0 0 3 10 (-47077997061152) true = box19025_12_gram7_right := by decide +kernel

private def box19025_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram7_left.bind (run row19025Orientation.signs 5 0xa87387b3b3a765a3a853))).map Grid.toRows)
private def box19025_12_gram8_run0 : Option (Grid 12) := box19025_12_gram8_run0Rows.map Grid.ofRows
private theorem box19025_12_gram8_run0_eq : (box19025_12_gram7_left.bind (run row19025Orientation.signs 5 0xa87387b3b3a765a3a853)) = box19025_12_gram8_run0 := by decide +kernel

private theorem box19025_12_gram8_run : box19025_12_gram7_left.bind (run row19025Orientation.signs 5 0xa87387b3b3a765a3a853) = box19025_12_gram8_run0 :=
  box19025_12_gram8_run0_eq

private def box19025_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram8_run0 0 0 1 10 (149302714106090) false).map Grid.toRows)
private def box19025_12_gram8_left : Option (Grid 12) := box19025_12_gram8_leftRows.map Grid.ofRows
private theorem box19025_12_gram8_left_eq : splitChild? row19025Orientation.signs box19025_12_gram8_run0 0 0 1 10 (149302714106090) false = box19025_12_gram8_left := by decide +kernel

private def box19025_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram8_run0 0 0 1 10 (149302714106090) true).map Grid.toRows)
private def box19025_12_gram8_right : Option (Grid 12) := box19025_12_gram8_rightRows.map Grid.ofRows
private theorem box19025_12_gram8_right_eq : splitChild? row19025Orientation.signs box19025_12_gram8_run0 0 0 1 10 (149302714106090) true = box19025_12_gram8_right := by decide +kernel

private def box19025_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram8_left.bind (run row19025Orientation.signs 32 0x852082b6867382536372805276b172b163b882b686b5b1a5b26587b372a3726361526532321063b8b35286a0a6b7b3a7b2a382a36052a051ba21502121303210b1a52130321021a5))).map Grid.toRows)
private def box19025_12_gram9_run0 : Option (Grid 12) := box19025_12_gram9_run0Rows.map Grid.ofRows
private theorem box19025_12_gram9_run0_eq : (box19025_12_gram8_left.bind (run row19025Orientation.signs 32 0x852082b6867382536372805276b172b163b882b686b5b1a5b26587b372a3726361526532321063b8b35286a0a6b7b3a7b2a382a36052a051ba21502121303210b1a52130321021a5)) = box19025_12_gram9_run0 := by decide +kernel

private def box19025_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram9_run0.bind (run row19025Orientation.signs 4 0x852082b686738253))).map Grid.toRows)
private def box19025_12_gram9_run32 : Option (Grid 12) := box19025_12_gram9_run32Rows.map Grid.ofRows
private theorem box19025_12_gram9_run32_eq : (box19025_12_gram9_run0.bind (run row19025Orientation.signs 4 0x852082b686738253)) = box19025_12_gram9_run32 := by decide +kernel

private theorem box19025_12_gram9_run : box19025_12_gram8_left.bind (run row19025Orientation.signs 36 0x852082b6867382536372805276b172b163b882b686b5b1a5b26587b372a3726361526532321063b8b35286a0a6b7b3a7b2a382a36052a051ba21502121303210b1a52130321021a5) = box19025_12_gram9_run32 :=
  run_from_eq row19025Orientation.signs 32 4 0x852082b6867382536372805276b172b163b882b686b5b1a5b26587b372a3726361526532321063b8b35286a0a6b7b3a7b2a382a36052a051ba21502121303210b1a52130321021a5 box19025_12_gram9_run0_eq (box19025_12_gram9_run32_eq)

def box19025_12_gram9 : Tree 12 := .close 36 0x852082b6867382536372805276b172b163b882b686b5b1a5b26587b372a3726361526532321063b8b35286a0a6b7b3a7b2a382a36052a051ba21502121303210b1a52130321021a5
private theorem box19025_12_gram9_checked : box19025_12_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_12_gram9_run (by decide +kernel)

private def box19025_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram8_right.bind (run row19025Orientation.signs 32 0x321032b8b3a7b2a782b62176a2b5ba7386736372617272b1b2712130b31063b872b882b687b3b2a372a32153b062b3526071b03186a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031))).map Grid.toRows)
private def box19025_12_gram10_run0 : Option (Grid 12) := box19025_12_gram10_run0Rows.map Grid.ofRows
private theorem box19025_12_gram10_run0_eq : (box19025_12_gram8_right.bind (run row19025Orientation.signs 32 0x321032b8b3a7b2a782b62176a2b5ba7386736372617272b1b2712130b31063b872b882b687b3b2a372a32153b062b3526071b03186a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031)) = box19025_12_gram10_run0 := by decide +kernel

private def box19025_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram10_run0.bind (run row19025Orientation.signs 12 0x321032b8b3a7b2a782b62176a2b5ba7386736372617272b1))).map Grid.toRows)
private def box19025_12_gram10_run32 : Option (Grid 12) := box19025_12_gram10_run32Rows.map Grid.ofRows
private theorem box19025_12_gram10_run32_eq : (box19025_12_gram10_run0.bind (run row19025Orientation.signs 12 0x321032b8b3a7b2a782b62176a2b5ba7386736372617272b1)) = box19025_12_gram10_run32 := by decide +kernel

private theorem box19025_12_gram10_run : box19025_12_gram8_right.bind (run row19025Orientation.signs 44 0x321032b8b3a7b2a782b62176a2b5ba7386736372617272b1b2712130b31063b872b882b687b3b2a372a32153b062b3526071b03186a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031) = box19025_12_gram10_run32 :=
  run_from_eq row19025Orientation.signs 32 12 0x321032b8b3a7b2a782b62176a2b5ba7386736372617272b1b2712130b31063b872b882b687b3b2a372a32153b062b3526071b03186a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031 box19025_12_gram10_run0_eq (box19025_12_gram10_run32_eq)

def box19025_12_gram10 : Tree 12 := .close 44 0x321032b8b3a7b2a782b62176a2b5ba7386736372617272b1b2712130b31063b872b882b687b3b2a372a32153b062b3526071b03186a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031
private theorem box19025_12_gram10_checked : box19025_12_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_12_gram10_run (by decide +kernel)

def box19025_12_gram8 : Tree 12 := .split 5 0xa87387b3b3a765a3a853 1 10 (149302714106090) box19025_12_gram9 box19025_12_gram10
private theorem box19025_12_gram8_checked : box19025_12_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box19025_12_gram8_run box19025_12_gram8_left_eq box19025_12_gram8_right_eq box19025_12_gram9_checked box19025_12_gram10_checked

private def box19025_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram7_right.bind (run row19025Orientation.signs 4 0x65a3a853a873a253))).map Grid.toRows)
private def box19025_12_gram11_run0 : Option (Grid 12) := box19025_12_gram11_run0Rows.map Grid.ofRows
private theorem box19025_12_gram11_run0_eq : (box19025_12_gram7_right.bind (run row19025Orientation.signs 4 0x65a3a853a873a253)) = box19025_12_gram11_run0 := by decide +kernel

private theorem box19025_12_gram11_run : box19025_12_gram7_right.bind (run row19025Orientation.signs 4 0x65a3a853a873a253) = box19025_12_gram11_run0 :=
  box19025_12_gram11_run0_eq

private def box19025_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram11_run0 0 0 1 10 (149302714106090) false).map Grid.toRows)
private def box19025_12_gram11_left : Option (Grid 12) := box19025_12_gram11_leftRows.map Grid.ofRows
private theorem box19025_12_gram11_left_eq : splitChild? row19025Orientation.signs box19025_12_gram11_run0 0 0 1 10 (149302714106090) false = box19025_12_gram11_left := by decide +kernel

private def box19025_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_12_gram11_run0 0 0 1 10 (149302714106090) true).map Grid.toRows)
private def box19025_12_gram11_right : Option (Grid 12) := box19025_12_gram11_rightRows.map Grid.ofRows
private theorem box19025_12_gram11_right_eq : splitChild? row19025Orientation.signs box19025_12_gram11_run0 0 0 1 10 (149302714106090) true = box19025_12_gram11_right := by decide +kernel

private def box19025_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram11_left.bind (run row19025Orientation.signs 32 0x1083805281328231813082b681a586a381a263728052a83272b1321063b8a6b7b3a782b672a6b1a521a5a2538253b352ba21502186a021303210a6b721a582a3a2536052b2a1a051ba2150212130321021a572a3a253a0312130321021a5b2a1a051))).map Grid.toRows)
private def box19025_12_gram12_run0 : Option (Grid 12) := box19025_12_gram12_run0Rows.map Grid.ofRows
private theorem box19025_12_gram12_run0_eq : (box19025_12_gram11_left.bind (run row19025Orientation.signs 32 0x1083805281328231813082b681a586a381a263728052a83272b1321063b8a6b7b3a782b672a6b1a521a5a2538253b352ba21502186a021303210a6b721a582a3a2536052b2a1a051ba2150212130321021a572a3a253a0312130321021a5b2a1a051)) = box19025_12_gram12_run0 := by decide +kernel

private def box19025_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram12_run0.bind (run row19025Orientation.signs 17 0x1083805281328231813082b681a586a381a263728052a83272b1321063b8a6b7b3a7))).map Grid.toRows)
private def box19025_12_gram12_run32 : Option (Grid 12) := box19025_12_gram12_run32Rows.map Grid.ofRows
private theorem box19025_12_gram12_run32_eq : (box19025_12_gram12_run0.bind (run row19025Orientation.signs 17 0x1083805281328231813082b681a586a381a263728052a83272b1321063b8a6b7b3a7)) = box19025_12_gram12_run32 := by decide +kernel

private theorem box19025_12_gram12_run : box19025_12_gram11_left.bind (run row19025Orientation.signs 49 0x1083805281328231813082b681a586a381a263728052a83272b1321063b8a6b7b3a782b672a6b1a521a5a2538253b352ba21502186a021303210a6b721a582a3a2536052b2a1a051ba2150212130321021a572a3a253a0312130321021a5b2a1a051) = box19025_12_gram12_run32 :=
  run_from_eq row19025Orientation.signs 32 17 0x1083805281328231813082b681a586a381a263728052a83272b1321063b8a6b7b3a782b672a6b1a521a5a2538253b352ba21502186a021303210a6b721a582a3a2536052b2a1a051ba2150212130321021a572a3a253a0312130321021a5b2a1a051 box19025_12_gram12_run0_eq (box19025_12_gram12_run32_eq)

def box19025_12_gram12 : Tree 12 := .close 49 0x1083805281328231813082b681a586a381a263728052a83272b1321063b8a6b7b3a782b672a6b1a521a5a2538253b352ba21502186a021303210a6b721a582a3a2536052b2a1a051ba2150212130321021a572a3a253a0312130321021a5b2a1a051
private theorem box19025_12_gram12_checked : box19025_12_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_12_gram12_run (by decide +kernel)

private def box19025_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram11_right.bind (run row19025Orientation.signs 32 0x108381a28052a83282b686a382536372a83276b172b163b8a6b782b686a3726321536372617276b132a0213063b886a3a2536372617272b1b251a051502132a0213063b872a672a3a253215386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031))).map Grid.toRows)
private def box19025_12_gram13_run0 : Option (Grid 12) := box19025_12_gram13_run0Rows.map Grid.ofRows
private theorem box19025_12_gram13_run0_eq : (box19025_12_gram11_right.bind (run row19025Orientation.signs 32 0x108381a28052a83282b686a382536372a83276b172b163b8a6b782b686a3726321536372617276b132a0213063b886a3a2536372617272b1b251a051502132a0213063b872a672a3a253215386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031)) = box19025_12_gram13_run0 := by decide +kernel

private def box19025_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram13_run0.bind (run row19025Orientation.signs 19 0x108381a28052a83282b686a382536372a83276b172b163b8a6b782b686a37263215363726172))).map Grid.toRows)
private def box19025_12_gram13_run32 : Option (Grid 12) := box19025_12_gram13_run32Rows.map Grid.ofRows
private theorem box19025_12_gram13_run32_eq : (box19025_12_gram13_run0.bind (run row19025Orientation.signs 19 0x108381a28052a83282b686a382536372a83276b172b163b8a6b782b686a37263215363726172)) = box19025_12_gram13_run32 := by decide +kernel

private theorem box19025_12_gram13_run : box19025_12_gram11_right.bind (run row19025Orientation.signs 51 0x108381a28052a83282b686a382536372a83276b172b163b8a6b782b686a3726321536372617276b132a0213063b886a3a2536372617272b1b251a051502132a0213063b872a672a3a253215386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031) = box19025_12_gram13_run32 :=
  run_from_eq row19025Orientation.signs 32 19 0x108381a28052a83282b686a382536372a83276b172b163b8a6b782b686a3726321536372617276b132a0213063b886a3a2536372617272b1b251a051502132a0213063b872a672a3a253215386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031 box19025_12_gram13_run0_eq (box19025_12_gram13_run32_eq)

def box19025_12_gram13 : Tree 12 := .close 51 0x108381a28052a83282b686a382536372a83276b172b163b8a6b782b686a3726321536372617276b132a0213063b886a3a2536372617272b1b251a051502132a0213063b872a672a3a253215386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031
private theorem box19025_12_gram13_checked : box19025_12_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_12_gram13_run (by decide +kernel)

def box19025_12_gram11 : Tree 12 := .split 4 0x65a3a853a873a253 1 10 (149302714106090) box19025_12_gram12 box19025_12_gram13
private theorem box19025_12_gram11_checked : box19025_12_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_12_gram11_run box19025_12_gram11_left_eq box19025_12_gram11_right_eq box19025_12_gram12_checked box19025_12_gram13_checked

def box19025_12_gram7 : Tree 12 := .split 0 0x0 3 10 (-47077997061152) box19025_12_gram8 box19025_12_gram11
private theorem box19025_12_gram7_checked : box19025_12_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_12_gram7_run box19025_12_gram7_left_eq box19025_12_gram7_right_eq box19025_12_gram8_checked box19025_12_gram11_checked

private def box19025_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_12_gram6_right.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_12_gram14_run0 : Option (Grid 12) := box19025_12_gram14_run0Rows.map Grid.ofRows
private theorem box19025_12_gram14_run0_eq : (box19025_12_gram6_right.bind (run row19025Orientation.signs 1 0xa031)) = box19025_12_gram14_run0 := by decide +kernel

private theorem box19025_12_gram14_run : box19025_12_gram6_right.bind (run row19025Orientation.signs 1 0xa031) = box19025_12_gram14_run0 :=
  box19025_12_gram14_run0_eq

def box19025_12_gram14 : Tree 12 := .close 1 0xa031
private theorem box19025_12_gram14_checked : box19025_12_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box19025_12_gram14_run (by decide +kernel)

def box19025_12_gram6 : Tree 12 := .split 1 0x63a7 1 10 (169065326046940) box19025_12_gram7 box19025_12_gram14
private theorem box19025_12_gram6_checked : box19025_12_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_12_gram6_run box19025_12_gram6_left_eq box19025_12_gram6_right_eq box19025_12_gram7_checked box19025_12_gram14_checked

def box19025_12_gram4 : Tree 12 := .split 1 0xba71 3 10 (-67567832637846) box19025_12_gram5 box19025_12_gram6
private theorem box19025_12_gram4_checked : box19025_12_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_12_gram4_run box19025_12_gram4_left_eq box19025_12_gram4_right_eq box19025_12_gram5_checked box19025_12_gram6_checked

def box19025_12_gram2 : Tree 12 := .split 19 0x6052321021535021823021303210215321303210215321303210215321303210215321303210 1 10 (129540102165241) box19025_12_gram3 box19025_12_gram4
private theorem box19025_12_gram2_checked : box19025_12_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_12_gram2_run box19025_12_gram2_left_eq box19025_12_gram2_right_eq box19025_12_gram3_checked box19025_12_gram4_checked

def box19025_12_gram0 : Tree 12 := .split 7 0x8153215365a287b1814021303210 3 10 (-108547503791234) box19025_12_gram1 box19025_12_gram2
private theorem box19025_12_gram0_checked : box19025_12_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_12_start = true :=
  Tree.checkToFrom_split_eq box19025_12_gram0_run box19025_12_gram0_left_eq box19025_12_gram0_right_eq box19025_12_gram1_checked box19025_12_gram2_checked

def box19025_12 : CoherenceTree 12 := .box box19025_12_gram0

theorem box19025_12_checked : box19025_12.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box19025_12_gram0)
    box19025_12_start_eq box19025_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
