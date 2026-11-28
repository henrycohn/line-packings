module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box19025_11_start : Option (Grid 12) := box19025_11_startRows.map Grid.ofRows
private theorem box19025_11_start_eq : (some (angleStart row19025Pattern row19025Cuts (207851678114774, 208221114021707))) = box19025_11_start := by decide +kernel

private def box19025_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_start.bind (run row19025Orientation.signs 10 0x2153213032102153213032102153321021303210))).map Grid.toRows)
private def box19025_11_gram0_run0 : Option (Grid 12) := box19025_11_gram0_run0Rows.map Grid.ofRows
private theorem box19025_11_gram0_run0_eq : (box19025_11_start.bind (run row19025Orientation.signs 10 0x2153213032102153213032102153321021303210)) = box19025_11_gram0_run0 := by decide +kernel

private theorem box19025_11_gram0_run : box19025_11_start.bind (run row19025Orientation.signs 10 0x2153213032102153213032102153321021303210) = box19025_11_gram0_run0 :=
  box19025_11_gram0_run0_eq

private def box19025_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram0_run0 0 0 3 10 (-108186531048664) false).map Grid.toRows)
private def box19025_11_gram0_left : Option (Grid 12) := box19025_11_gram0_leftRows.map Grid.ofRows
private theorem box19025_11_gram0_left_eq : splitChild? row19025Orientation.signs box19025_11_gram0_run0 0 0 3 10 (-108186531048664) false = box19025_11_gram0_left := by decide +kernel

private def box19025_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram0_run0 0 0 3 10 (-108186531048664) true).map Grid.toRows)
private def box19025_11_gram0_right : Option (Grid 12) := box19025_11_gram0_rightRows.map Grid.ofRows
private theorem box19025_11_gram0_right_eq : splitChild? row19025Orientation.signs box19025_11_gram0_run0 0 0 3 10 (-108186531048664) true = box19025_11_gram0_right := by decide +kernel

private def box19025_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132))).map Grid.toRows)
private def box19025_11_gram1_run0 : Option (Grid 12) := box19025_11_gram1_run0Rows.map Grid.ofRows
private theorem box19025_11_gram1_run0_eq : (box19025_11_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132)) = box19025_11_gram1_run0 := by decide +kernel

private theorem box19025_11_gram1_run : box19025_11_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132) = box19025_11_gram1_run0 :=
  box19025_11_gram1_run0_eq

def box19025_11_gram1 : Tree 12 := .close 9 0x52b3b253b352b2313210b3a721a5ba53a132
private theorem box19025_11_gram1_checked : box19025_11_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_11_gram1_run (by decide +kernel)

private def box19025_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram0_right.bind (run row19025Orientation.signs 19 0x6052321021535021823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19025_11_gram2_run0 : Option (Grid 12) := box19025_11_gram2_run0Rows.map Grid.ofRows
private theorem box19025_11_gram2_run0_eq : (box19025_11_gram0_right.bind (run row19025Orientation.signs 19 0x6052321021535021823021303210215321303210215321303210215321303210215321303210)) = box19025_11_gram2_run0 := by decide +kernel

private theorem box19025_11_gram2_run : box19025_11_gram0_right.bind (run row19025Orientation.signs 19 0x6052321021535021823021303210215321303210215321303210215321303210215321303210) = box19025_11_gram2_run0 :=
  box19025_11_gram2_run0_eq

private def box19025_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram2_run0 0 0 1 10 (129237630181412) false).map Grid.toRows)
private def box19025_11_gram2_left : Option (Grid 12) := box19025_11_gram2_leftRows.map Grid.ofRows
private theorem box19025_11_gram2_left_eq : splitChild? row19025Orientation.signs box19025_11_gram2_run0 0 0 1 10 (129237630181412) false = box19025_11_gram2_left := by decide +kernel

private def box19025_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram2_run0 0 0 1 10 (129237630181412) true).map Grid.toRows)
private def box19025_11_gram2_right : Option (Grid 12) := box19025_11_gram2_rightRows.map Grid.ofRows
private theorem box19025_11_gram2_right_eq : splitChild? row19025Orientation.signs box19025_11_gram2_run0 0 0 1 10 (129237630181412) true = box19025_11_gram2_right := by decide +kernel

private def box19025_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram2_left.bind (run row19025Orientation.signs 32 0x8532321082b686b5653221306320321063b886a021303210a6b7b3a7a873a853a051ba21a321a0215021a3b787b38253b352a132b2a1a051ba2121303210a3b7b3a7b352a1526052b2a1ba21a321502182302130321021a5b2a1))).map Grid.toRows)
private def box19025_11_gram3_run0 : Option (Grid 12) := box19025_11_gram3_run0Rows.map Grid.ofRows
private theorem box19025_11_gram3_run0_eq : (box19025_11_gram2_left.bind (run row19025Orientation.signs 32 0x8532321082b686b5653221306320321063b886a021303210a6b7b3a7a873a853a051ba21a321a0215021a3b787b38253b352a132b2a1a051ba2121303210a3b7b3a7b352a1526052b2a1ba21a321502182302130321021a5b2a1)) = box19025_11_gram3_run0 := by decide +kernel

private def box19025_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram3_run0.bind (run row19025Orientation.signs 13 0x8532321082b686b5653221306320321063b886a021303210a6b7))).map Grid.toRows)
private def box19025_11_gram3_run32 : Option (Grid 12) := box19025_11_gram3_run32Rows.map Grid.ofRows
private theorem box19025_11_gram3_run32_eq : (box19025_11_gram3_run0.bind (run row19025Orientation.signs 13 0x8532321082b686b5653221306320321063b886a021303210a6b7)) = box19025_11_gram3_run32 := by decide +kernel

private theorem box19025_11_gram3_run : box19025_11_gram2_left.bind (run row19025Orientation.signs 45 0x8532321082b686b5653221306320321063b886a021303210a6b7b3a7a873a853a051ba21a321a0215021a3b787b38253b352a132b2a1a051ba2121303210a3b7b3a7b352a1526052b2a1ba21a321502182302130321021a5b2a1) = box19025_11_gram3_run32 :=
  run_from_eq row19025Orientation.signs 32 13 0x8532321082b686b5653221306320321063b886a021303210a6b7b3a7a873a853a051ba21a321a0215021a3b787b38253b352a132b2a1a051ba2121303210a3b7b3a7b352a1526052b2a1ba21a321502182302130321021a5b2a1 box19025_11_gram3_run0_eq (box19025_11_gram3_run32_eq)

def box19025_11_gram3 : Tree 12 := .close 45 0x8532321082b686b5653221306320321063b886a021303210a6b7b3a7a873a853a051ba21a321a0215021a3b787b38253b352a132b2a1a051ba2121303210a3b7b3a7b352a1526052b2a1ba21a321502182302130321021a5b2a1
private theorem box19025_11_gram3_checked : box19025_11_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_11_gram3_run (by decide +kernel)

private def box19025_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram2_right.bind (run row19025Orientation.signs 1 0xba71))).map Grid.toRows)
private def box19025_11_gram4_run0 : Option (Grid 12) := box19025_11_gram4_run0Rows.map Grid.ofRows
private theorem box19025_11_gram4_run0_eq : (box19025_11_gram2_right.bind (run row19025Orientation.signs 1 0xba71)) = box19025_11_gram4_run0 := by decide +kernel

private theorem box19025_11_gram4_run : box19025_11_gram2_right.bind (run row19025Orientation.signs 1 0xba71) = box19025_11_gram4_run0 :=
  box19025_11_gram4_run0_eq

private def box19025_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram4_run0 0 0 3 10 (-66841250726881) false).map Grid.toRows)
private def box19025_11_gram4_left : Option (Grid 12) := box19025_11_gram4_leftRows.map Grid.ofRows
private theorem box19025_11_gram4_left_eq : splitChild? row19025Orientation.signs box19025_11_gram4_run0 0 0 3 10 (-66841250726881) false = box19025_11_gram4_left := by decide +kernel

private def box19025_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram4_run0 0 0 3 10 (-66841250726881) true).map Grid.toRows)
private def box19025_11_gram4_right : Option (Grid 12) := box19025_11_gram4_rightRows.map Grid.ofRows
private theorem box19025_11_gram4_right_eq : splitChild? row19025Orientation.signs box19025_11_gram4_run0 0 0 3 10 (-66841250726881) true = box19025_11_gram4_right := by decide +kernel

private def box19025_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram4_left.bind (run row19025Orientation.signs 32 0x20a8a8b782b6a2b5b2a3ba738673a273a073a372637272b170b1a051ba21502172a02130b310321063b8a2b532b570a3a1837183ba73a073b253b05270b1b031a03121b08670b310b210b3a7b1a581a587b381a370a3a1837183ba73a873b352b05270b1a051b031a031b1a581a587b3b2a3a183a873b352b05287b1b231b3a7b1a581a5a873a853a132))).map Grid.toRows)
private def box19025_11_gram5_run0 : Option (Grid 12) := box19025_11_gram5_run0Rows.map Grid.ofRows
private theorem box19025_11_gram5_run0_eq : (box19025_11_gram4_left.bind (run row19025Orientation.signs 32 0x20a8a8b782b6a2b5b2a3ba738673a273a073a372637272b170b1a051ba21502172a02130b310321063b8a2b532b570a3a1837183ba73a073b253b05270b1b031a03121b08670b310b210b3a7b1a581a587b381a370a3a1837183ba73a873b352b05270b1a051b031a031b1a581a587b3b2a3a183a873b352b05287b1b231b3a7b1a581a5a873a853a132)) = box19025_11_gram5_run0 := by decide +kernel

private def box19025_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram5_run0.bind (run row19025Orientation.signs 32 0x20a8a8b782b6a2b5b2a3ba738673a273a073a372637272b170b1a051ba21502172a02130b310321063b8a2b532b570a3a1837183ba73a073b253b05270b1b031a03121b08670b310b210))).map Grid.toRows)
private def box19025_11_gram5_run32 : Option (Grid 12) := box19025_11_gram5_run32Rows.map Grid.ofRows
private theorem box19025_11_gram5_run32_eq : (box19025_11_gram5_run0.bind (run row19025Orientation.signs 32 0x20a8a8b782b6a2b5b2a3ba738673a273a073a372637272b170b1a051ba21502172a02130b310321063b8a2b532b570a3a1837183ba73a073b253b05270b1b031a03121b08670b310b210)) = box19025_11_gram5_run32 := by decide +kernel

private def box19025_11_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram5_run32.bind (run row19025Orientation.signs 5 0x20a8a8b782b6a2b5b2a3))).map Grid.toRows)
private def box19025_11_gram5_run64 : Option (Grid 12) := box19025_11_gram5_run64Rows.map Grid.ofRows
private theorem box19025_11_gram5_run64_eq : (box19025_11_gram5_run32.bind (run row19025Orientation.signs 5 0x20a8a8b782b6a2b5b2a3)) = box19025_11_gram5_run64 := by decide +kernel

private theorem box19025_11_gram5_run : box19025_11_gram4_left.bind (run row19025Orientation.signs 69 0x20a8a8b782b6a2b5b2a3ba738673a273a073a372637272b170b1a051ba21502172a02130b310321063b8a2b532b570a3a1837183ba73a073b253b05270b1b031a03121b08670b310b210b3a7b1a581a587b381a370a3a1837183ba73a873b352b05270b1a051b031a031b1a581a587b3b2a3a183a873b352b05287b1b231b3a7b1a581a5a873a853a132) = box19025_11_gram5_run64 :=
  run_from_eq row19025Orientation.signs 32 37 0x20a8a8b782b6a2b5b2a3ba738673a273a073a372637272b170b1a051ba21502172a02130b310321063b8a2b532b570a3a1837183ba73a073b253b05270b1b031a03121b08670b310b210b3a7b1a581a587b381a370a3a1837183ba73a873b352b05270b1a051b031a031b1a581a587b3b2a3a183a873b352b05287b1b231b3a7b1a581a5a873a853a132 box19025_11_gram5_run0_eq (run_from_eq row19025Orientation.signs 32 5 0x20a8a8b782b6a2b5b2a3ba738673a273a073a372637272b170b1a051ba21502172a02130b310321063b8a2b532b570a3a1837183ba73a073b253b05270b1b031a03121b08670b310b210 box19025_11_gram5_run32_eq (box19025_11_gram5_run64_eq))

def box19025_11_gram5 : Tree 12 := .close 69 0x20a8a8b782b6a2b5b2a3ba738673a273a073a372637272b170b1a051ba21502172a02130b310321063b8a2b532b570a3a1837183ba73a073b253b05270b1b031a03121b08670b310b210b3a7b1a581a587b381a370a3a1837183ba73a873b352b05270b1a051b031a031b1a581a587b3b2a3a183a873b352b05287b1b231b3a7b1a581a5a873a853a132
private theorem box19025_11_gram5_checked : box19025_11_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_11_gram5_run (by decide +kernel)

private def box19025_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram4_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_11_gram6_run0 : Option (Grid 12) := box19025_11_gram6_run0Rows.map Grid.ofRows
private theorem box19025_11_gram6_run0_eq : (box19025_11_gram4_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_11_gram6_run0 := by decide +kernel

private theorem box19025_11_gram6_run : box19025_11_gram4_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_11_gram6_run0 :=
  box19025_11_gram6_run0_eq

private def box19025_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram6_run0 0 0 1 10 (168729372101559) false).map Grid.toRows)
private def box19025_11_gram6_left : Option (Grid 12) := box19025_11_gram6_leftRows.map Grid.ofRows
private theorem box19025_11_gram6_left_eq : splitChild? row19025Orientation.signs box19025_11_gram6_run0 0 0 1 10 (168729372101559) false = box19025_11_gram6_left := by decide +kernel

private def box19025_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram6_run0 0 0 1 10 (168729372101559) true).map Grid.toRows)
private def box19025_11_gram6_right : Option (Grid 12) := box19025_11_gram6_rightRows.map Grid.ofRows
private theorem box19025_11_gram6_right_eq : splitChild? row19025Orientation.signs box19025_11_gram6_run0 0 0 1 10 (168729372101559) true = box19025_11_gram6_right := by decide +kernel

private def box19025_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram6_left.bind (run row19025Orientation.signs 1 0xa051))).map Grid.toRows)
private def box19025_11_gram7_run0 : Option (Grid 12) := box19025_11_gram7_run0Rows.map Grid.ofRows
private theorem box19025_11_gram7_run0_eq : (box19025_11_gram6_left.bind (run row19025Orientation.signs 1 0xa051)) = box19025_11_gram7_run0 := by decide +kernel

private theorem box19025_11_gram7_run : box19025_11_gram6_left.bind (run row19025Orientation.signs 1 0xa051) = box19025_11_gram7_run0 :=
  box19025_11_gram7_run0_eq

private def box19025_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram7_run0 0 0 3 10 (-46168610565990) false).map Grid.toRows)
private def box19025_11_gram7_left : Option (Grid 12) := box19025_11_gram7_leftRows.map Grid.ofRows
private theorem box19025_11_gram7_left_eq : splitChild? row19025Orientation.signs box19025_11_gram7_run0 0 0 3 10 (-46168610565990) false = box19025_11_gram7_left := by decide +kernel

private def box19025_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram7_run0 0 0 3 10 (-46168610565990) true).map Grid.toRows)
private def box19025_11_gram7_right : Option (Grid 12) := box19025_11_gram7_rightRows.map Grid.ofRows
private theorem box19025_11_gram7_right_eq : splitChild? row19025Orientation.signs box19025_11_gram7_run0 0 0 3 10 (-46168610565990) true = box19025_11_gram7_right := by decide +kernel

private def box19025_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram7_left.bind (run row19025Orientation.signs 6 0xa87387b3b352b2a3b3a7a853))).map Grid.toRows)
private def box19025_11_gram8_run0 : Option (Grid 12) := box19025_11_gram8_run0Rows.map Grid.ofRows
private theorem box19025_11_gram8_run0_eq : (box19025_11_gram7_left.bind (run row19025Orientation.signs 6 0xa87387b3b352b2a3b3a7a853)) = box19025_11_gram8_run0 := by decide +kernel

private theorem box19025_11_gram8_run : box19025_11_gram7_left.bind (run row19025Orientation.signs 6 0xa87387b3b352b2a3b3a7a853) = box19025_11_gram8_run0 :=
  box19025_11_gram8_run0_eq

private def box19025_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram8_run0 0 0 1 10 (148983501141485) false).map Grid.toRows)
private def box19025_11_gram8_left : Option (Grid 12) := box19025_11_gram8_leftRows.map Grid.ofRows
private theorem box19025_11_gram8_left_eq : splitChild? row19025Orientation.signs box19025_11_gram8_run0 0 0 1 10 (148983501141485) false = box19025_11_gram8_left := by decide +kernel

private def box19025_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram8_run0 0 0 1 10 (148983501141485) true).map Grid.toRows)
private def box19025_11_gram8_right : Option (Grid 12) := box19025_11_gram8_rightRows.map Grid.ofRows
private theorem box19025_11_gram8_right_eq : splitChild? row19025Orientation.signs box19025_11_gram8_run0 0 0 1 10 (148983501141485) true = box19025_11_gram8_right := by decide +kernel

private def box19025_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram8_left.bind (run row19025Orientation.signs 32 0x312032a821a882b6a2b581a5ba7386736372b352a83272b163b882b686b5b1a5b26587b372a372636532321063b8b3a765a3b352ba2186a021303210a6b7b2a36052a051ba21502121303210b3a721a5ba21))).map Grid.toRows)
private def box19025_11_gram9_run0 : Option (Grid 12) := box19025_11_gram9_run0Rows.map Grid.ofRows
private theorem box19025_11_gram9_run0_eq : (box19025_11_gram8_left.bind (run row19025Orientation.signs 32 0x312032a821a882b6a2b581a5ba7386736372b352a83272b163b882b686b5b1a5b26587b372a372636532321063b8b3a765a3b352ba2186a021303210a6b7b2a36052a051ba21502121303210b3a721a5ba21)) = box19025_11_gram9_run0 := by decide +kernel

private def box19025_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram9_run0.bind (run row19025Orientation.signs 9 0x312032a821a882b6a2b581a5ba7386736372))).map Grid.toRows)
private def box19025_11_gram9_run32 : Option (Grid 12) := box19025_11_gram9_run32Rows.map Grid.ofRows
private theorem box19025_11_gram9_run32_eq : (box19025_11_gram9_run0.bind (run row19025Orientation.signs 9 0x312032a821a882b6a2b581a5ba7386736372)) = box19025_11_gram9_run32 := by decide +kernel

private theorem box19025_11_gram9_run : box19025_11_gram8_left.bind (run row19025Orientation.signs 41 0x312032a821a882b6a2b581a5ba7386736372b352a83272b163b882b686b5b1a5b26587b372a372636532321063b8b3a765a3b352ba2186a021303210a6b7b2a36052a051ba21502121303210b3a721a5ba21) = box19025_11_gram9_run32 :=
  run_from_eq row19025Orientation.signs 32 9 0x312032a821a882b6a2b581a5ba7386736372b352a83272b163b882b686b5b1a5b26587b372a372636532321063b8b3a765a3b352ba2186a021303210a6b7b2a36052a051ba21502121303210b3a721a5ba21 box19025_11_gram9_run0_eq (box19025_11_gram9_run32_eq)

def box19025_11_gram9 : Tree 12 := .close 41 0x312032a821a882b6a2b581a5ba7386736372b352a83272b163b882b686b5b1a5b26587b372a372636532321063b8b3a765a3b352ba2186a021303210a6b7b2a36052a051ba21502121303210b3a721a5ba21
private theorem box19025_11_gram9_checked : box19025_11_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_11_gram9_run (by decide +kernel)

private def box19025_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram8_right.bind (run row19025Orientation.signs 32 0x312032b8b3a782b62176b26572a3ba738673726363726172653272b1b31063b872b882b687b365a3b2a372a32153b062b3526071b03186a063a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031))).map Grid.toRows)
private def box19025_11_gram10_run0 : Option (Grid 12) := box19025_11_gram10_run0Rows.map Grid.ofRows
private theorem box19025_11_gram10_run0_eq : (box19025_11_gram8_right.bind (run row19025Orientation.signs 32 0x312032b8b3a782b62176b26572a3ba738673726363726172653272b1b31063b872b882b687b365a3b2a372a32153b062b3526071b03186a063a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031)) = box19025_11_gram10_run0 := by decide +kernel

private def box19025_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram10_run0.bind (run row19025Orientation.signs 14 0x312032b8b3a782b62176b26572a3ba738673726363726172653272b1))).map Grid.toRows)
private def box19025_11_gram10_run32 : Option (Grid 12) := box19025_11_gram10_run32Rows.map Grid.ofRows
private theorem box19025_11_gram10_run32_eq : (box19025_11_gram10_run0.bind (run row19025Orientation.signs 14 0x312032b8b3a782b62176b26572a3ba738673726363726172653272b1)) = box19025_11_gram10_run32 := by decide +kernel

private theorem box19025_11_gram10_run : box19025_11_gram8_right.bind (run row19025Orientation.signs 46 0x312032b8b3a782b62176b26572a3ba738673726363726172653272b1b31063b872b882b687b365a3b2a372a32153b062b3526071b03186a063a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031) = box19025_11_gram10_run32 :=
  run_from_eq row19025Orientation.signs 32 14 0x312032b8b3a782b62176b26572a3ba738673726363726172653272b1b31063b872b882b687b365a3b2a372a32153b062b3526071b03186a063a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031 box19025_11_gram10_run0_eq (box19025_11_gram10_run32_eq)

def box19025_11_gram10 : Tree 12 := .close 46 0x312032b8b3a782b62176b26572a3ba738673726363726172653272b1b31063b872b882b687b365a3b2a372a32153b062b3526071b03186a063a082a072a032a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031
private theorem box19025_11_gram10_checked : box19025_11_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_11_gram10_run (by decide +kernel)

def box19025_11_gram8 : Tree 12 := .split 6 0xa87387b3b352b2a3b3a7a853 1 10 (148983501141485) box19025_11_gram9 box19025_11_gram10
private theorem box19025_11_gram8_checked : box19025_11_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box19025_11_gram8_run box19025_11_gram8_left_eq box19025_11_gram8_right_eq box19025_11_gram9_checked box19025_11_gram10_checked

private def box19025_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram7_right.bind (run row19025Orientation.signs 5 0x65a3a85363a7a873a253))).map Grid.toRows)
private def box19025_11_gram11_run0 : Option (Grid 12) := box19025_11_gram11_run0Rows.map Grid.ofRows
private theorem box19025_11_gram11_run0_eq : (box19025_11_gram7_right.bind (run row19025Orientation.signs 5 0x65a3a85363a7a873a253)) = box19025_11_gram11_run0 := by decide +kernel

private theorem box19025_11_gram11_run : box19025_11_gram7_right.bind (run row19025Orientation.signs 5 0x65a3a85363a7a873a253) = box19025_11_gram11_run0 :=
  box19025_11_gram11_run0_eq

private def box19025_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram11_run0 0 0 1 10 (148983501141485) false).map Grid.toRows)
private def box19025_11_gram11_left : Option (Grid 12) := box19025_11_gram11_leftRows.map Grid.ofRows
private theorem box19025_11_gram11_left_eq : splitChild? row19025Orientation.signs box19025_11_gram11_run0 0 0 1 10 (148983501141485) false = box19025_11_gram11_left := by decide +kernel

private def box19025_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_11_gram11_run0 0 0 1 10 (148983501141485) true).map Grid.toRows)
private def box19025_11_gram11_right : Option (Grid 12) := box19025_11_gram11_rightRows.map Grid.ofRows
private theorem box19025_11_gram11_right_eq : splitChild? row19025Orientation.signs box19025_11_gram11_run0 0 0 1 10 (148983501141485) true = box19025_11_gram11_right := by decide +kernel

private def box19025_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram11_left.bind (run row19025Orientation.signs 32 0x8021218081302130321021a882b681a586a381a263728052a83272b1b2a150212130321063b8a6b7b3a782b672a6b1a572a321a3a2538253b352b2a1ba2186a021303210a6b721a582a3a2536052a051ba21502121303210b1a521a5a031))).map Grid.toRows)
private def box19025_11_gram12_run0 : Option (Grid 12) := box19025_11_gram12_run0Rows.map Grid.ofRows
private theorem box19025_11_gram12_run0_eq : (box19025_11_gram11_left.bind (run row19025Orientation.signs 32 0x8021218081302130321021a882b681a586a381a263728052a83272b1b2a150212130321063b8a6b7b3a782b672a6b1a572a321a3a2538253b352b2a1ba2186a021303210a6b721a582a3a2536052a051ba21502121303210b1a521a5a031)) = box19025_11_gram12_run0 := by decide +kernel

private def box19025_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram12_run0.bind (run row19025Orientation.signs 15 0x8021218081302130321021a882b681a586a381a263728052a83272b1b2a1))).map Grid.toRows)
private def box19025_11_gram12_run32 : Option (Grid 12) := box19025_11_gram12_run32Rows.map Grid.ofRows
private theorem box19025_11_gram12_run32_eq : (box19025_11_gram12_run0.bind (run row19025Orientation.signs 15 0x8021218081302130321021a882b681a586a381a263728052a83272b1b2a1)) = box19025_11_gram12_run32 := by decide +kernel

private theorem box19025_11_gram12_run : box19025_11_gram11_left.bind (run row19025Orientation.signs 47 0x8021218081302130321021a882b681a586a381a263728052a83272b1b2a150212130321063b8a6b7b3a782b672a6b1a572a321a3a2538253b352b2a1ba2186a021303210a6b721a582a3a2536052a051ba21502121303210b1a521a5a031) = box19025_11_gram12_run32 :=
  run_from_eq row19025Orientation.signs 32 15 0x8021218081302130321021a882b681a586a381a263728052a83272b1b2a150212130321063b8a6b7b3a782b672a6b1a572a321a3a2538253b352b2a1ba2186a021303210a6b721a582a3a2536052a051ba21502121303210b1a521a5a031 box19025_11_gram12_run0_eq (box19025_11_gram12_run32_eq)

def box19025_11_gram12 : Tree 12 := .close 47 0x8021218081302130321021a882b681a586a381a263728052a83272b1b2a150212130321063b8a6b7b3a782b672a6b1a572a321a3a2538253b352b2a1ba2186a021303210a6b721a582a3a2536052a051ba21502121303210b1a521a5a031
private theorem box19025_11_gram12_checked : box19025_11_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_11_gram12_run (by decide +kernel)

private def box19025_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram11_right.bind (run row19025Orientation.signs 32 0x8052853285b150818031813082b681a586a363728052a83276b182b686a3726363726172a83276b172b1b251502132a0213063b8a6b782b672a6a25382532153617276b172b186a032a021306172605272b1b251a051502132a0213072a682a372a3a253215332a0a6b7b3a761a7b3a5b1a5ba71a051a031))).map Grid.toRows)
private def box19025_11_gram13_run0 : Option (Grid 12) := box19025_11_gram13_run0Rows.map Grid.ofRows
private theorem box19025_11_gram13_run0_eq : (box19025_11_gram11_right.bind (run row19025Orientation.signs 32 0x8052853285b150818031813082b681a586a363728052a83276b182b686a3726363726172a83276b172b1b251502132a0213063b8a6b782b672a6a25382532153617276b172b186a032a021306172605272b1b251a051502132a0213072a682a372a3a253215332a0a6b7b3a761a7b3a5b1a5ba71a051a031)) = box19025_11_gram13_run0 := by decide +kernel

private def box19025_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram13_run0.bind (run row19025Orientation.signs 28 0x8052853285b150818031813082b681a586a363728052a83276b182b686a3726363726172a83276b172b1b251502132a0213063b8a6b782b6))).map Grid.toRows)
private def box19025_11_gram13_run32 : Option (Grid 12) := box19025_11_gram13_run32Rows.map Grid.ofRows
private theorem box19025_11_gram13_run32_eq : (box19025_11_gram13_run0.bind (run row19025Orientation.signs 28 0x8052853285b150818031813082b681a586a363728052a83276b182b686a3726363726172a83276b172b1b251502132a0213063b8a6b782b6)) = box19025_11_gram13_run32 := by decide +kernel

private theorem box19025_11_gram13_run : box19025_11_gram11_right.bind (run row19025Orientation.signs 60 0x8052853285b150818031813082b681a586a363728052a83276b182b686a3726363726172a83276b172b1b251502132a0213063b8a6b782b672a6a25382532153617276b172b186a032a021306172605272b1b251a051502132a0213072a682a372a3a253215332a0a6b7b3a761a7b3a5b1a5ba71a051a031) = box19025_11_gram13_run32 :=
  run_from_eq row19025Orientation.signs 32 28 0x8052853285b150818031813082b681a586a363728052a83276b182b686a3726363726172a83276b172b1b251502132a0213063b8a6b782b672a6a25382532153617276b172b186a032a021306172605272b1b251a051502132a0213072a682a372a3a253215332a0a6b7b3a761a7b3a5b1a5ba71a051a031 box19025_11_gram13_run0_eq (box19025_11_gram13_run32_eq)

def box19025_11_gram13 : Tree 12 := .close 60 0x8052853285b150818031813082b681a586a363728052a83276b182b686a3726363726172a83276b172b1b251502132a0213063b8a6b782b672a6a25382532153617276b172b186a032a021306172605272b1b251a051502132a0213072a682a372a3a253215332a0a6b7b3a761a7b3a5b1a5ba71a051a031
private theorem box19025_11_gram13_checked : box19025_11_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_11_gram13_run (by decide +kernel)

def box19025_11_gram11 : Tree 12 := .split 5 0x65a3a85363a7a873a253 1 10 (148983501141485) box19025_11_gram12 box19025_11_gram13
private theorem box19025_11_gram11_checked : box19025_11_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_11_gram11_run box19025_11_gram11_left_eq box19025_11_gram11_right_eq box19025_11_gram12_checked box19025_11_gram13_checked

def box19025_11_gram7 : Tree 12 := .split 1 0xa051 3 10 (-46168610565990) box19025_11_gram8 box19025_11_gram11
private theorem box19025_11_gram7_checked : box19025_11_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_11_gram7_run box19025_11_gram7_left_eq box19025_11_gram7_right_eq box19025_11_gram8_checked box19025_11_gram11_checked

private def box19025_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_11_gram6_right.bind (run row19025Orientation.signs 24 0x312032a8a8b7a8b682b6b2a6ba7687b386a382a3a87363a276b1ba71a371a6b763b7b3a761a7a8b5b3a5b1a571a3ba71))).map Grid.toRows)
private def box19025_11_gram14_run0 : Option (Grid 12) := box19025_11_gram14_run0Rows.map Grid.ofRows
private theorem box19025_11_gram14_run0_eq : (box19025_11_gram6_right.bind (run row19025Orientation.signs 24 0x312032a8a8b7a8b682b6b2a6ba7687b386a382a3a87363a276b1ba71a371a6b763b7b3a761a7a8b5b3a5b1a571a3ba71)) = box19025_11_gram14_run0 := by decide +kernel

private theorem box19025_11_gram14_run : box19025_11_gram6_right.bind (run row19025Orientation.signs 24 0x312032a8a8b7a8b682b6b2a6ba7687b386a382a3a87363a276b1ba71a371a6b763b7b3a761a7a8b5b3a5b1a571a3ba71) = box19025_11_gram14_run0 :=
  box19025_11_gram14_run0_eq

def box19025_11_gram14 : Tree 12 := .close 24 0x312032a8a8b7a8b682b6b2a6ba7687b386a382a3a87363a276b1ba71a371a6b763b7b3a761a7a8b5b3a5b1a571a3ba71
private theorem box19025_11_gram14_checked : box19025_11_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box19025_11_gram14_run (by decide +kernel)

def box19025_11_gram6 : Tree 12 := .split 1 0x63a7 1 10 (168729372101559) box19025_11_gram7 box19025_11_gram14
private theorem box19025_11_gram6_checked : box19025_11_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_11_gram6_run box19025_11_gram6_left_eq box19025_11_gram6_right_eq box19025_11_gram7_checked box19025_11_gram14_checked

def box19025_11_gram4 : Tree 12 := .split 1 0xba71 3 10 (-66841250726881) box19025_11_gram5 box19025_11_gram6
private theorem box19025_11_gram4_checked : box19025_11_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_11_gram4_run box19025_11_gram4_left_eq box19025_11_gram4_right_eq box19025_11_gram5_checked box19025_11_gram6_checked

def box19025_11_gram2 : Tree 12 := .split 19 0x6052321021535021823021303210215321303210215321303210215321303210215321303210 1 10 (129237630181412) box19025_11_gram3 box19025_11_gram4
private theorem box19025_11_gram2_checked : box19025_11_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_11_gram2_run box19025_11_gram2_left_eq box19025_11_gram2_right_eq box19025_11_gram3_checked box19025_11_gram4_checked

def box19025_11_gram0 : Tree 12 := .split 10 0x2153213032102153213032102153321021303210 3 10 (-108186531048664) box19025_11_gram1 box19025_11_gram2
private theorem box19025_11_gram0_checked : box19025_11_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_11_start = true :=
  Tree.checkToFrom_split_eq box19025_11_gram0_run box19025_11_gram0_left_eq box19025_11_gram0_right_eq box19025_11_gram1_checked box19025_11_gram2_checked

def box19025_11 : CoherenceTree 12 := .box box19025_11_gram0

theorem box19025_11_checked : box19025_11.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box19025_11_gram0)
    box19025_11_start_eq box19025_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
