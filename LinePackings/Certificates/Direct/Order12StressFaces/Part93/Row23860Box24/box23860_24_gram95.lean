module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds

/-! # Gram checks for row 23860 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_24_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram79_right.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
private def box23860_24_gram95_run0 : Option (Grid 12) := box23860_24_gram95_run0Rows.map Grid.ofRows
private theorem box23860_24_gram95_run0_eq : (box23860_24_gram79_right.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_24_gram95_run0 := by decide +kernel

private theorem box23860_24_gram95_run : box23860_24_gram79_right.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_24_gram95_run0 :=
  box23860_24_gram95_run0_eq

private def box23860_24_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram95_run0 0 0 0 5 (198175498902655) false).map Grid.toRows)
private def box23860_24_gram95_left : Option (Grid 12) := box23860_24_gram95_leftRows.map Grid.ofRows
private theorem box23860_24_gram95_left_eq : splitChild? row23860Orientation.signs box23860_24_gram95_run0 0 0 0 5 (198175498902655) false = box23860_24_gram95_left := by decide +kernel

private def box23860_24_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram95_run0 0 0 0 5 (198175498902655) true).map Grid.toRows)
private def box23860_24_gram95_right : Option (Grid 12) := box23860_24_gram95_rightRows.map Grid.ofRows
private theorem box23860_24_gram95_right_eq : splitChild? row23860Orientation.signs box23860_24_gram95_run0 0 0 0 5 (198175498902655) true = box23860_24_gram95_right := by decide +kernel

private def box23860_24_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram95_left.bind (run row23860Orientation.signs 14 0xa372ba64a243a37264b03210738542534351b0514051325021505310))).map Grid.toRows)
private def box23860_24_gram96_run0 : Option (Grid 12) := box23860_24_gram96_run0Rows.map Grid.ofRows
private theorem box23860_24_gram96_run0_eq : (box23860_24_gram95_left.bind (run row23860Orientation.signs 14 0xa372ba64a243a37264b03210738542534351b0514051325021505310)) = box23860_24_gram96_run0 := by decide +kernel

private theorem box23860_24_gram96_run : box23860_24_gram95_left.bind (run row23860Orientation.signs 14 0xa372ba64a243a37264b03210738542534351b0514051325021505310) = box23860_24_gram96_run0 :=
  box23860_24_gram96_run0_eq

private def box23860_24_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram96_run0 0 0 1 11 (109223788708034) false).map Grid.toRows)
private def box23860_24_gram96_left : Option (Grid 12) := box23860_24_gram96_leftRows.map Grid.ofRows
private theorem box23860_24_gram96_left_eq : splitChild? row23860Orientation.signs box23860_24_gram96_run0 0 0 1 11 (109223788708034) false = box23860_24_gram96_left := by decide +kernel

private def box23860_24_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram96_run0 0 0 1 11 (109223788708034) true).map Grid.toRows)
private def box23860_24_gram96_right : Option (Grid 12) := box23860_24_gram96_rightRows.map Grid.ofRows
private theorem box23860_24_gram96_right_eq : splitChild? row23860Orientation.signs box23860_24_gram96_run0 0 0 1 11 (109223788708034) true = box23860_24_gram96_right := by decide +kernel

private def box23860_24_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram96_left.bind (run row23860Orientation.signs 32 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396a0726052654161b0a690ba40a640a243a072a2403240a0b9a3964253a072a690b960ba40a6406340a2403240a0b9a07260526342a6b0ba40a094a243a043a072a0b16541ba40a1b4a3944253a243a372a0727032954194b064b061b0b960ba4032404253a243a072605260427032435140516541b31061b5425354b1b05161b0))).map Grid.toRows)
private def box23860_24_gram97_run0 : Option (Grid 12) := box23860_24_gram97_run0Rows.map Grid.ofRows
private theorem box23860_24_gram97_run0_eq : (box23860_24_gram96_left.bind (run row23860Orientation.signs 32 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396a0726052654161b0a690ba40a640a243a072a2403240a0b9a3964253a072a690b960ba40a6406340a2403240a0b9a07260526342a6b0ba40a094a243a043a072a0b16541ba40a1b4a3944253a243a372a0727032954194b064b061b0b960ba4032404253a243a072605260427032435140516541b31061b5425354b1b05161b0)) = box23860_24_gram97_run0 := by decide +kernel

private def box23860_24_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram97_run0.bind (run row23860Orientation.signs 32 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396a0726052654161b0a690ba40a640a243a072a2403240a0b9a3964253a072a690b960ba40a6406340a2403240a0b9a07260526342a6b0ba40a094a243a043a072))).map Grid.toRows)
private def box23860_24_gram97_run32 : Option (Grid 12) := box23860_24_gram97_run32Rows.map Grid.ofRows
private theorem box23860_24_gram97_run32_eq : (box23860_24_gram97_run0.bind (run row23860Orientation.signs 32 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396a0726052654161b0a690ba40a640a243a072a2403240a0b9a3964253a072a690b960ba40a6406340a2403240a0b9a07260526342a6b0ba40a094a243a043a072)) = box23860_24_gram97_run32 := by decide +kernel

private def box23860_24_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram97_run32.bind (run row23860Orientation.signs 32 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396))).map Grid.toRows)
private def box23860_24_gram97_run64 : Option (Grid 12) := box23860_24_gram97_run64Rows.map Grid.ofRows
private theorem box23860_24_gram97_run64_eq : (box23860_24_gram97_run32.bind (run row23860Orientation.signs 32 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396)) = box23860_24_gram97_run64 := by decide +kernel

private def box23860_24_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram97_run64.bind (run row23860Orientation.signs 11 0xa3b9a0b9957697a5a5439543904376a2a07275326541))).map Grid.toRows)
private def box23860_24_gram97_run96 : Option (Grid 12) := box23860_24_gram97_run96Rows.map Grid.ofRows
private theorem box23860_24_gram97_run96_eq : (box23860_24_gram97_run64.bind (run row23860Orientation.signs 11 0xa3b9a0b9957697a5a5439543904376a2a07275326541)) = box23860_24_gram97_run96 := by decide +kernel

private theorem box23860_24_gram97_run : box23860_24_gram96_left.bind (run row23860Orientation.signs 107 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396a0726052654161b0a690ba40a640a243a072a2403240a0b9a3964253a072a690b960ba40a6406340a2403240a0b9a07260526342a6b0ba40a094a243a043a072a0b16541ba40a1b4a3944253a243a372a0727032954194b064b061b0b960ba4032404253a243a072605260427032435140516541b31061b5425354b1b05161b0) = box23860_24_gram97_run96 :=
  run_from_eq row23860Orientation.signs 32 75 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396a0726052654161b0a690ba40a640a243a072a2403240a0b9a3964253a072a690b960ba40a6406340a2403240a0b9a07260526342a6b0ba40a094a243a043a072a0b16541ba40a1b4a3944253a243a372a0727032954194b064b061b0b960ba4032404253a243a072605260427032435140516541b31061b5425354b1b05161b0 box23860_24_gram97_run0_eq (run_from_eq row23860Orientation.signs 32 43 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396a0726052654161b0a690ba40a640a243a072a2403240a0b9a3964253a072a690b960ba40a6406340a2403240a0b9a07260526342a6b0ba40a094a243a043a072 box23860_24_gram97_run32_eq (run_from_eq row23860Orientation.signs 32 11 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396 box23860_24_gram97_run64_eq (box23860_24_gram97_run96_eq)))

private def box23860_24_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram97_run96 0 0 0 5 (193060332366396) false).map Grid.toRows)
private def box23860_24_gram97_left : Option (Grid 12) := box23860_24_gram97_leftRows.map Grid.ofRows
private theorem box23860_24_gram97_left_eq : splitChild? row23860Orientation.signs box23860_24_gram97_run96 0 0 0 5 (193060332366396) false = box23860_24_gram97_left := by decide +kernel

private def box23860_24_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram97_run96 0 0 0 5 (193060332366396) true).map Grid.toRows)
private def box23860_24_gram97_right : Option (Grid 12) := box23860_24_gram97_rightRows.map Grid.ofRows
private theorem box23860_24_gram97_right_eq : splitChild? row23860Orientation.signs box23860_24_gram97_run96 0 0 0 5 (193060332366396) true = box23860_24_gram97_right := by decide +kernel

private def box23860_24_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram97_left.bind (run row23860Orientation.signs 19 0x43a9a3b8a895a87598b385b39853a5439543b351435194b094a0ba90b960ba40b940a3405310))).map Grid.toRows)
private def box23860_24_gram98_run0 : Option (Grid 12) := box23860_24_gram98_run0Rows.map Grid.ofRows
private theorem box23860_24_gram98_run0_eq : (box23860_24_gram97_left.bind (run row23860Orientation.signs 19 0x43a9a3b8a895a87598b385b39853a5439543b351435194b094a0ba90b960ba40b940a3405310)) = box23860_24_gram98_run0 := by decide +kernel

private theorem box23860_24_gram98_run : box23860_24_gram97_left.bind (run row23860Orientation.signs 19 0x43a9a3b8a895a87598b385b39853a5439543b351435194b094a0ba90b960ba40b940a3405310) = box23860_24_gram98_run0 :=
  box23860_24_gram98_run0_eq

def box23860_24_gram98 : Tree 12 := .close 19 0x43a9a3b8a895a87598b385b39853a5439543b351435194b094a0ba90b960ba40b940a3405310
private theorem box23860_24_gram98_checked : box23860_24_gram98.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram97_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram98_run (by decide +kernel)

private def box23860_24_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram97_right.bind (run row23860Orientation.signs 13 0x43a9a3b8a895a87598b385b3a543b351435194b0ba90b9605310))).map Grid.toRows)
private def box23860_24_gram99_run0 : Option (Grid 12) := box23860_24_gram99_run0Rows.map Grid.ofRows
private theorem box23860_24_gram99_run0_eq : (box23860_24_gram97_right.bind (run row23860Orientation.signs 13 0x43a9a3b8a895a87598b385b3a543b351435194b0ba90b9605310)) = box23860_24_gram99_run0 := by decide +kernel

private theorem box23860_24_gram99_run : box23860_24_gram97_right.bind (run row23860Orientation.signs 13 0x43a9a3b8a895a87598b385b3a543b351435194b0ba90b9605310) = box23860_24_gram99_run0 :=
  box23860_24_gram99_run0_eq

def box23860_24_gram99 : Tree 12 := .close 13 0x43a9a3b8a895a87598b385b3a543b351435194b0ba90b9605310
private theorem box23860_24_gram99_checked : box23860_24_gram99.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram97_right = true :=
  Tree.checkToFrom_close_eq box23860_24_gram99_run (by decide +kernel)

def box23860_24_gram97 : Tree 12 := .split 107 0xa3b9a0b9957697a5a5439543904376a2a0727532654194b061b0b9a094a0ba90a690b960a243a0439043a07294a0ba40a640a340a3b973a5a543a243a043a0727532ba40a3b973a5a543a243a043b960ba40a3b9a396a0726052654161b0a690ba40a640a243a072a2403240a0b9a3964253a072a690b960ba40a6406340a2403240a0b9a07260526342a6b0ba40a094a243a043a072a0b16541ba40a1b4a3944253a243a372a0727032954194b064b061b0b960ba4032404253a243a072605260427032435140516541b31061b5425354b1b05161b0 0 5 (193060332366396) box23860_24_gram98 box23860_24_gram99
private theorem box23860_24_gram97_checked : box23860_24_gram97.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram96_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram97_run box23860_24_gram97_left_eq box23860_24_gram97_right_eq box23860_24_gram98_checked box23860_24_gram99_checked

private def box23860_24_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram96_right.bind (run row23860Orientation.signs 32 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490b96090a4a094a243904376a2a07294b094a0a690b960a3b9a2439043b9a094a0ba40a6407420a3b9a043a072a243ba40a3b9a396a072b960ba40a64063403240a0b9a243a0726052654161b0ba40a3944253a243a372a07260527032654194b064b061b0b96032404253a243605243514051654161b0b31061b5425354b1b051))).map Grid.toRows)
private def box23860_24_gram100_run0 : Option (Grid 12) := box23860_24_gram100_run0Rows.map Grid.ofRows
private theorem box23860_24_gram100_run0_eq : (box23860_24_gram96_right.bind (run row23860Orientation.signs 32 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490b96090a4a094a243904376a2a07294b094a0a690b960a3b9a2439043b9a094a0ba40a6407420a3b9a043a072a243ba40a3b9a396a072b960ba40a64063403240a0b9a243a0726052654161b0ba40a3944253a243a372a07260527032654194b064b061b0b96032404253a243605243514051654161b0b31061b5425354b1b051)) = box23860_24_gram100_run0 := by decide +kernel

private def box23860_24_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram100_run0.bind (run row23860Orientation.signs 32 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490b96090a4a094a243904376a2a07294b094a0a690b960a3b9a2439043b9a094a0ba40a6407420a3b9a043a072a243ba40a3b9a396a072b960ba40a64063403240))).map Grid.toRows)
private def box23860_24_gram100_run32 : Option (Grid 12) := box23860_24_gram100_run32Rows.map Grid.ofRows
private theorem box23860_24_gram100_run32_eq : (box23860_24_gram100_run0.bind (run row23860Orientation.signs 32 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490b96090a4a094a243904376a2a07294b094a0a690b960a3b9a2439043b9a094a0ba40a6407420a3b9a043a072a243ba40a3b9a396a072b960ba40a64063403240)) = box23860_24_gram100_run32 := by decide +kernel

private def box23860_24_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram100_run32.bind (run row23860Orientation.signs 15 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490))).map Grid.toRows)
private def box23860_24_gram100_run64 : Option (Grid 12) := box23860_24_gram100_run64Rows.map Grid.ofRows
private theorem box23860_24_gram100_run64_eq : (box23860_24_gram100_run32.bind (run row23860Orientation.signs 15 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490)) = box23860_24_gram100_run64 := by decide +kernel

private theorem box23860_24_gram100_run : box23860_24_gram96_right.bind (run row23860Orientation.signs 79 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490b96090a4a094a243904376a2a07294b094a0a690b960a3b9a2439043b9a094a0ba40a6407420a3b9a043a072a243ba40a3b9a396a072b960ba40a64063403240a0b9a243a0726052654161b0ba40a3944253a243a372a07260527032654194b064b061b0b96032404253a243605243514051654161b0b31061b5425354b1b051) = box23860_24_gram100_run64 :=
  run_from_eq row23860Orientation.signs 32 47 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490b96090a4a094a243904376a2a07294b094a0a690b960a3b9a2439043b9a094a0ba40a6407420a3b9a043a072a243ba40a3b9a396a072b960ba40a64063403240a0b9a243a0726052654161b0ba40a3944253a243a372a07260527032654194b064b061b0b96032404253a243605243514051654161b0b31061b5425354b1b051 box23860_24_gram100_run0_eq (run_from_eq row23860Orientation.signs 32 15 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490b96090a4a094a243904376a2a07294b094a0a690b960a3b9a2439043b9a094a0ba40a6407420a3b9a043a072a243ba40a3b9a396a072b960ba40a64063403240 box23860_24_gram100_run32_eq (box23860_24_gram100_run64_eq))

def box23860_24_gram100 : Tree 12 := .close 79 0xa07676a460a4a694a094609490649043a072706294b076a094a0a6906490b96090a4a094a243904376a2a07294b094a0a690b960a3b9a2439043b9a094a0ba40a6407420a3b9a043a072a243ba40a3b9a396a072b960ba40a64063403240a0b9a243a0726052654161b0ba40a3944253a243a372a07260527032654194b064b061b0b96032404253a243605243514051654161b0b31061b5425354b1b051
private theorem box23860_24_gram100_checked : box23860_24_gram100.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram96_right = true :=
  Tree.checkToFrom_close_eq box23860_24_gram100_run (by decide +kernel)

def box23860_24_gram96 : Tree 12 := .split 14 0xa372ba64a243a37264b03210738542534351b0514051325021505310 1 11 (109223788708034) box23860_24_gram97 box23860_24_gram100
private theorem box23860_24_gram96_checked : box23860_24_gram96.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram95_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram96_run box23860_24_gram96_left_eq box23860_24_gram96_right_eq box23860_24_gram97_checked box23860_24_gram100_checked

private def box23860_24_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram95_right.bind (run row23860Orientation.signs 5 0x84538053435140515310))).map Grid.toRows)
private def box23860_24_gram101_run0 : Option (Grid 12) := box23860_24_gram101_run0Rows.map Grid.ofRows
private theorem box23860_24_gram101_run0_eq : (box23860_24_gram95_right.bind (run row23860Orientation.signs 5 0x84538053435140515310)) = box23860_24_gram101_run0 := by decide +kernel

private theorem box23860_24_gram101_run : box23860_24_gram95_right.bind (run row23860Orientation.signs 5 0x84538053435140515310) = box23860_24_gram101_run0 :=
  box23860_24_gram101_run0_eq

private def box23860_24_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram101_run0 0 0 1 11 (109223788708034) false).map Grid.toRows)
private def box23860_24_gram101_left : Option (Grid 12) := box23860_24_gram101_leftRows.map Grid.ofRows
private theorem box23860_24_gram101_left_eq : splitChild? row23860Orientation.signs box23860_24_gram101_run0 0 0 1 11 (109223788708034) false = box23860_24_gram101_left := by decide +kernel

private def box23860_24_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram101_run0 0 0 1 11 (109223788708034) true).map Grid.toRows)
private def box23860_24_gram101_right : Option (Grid 12) := box23860_24_gram101_rightRows.map Grid.ofRows
private theorem box23860_24_gram101_right_eq : splitChild? row23860Orientation.signs box23860_24_gram101_run0 0 0 1 11 (109223788708034) true = box23860_24_gram101_right := by decide +kernel

private def box23860_24_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram101_left.bind (run row23860Orientation.signs 32 0xa0b9ba40a0b9a072ba40a0b9a243a372a072b960ba403240a094a243a043a372a07273854253a243a37260427532703294b0324073854253a243a372753243514051954194b091b0b96032407385425354b1b051))).map Grid.toRows)
private def box23860_24_gram102_run0 : Option (Grid 12) := box23860_24_gram102_run0Rows.map Grid.ofRows
private theorem box23860_24_gram102_run0_eq : (box23860_24_gram101_left.bind (run row23860Orientation.signs 32 0xa0b9ba40a0b9a072ba40a0b9a243a372a072b960ba403240a094a243a043a372a07273854253a243a37260427532703294b0324073854253a243a372753243514051954194b091b0b96032407385425354b1b051)) = box23860_24_gram102_run0 := by decide +kernel

private def box23860_24_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram102_run0.bind (run row23860Orientation.signs 10 0xa0b9ba40a0b9a072ba40a0b9a243a372a072b960))).map Grid.toRows)
private def box23860_24_gram102_run32 : Option (Grid 12) := box23860_24_gram102_run32Rows.map Grid.ofRows
private theorem box23860_24_gram102_run32_eq : (box23860_24_gram102_run0.bind (run row23860Orientation.signs 10 0xa0b9ba40a0b9a072ba40a0b9a243a372a072b960)) = box23860_24_gram102_run32 := by decide +kernel

private theorem box23860_24_gram102_run : box23860_24_gram101_left.bind (run row23860Orientation.signs 42 0xa0b9ba40a0b9a072ba40a0b9a243a372a072b960ba403240a094a243a043a372a07273854253a243a37260427532703294b0324073854253a243a372753243514051954194b091b0b96032407385425354b1b051) = box23860_24_gram102_run32 :=
  run_from_eq row23860Orientation.signs 32 10 0xa0b9ba40a0b9a072ba40a0b9a243a372a072b960ba403240a094a243a043a372a07273854253a243a37260427532703294b0324073854253a243a372753243514051954194b091b0b96032407385425354b1b051 box23860_24_gram102_run0_eq (box23860_24_gram102_run32_eq)

private def box23860_24_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram102_run32 0 0 0 5 (203290665438914) false).map Grid.toRows)
private def box23860_24_gram102_left : Option (Grid 12) := box23860_24_gram102_leftRows.map Grid.ofRows
private theorem box23860_24_gram102_left_eq : splitChild? row23860Orientation.signs box23860_24_gram102_run32 0 0 0 5 (203290665438914) false = box23860_24_gram102_left := by decide +kernel

private def box23860_24_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram102_run32 0 0 0 5 (203290665438914) true).map Grid.toRows)
private def box23860_24_gram102_right : Option (Grid 12) := box23860_24_gram102_rightRows.map Grid.ofRows
private theorem box23860_24_gram102_right_eq : splitChild? row23860Orientation.signs box23860_24_gram102_run32 0 0 0 5 (203290665438914) true = box23860_24_gram102_right := by decide +kernel

private def box23860_24_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram102_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87585b4a5439543a6b094a0ba408430a3b9a3b8a87585b480b4a543a043a072ba4063408430a3b9a3b8a895a87585b480b498b3a5439543a243a043a0726042ba408430a3b9a0b980b44253a243a07294b064b0b960ba4084303210a0b9a39580b442538053a5439543a2436052b3514351b05140519531215065405310))).map Grid.toRows)
private def box23860_24_gram103_run0 : Option (Grid 12) := box23860_24_gram103_run0Rows.map Grid.ofRows
private theorem box23860_24_gram103_run0_eq : (box23860_24_gram102_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87585b4a5439543a6b094a0ba408430a3b9a3b8a87585b480b4a543a043a072ba4063408430a3b9a3b8a895a87585b480b498b3a5439543a243a043a0726042ba408430a3b9a0b980b44253a243a07294b064b0b960ba4084303210a0b9a39580b442538053a5439543a2436052b3514351b05140519531215065405310)) = box23860_24_gram103_run0 := by decide +kernel

private def box23860_24_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram103_run0.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87585b4a5439543a6b094a0ba408430a3b9a3b8a87585b480b4a543a043a072ba4063408430a3b9a3b8a895a87585b480b498b3a5439543a243a043a072))).map Grid.toRows)
private def box23860_24_gram103_run32 : Option (Grid 12) := box23860_24_gram103_run32Rows.map Grid.ofRows
private theorem box23860_24_gram103_run32_eq : (box23860_24_gram103_run0.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87585b4a5439543a6b094a0ba408430a3b9a3b8a87585b480b4a543a043a072ba4063408430a3b9a3b8a895a87585b480b498b3a5439543a243a043a072)) = box23860_24_gram103_run32 := by decide +kernel

private def box23860_24_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram103_run32.bind (run row23860Orientation.signs 2 0x63a9a3b8))).map Grid.toRows)
private def box23860_24_gram103_run64 : Option (Grid 12) := box23860_24_gram103_run64Rows.map Grid.ofRows
private theorem box23860_24_gram103_run64_eq : (box23860_24_gram103_run32.bind (run row23860Orientation.signs 2 0x63a9a3b8)) = box23860_24_gram103_run64 := by decide +kernel

private theorem box23860_24_gram103_run : box23860_24_gram102_left.bind (run row23860Orientation.signs 66 0x63a9a3b8a895a87585b4a5439543a6b094a0ba408430a3b9a3b8a87585b480b4a543a043a072ba4063408430a3b9a3b8a895a87585b480b498b3a5439543a243a043a0726042ba408430a3b9a0b980b44253a243a07294b064b0b960ba4084303210a0b9a39580b442538053a5439543a2436052b3514351b05140519531215065405310) = box23860_24_gram103_run64 :=
  run_from_eq row23860Orientation.signs 32 34 0x63a9a3b8a895a87585b4a5439543a6b094a0ba408430a3b9a3b8a87585b480b4a543a043a072ba4063408430a3b9a3b8a895a87585b480b498b3a5439543a243a043a0726042ba408430a3b9a0b980b44253a243a07294b064b0b960ba4084303210a0b9a39580b442538053a5439543a2436052b3514351b05140519531215065405310 box23860_24_gram103_run0_eq (run_from_eq row23860Orientation.signs 32 2 0x63a9a3b8a895a87585b4a5439543a6b094a0ba408430a3b9a3b8a87585b480b4a543a043a072ba4063408430a3b9a3b8a895a87585b480b498b3a5439543a243a043a072 box23860_24_gram103_run32_eq (box23860_24_gram103_run64_eq))

def box23860_24_gram103 : Tree 12 := .close 66 0x63a9a3b8a895a87585b4a5439543a6b094a0ba408430a3b9a3b8a87585b480b4a543a043a072ba4063408430a3b9a3b8a895a87585b480b498b3a5439543a243a043a0726042ba408430a3b9a0b980b44253a243a07294b064b0b960ba4084303210a0b9a39580b442538053a5439543a2436052b3514351b05140519531215065405310
private theorem box23860_24_gram103_checked : box23860_24_gram103.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram102_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram103_run (by decide +kernel)

private def box23860_24_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram102_right.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a875ba93b983a643a543954364b094a0b960ba406340a3b963a9a3b898a5a895a87598b395b3a643a543a0726342604264b0b960ba406340a3b9a3b8a895a87598b395b34253a543a243a043a072604264b0b960ba403240a3b9a0b9a39595b385b34253a543a2436042b3514351b05140519531ba405310))).map Grid.toRows)
private def box23860_24_gram104_run0 : Option (Grid 12) := box23860_24_gram104_run0Rows.map Grid.ofRows
private theorem box23860_24_gram104_run0_eq : (box23860_24_gram102_right.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a875ba93b983a643a543954364b094a0b960ba406340a3b963a9a3b898a5a895a87598b395b3a643a543a0726342604264b0b960ba406340a3b9a3b8a895a87598b395b34253a543a243a043a072604264b0b960ba403240a3b9a0b9a39595b385b34253a543a2436042b3514351b05140519531ba405310)) = box23860_24_gram104_run0 := by decide +kernel

private def box23860_24_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram104_run0.bind (run row23860Orientation.signs 31 0x63a9a3b8a895a875ba93b983a643a543954364b094a0b960ba406340a3b963a9a3b898a5a895a87598b395b3a643a543a0726342604264b0b960ba406340))).map Grid.toRows)
private def box23860_24_gram104_run32 : Option (Grid 12) := box23860_24_gram104_run32Rows.map Grid.ofRows
private theorem box23860_24_gram104_run32_eq : (box23860_24_gram104_run0.bind (run row23860Orientation.signs 31 0x63a9a3b8a895a875ba93b983a643a543954364b094a0b960ba406340a3b963a9a3b898a5a895a87598b395b3a643a543a0726342604264b0b960ba406340)) = box23860_24_gram104_run32 := by decide +kernel

private theorem box23860_24_gram104_run : box23860_24_gram102_right.bind (run row23860Orientation.signs 63 0x63a9a3b8a895a875ba93b983a643a543954364b094a0b960ba406340a3b963a9a3b898a5a895a87598b395b3a643a543a0726342604264b0b960ba406340a3b9a3b8a895a87598b395b34253a543a243a043a072604264b0b960ba403240a3b9a0b9a39595b385b34253a543a2436042b3514351b05140519531ba405310) = box23860_24_gram104_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0x63a9a3b8a895a875ba93b983a643a543954364b094a0b960ba406340a3b963a9a3b898a5a895a87598b395b3a643a543a0726342604264b0b960ba406340a3b9a3b8a895a87598b395b34253a543a243a043a072604264b0b960ba403240a3b9a0b9a39595b385b34253a543a2436042b3514351b05140519531ba405310 box23860_24_gram104_run0_eq (box23860_24_gram104_run32_eq)

def box23860_24_gram104 : Tree 12 := .close 63 0x63a9a3b8a895a875ba93b983a643a543954364b094a0b960ba406340a3b963a9a3b898a5a895a87598b395b3a643a543a0726342604264b0b960ba406340a3b9a3b8a895a87598b395b34253a543a243a043a072604264b0b960ba403240a3b9a0b9a39595b385b34253a543a2436042b3514351b05140519531ba405310
private theorem box23860_24_gram104_checked : box23860_24_gram104.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram102_right = true :=
  Tree.checkToFrom_close_eq box23860_24_gram104_run (by decide +kernel)

def box23860_24_gram102 : Tree 12 := .split 42 0xa0b9ba40a0b9a072ba40a0b9a243a372a072b960ba403240a094a243a043a372a07273854253a243a37260427532703294b0324073854253a243a372753243514051954194b091b0b96032407385425354b1b051 0 5 (203290665438914) box23860_24_gram103 box23860_24_gram104
private theorem box23860_24_gram102_checked : box23860_24_gram102.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram101_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram102_run box23860_24_gram102_left_eq box23860_24_gram102_right_eq box23860_24_gram103_checked box23860_24_gram104_checked

private def box23860_24_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram101_right.bind (run row23860Orientation.signs 32 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541ba408430a3b9a0b9a396a243a072954161b0a690ba40a0b9a396a6b094b064b091b0b960ba40a64063403240a0b9a243a372a07263426042ba40a0b97385a243a372a07264b0b960ba404253a243a043a372a07275327032324073854253a243a37260427532324073854253a243a37243514051324061b5425354b1b351b051))).map Grid.toRows)
private def box23860_24_gram105_run0 : Option (Grid 12) := box23860_24_gram105_run0Rows.map Grid.ofRows
private theorem box23860_24_gram105_run0_eq : (box23860_24_gram101_right.bind (run row23860Orientation.signs 32 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541ba408430a3b9a0b9a396a243a072954161b0a690ba40a0b9a396a6b094b064b091b0b960ba40a64063403240a0b9a243a372a07263426042ba40a0b97385a243a372a07264b0b960ba404253a243a043a372a07275327032324073854253a243a37260427532324073854253a243a37243514051324061b5425354b1b351b051)) = box23860_24_gram105_run0 := by decide +kernel

private def box23860_24_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram105_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541ba408430a3b9a0b9a396a243a072954161b0a690ba40a0b9a396a6b094b064b091b0b960ba40a64063403240a0b9a243a372a07263426042ba40a0b97385a243))).map Grid.toRows)
private def box23860_24_gram105_run32 : Option (Grid 12) := box23860_24_gram105_run32Rows.map Grid.ofRows
private theorem box23860_24_gram105_run32_eq : (box23860_24_gram105_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541ba408430a3b9a0b9a396a243a072954161b0a690ba40a0b9a396a6b094b064b091b0b960ba40a64063403240a0b9a243a372a07263426042ba40a0b97385a243)) = box23860_24_gram105_run32 := by decide +kernel

private def box23860_24_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram105_run32.bind (run row23860Orientation.signs 32 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541))).map Grid.toRows)
private def box23860_24_gram105_run64 : Option (Grid 12) := box23860_24_gram105_run64Rows.map Grid.ofRows
private theorem box23860_24_gram105_run64_eq : (box23860_24_gram105_run32.bind (run row23860Orientation.signs 32 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541)) = box23860_24_gram105_run64 := by decide +kernel

private def box23860_24_gram105_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram105_run64.bind (run row23860Orientation.signs 24 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40))).map Grid.toRows)
private def box23860_24_gram105_run96 : Option (Grid 12) := box23860_24_gram105_run96Rows.map Grid.ofRows
private theorem box23860_24_gram105_run96_eq : (box23860_24_gram105_run64.bind (run row23860Orientation.signs 24 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40)) = box23860_24_gram105_run96 := by decide +kernel

private theorem box23860_24_gram105_run : box23860_24_gram101_right.bind (run row23860Orientation.signs 120 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541ba408430a3b9a0b9a396a243a072954161b0a690ba40a0b9a396a6b094b064b091b0b960ba40a64063403240a0b9a243a372a07263426042ba40a0b97385a243a372a07264b0b960ba404253a243a043a372a07275327032324073854253a243a37260427532324073854253a243a37243514051324061b5425354b1b351b051) = box23860_24_gram105_run96 :=
  run_from_eq row23860Orientation.signs 32 88 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541ba408430a3b9a0b9a396a243a072954161b0a690ba40a0b9a396a6b094b064b091b0b960ba40a64063403240a0b9a243a372a07263426042ba40a0b97385a243a372a07264b0b960ba404253a243a043a372a07275327032324073854253a243a37260427532324073854253a243a37243514051324061b5425354b1b351b051 box23860_24_gram105_run0_eq (run_from_eq row23860Orientation.signs 32 56 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541ba408430a3b9a0b9a396a243a072954161b0a690ba40a0b9a396a6b094b064b091b0b960ba40a64063403240a0b9a243a372a07263426042ba40a0b97385a243 box23860_24_gram105_run32_eq (run_from_eq row23860Orientation.signs 32 24 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541 box23860_24_gram105_run64_eq (box23860_24_gram105_run96_eq)))

private def box23860_24_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram105_run96 0 0 0 5 (203290665438914) false).map Grid.toRows)
private def box23860_24_gram105_left : Option (Grid 12) := box23860_24_gram105_leftRows.map Grid.ofRows
private theorem box23860_24_gram105_left_eq : splitChild? row23860Orientation.signs box23860_24_gram105_run96 0 0 0 5 (203290665438914) false = box23860_24_gram105_left := by decide +kernel

private def box23860_24_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram105_run96 0 0 0 5 (203290665438914) true).map Grid.toRows)
private def box23860_24_gram105_right : Option (Grid 12) := box23860_24_gram105_rightRows.map Grid.ofRows
private theorem box23860_24_gram105_right_eq : splitChild? row23860Orientation.signs box23860_24_gram105_run96 0 0 0 5 (203290665438914) true = box23860_24_gram105_right := by decide +kernel

private def box23860_24_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram105_left.bind (run row23860Orientation.signs 29 0x90a88097a087709698a597a5a895a875987580b498b385b38053a543954390436052a5327532b3514351b051405194a07690b9603250b9405310))).map Grid.toRows)
private def box23860_24_gram106_run0 : Option (Grid 12) := box23860_24_gram106_run0Rows.map Grid.ofRows
private theorem box23860_24_gram106_run0_eq : (box23860_24_gram105_left.bind (run row23860Orientation.signs 29 0x90a88097a087709698a597a5a895a875987580b498b385b38053a543954390436052a5327532b3514351b051405194a07690b9603250b9405310)) = box23860_24_gram106_run0 := by decide +kernel

private theorem box23860_24_gram106_run : box23860_24_gram105_left.bind (run row23860Orientation.signs 29 0x90a88097a087709698a597a5a895a875987580b498b385b38053a543954390436052a5327532b3514351b051405194a07690b9603250b9405310) = box23860_24_gram106_run0 :=
  box23860_24_gram106_run0_eq

def box23860_24_gram106 : Tree 12 := .close 29 0x90a88097a087709698a597a5a895a875987580b498b385b38053a543954390436052a5327532b3514351b051405194a07690b9603250b9405310
private theorem box23860_24_gram106_checked : box23860_24_gram106.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram105_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram106_run (by decide +kernel)

private def box23860_24_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram105_right.bind (run row23860Orientation.signs 18 0xa89797a5a8959785a875987598b385b3a5439543a5327532b351435194a0b960b9405310))).map Grid.toRows)
private def box23860_24_gram107_run0 : Option (Grid 12) := box23860_24_gram107_run0Rows.map Grid.ofRows
private theorem box23860_24_gram107_run0_eq : (box23860_24_gram105_right.bind (run row23860Orientation.signs 18 0xa89797a5a8959785a875987598b385b3a5439543a5327532b351435194a0b960b9405310)) = box23860_24_gram107_run0 := by decide +kernel

private theorem box23860_24_gram107_run : box23860_24_gram105_right.bind (run row23860Orientation.signs 18 0xa89797a5a8959785a875987598b385b3a5439543a5327532b351435194a0b960b9405310) = box23860_24_gram107_run0 :=
  box23860_24_gram107_run0_eq

def box23860_24_gram107 : Tree 12 := .close 18 0xa89797a5a8959785a875987598b385b3a5439543a5327532b351435194a0b960b9405310
private theorem box23860_24_gram107_checked : box23860_24_gram107.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram105_right = true :=
  Tree.checkToFrom_close_eq box23860_24_gram107_run (by decide +kernel)

def box23860_24_gram105 : Tree 12 := .split 120 0xa3b9a3b8957697a576a573a5a895a87598b39853a5439543a243904376a2a072a53294b0b9a094a0ba90a690b960ba40a3b9957697a5a5439543a243a043904376a2a0727532b9a094a0a690ba40a640a3408430a3b973a580b4a543a243a072ba408430a3b980b4a243a043a0726541ba408430a3b9a0b9a396a243a072954161b0a690ba40a0b9a396a6b094b064b091b0b960ba40a64063403240a0b9a243a372a07263426042ba40a0b97385a243a372a07264b0b960ba404253a243a043a372a07275327032324073854253a243a37260427532324073854253a243a37243514051324061b5425354b1b351b051 0 5 (203290665438914) box23860_24_gram106 box23860_24_gram107
private theorem box23860_24_gram105_checked : box23860_24_gram105.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram101_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram105_run box23860_24_gram105_left_eq box23860_24_gram105_right_eq box23860_24_gram106_checked box23860_24_gram107_checked

def box23860_24_gram101 : Tree 12 := .split 5 0x84538053435140515310 1 11 (109223788708034) box23860_24_gram102 box23860_24_gram105
private theorem box23860_24_gram101_checked : box23860_24_gram101.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram95_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram101_run box23860_24_gram101_left_eq box23860_24_gram101_right_eq box23860_24_gram102_checked box23860_24_gram105_checked

def box23860_24_gram95 : Tree 12 := .split 2 0xa5b454b1 0 5 (198175498902655) box23860_24_gram96 box23860_24_gram101
theorem box23860_24_gram95_checked : box23860_24_gram95.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram79_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram95_run box23860_24_gram95_left_eq box23860_24_gram95_right_eq box23860_24_gram96_checked box23860_24_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
