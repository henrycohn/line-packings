module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

/-! # Gram checks for row 27970 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_11_gram3_run : box27970_11_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram2_left

private def box27970_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram2_left 0 0 3 11 (-185380471069631) false).map Grid.toRows)
private def box27970_11_gram3_left : Option (Grid 12) := box27970_11_gram3_leftRows.map Grid.ofRows
private theorem box27970_11_gram3_left_eq : splitChild? row27970Orientation.signs box27970_11_gram2_left 0 0 3 11 (-185380471069631) false = box27970_11_gram3_left := by decide +kernel

private def box27970_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram2_left 0 0 3 11 (-185380471069631) true).map Grid.toRows)
private def box27970_11_gram3_right : Option (Grid 12) := box27970_11_gram3_rightRows.map Grid.ofRows
private theorem box27970_11_gram3_right_eq : splitChild? row27970Orientation.signs box27970_11_gram2_left 0 0 3 11 (-185380471069631) true = box27970_11_gram3_right := by decide +kernel

private def box27970_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram3_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_11_gram4_run0 : Option (Grid 12) := box27970_11_gram4_run0Rows.map Grid.ofRows
private theorem box27970_11_gram4_run0_eq : (box27970_11_gram3_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_11_gram4_run0 := by decide +kernel

private theorem box27970_11_gram4_run : box27970_11_gram3_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_11_gram4_run0 :=
  box27970_11_gram4_run0_eq

def box27970_11_gram4 : Tree 12 := .close 1 0xb031
private theorem box27970_11_gram4_checked : box27970_11_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram4_run (by decide +kernel)

private def box27970_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram3_right.bind (run row27970Orientation.signs 4 0xb083809198b391b3))).map Grid.toRows)
private def box27970_11_gram5_run0 : Option (Grid 12) := box27970_11_gram5_run0Rows.map Grid.ofRows
private theorem box27970_11_gram5_run0_eq : (box27970_11_gram3_right.bind (run row27970Orientation.signs 4 0xb083809198b391b3)) = box27970_11_gram5_run0 := by decide +kernel

private theorem box27970_11_gram5_run : box27970_11_gram3_right.bind (run row27970Orientation.signs 4 0xb083809198b391b3) = box27970_11_gram5_run0 :=
  box27970_11_gram5_run0_eq

private def box27970_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram5_run0 0 0 1 11 (44956365320312) false).map Grid.toRows)
private def box27970_11_gram5_left : Option (Grid 12) := box27970_11_gram5_leftRows.map Grid.ofRows
private theorem box27970_11_gram5_left_eq : splitChild? row27970Orientation.signs box27970_11_gram5_run0 0 0 1 11 (44956365320312) false = box27970_11_gram5_left := by decide +kernel

private def box27970_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram5_run0 0 0 1 11 (44956365320312) true).map Grid.toRows)
private def box27970_11_gram5_right : Option (Grid 12) := box27970_11_gram5_rightRows.map Grid.ofRows
private theorem box27970_11_gram5_right_eq : splitChild? row27970Orientation.signs box27970_11_gram5_run0 0 0 1 11 (44956365320312) true = box27970_11_gram5_right := by decide +kernel

private def box27970_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram5_left.bind (run row27970Orientation.signs 29 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a5a39553b180b150b1b451b031))).map Grid.toRows)
private def box27970_11_gram6_run0 : Option (Grid 12) := box27970_11_gram6_run0Rows.map Grid.ofRows
private theorem box27970_11_gram6_run0_eq : (box27970_11_gram5_left.bind (run row27970Orientation.signs 29 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a5a39553b180b150b1b451b031)) = box27970_11_gram6_run0 := by decide +kernel

private theorem box27970_11_gram6_run : box27970_11_gram5_left.bind (run row27970Orientation.signs 29 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a5a39553b180b150b1b451b031) = box27970_11_gram6_run0 :=
  box27970_11_gram6_run0_eq

private def box27970_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram6_run0 0 0 3 11 (-173960149593593) false).map Grid.toRows)
private def box27970_11_gram6_left : Option (Grid 12) := box27970_11_gram6_leftRows.map Grid.ofRows
private theorem box27970_11_gram6_left_eq : splitChild? row27970Orientation.signs box27970_11_gram6_run0 0 0 3 11 (-173960149593593) false = box27970_11_gram6_left := by decide +kernel

private def box27970_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram6_run0 0 0 3 11 (-173960149593593) true).map Grid.toRows)
private def box27970_11_gram6_right : Option (Grid 12) := box27970_11_gram6_rightRows.map Grid.ofRows
private theorem box27970_11_gram6_right_eq : splitChild? row27970Orientation.signs box27970_11_gram6_run0 0 0 3 11 (-173960149593593) true = box27970_11_gram6_right := by decide +kernel

private def box27970_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram6_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_11_gram7_run0 : Option (Grid 12) := box27970_11_gram7_run0Rows.map Grid.ofRows
private theorem box27970_11_gram7_run0_eq : (box27970_11_gram6_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_11_gram7_run0 := by decide +kernel

private theorem box27970_11_gram7_run : box27970_11_gram6_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_11_gram7_run0 :=
  box27970_11_gram7_run0_eq

def box27970_11_gram7 : Tree 12 := .close 1 0xb031
private theorem box27970_11_gram7_checked : box27970_11_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram7_run (by decide +kernel)

private def box27970_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram6_right.bind (run row27970Orientation.signs 32 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53645196baa3b963b961b3ba63ba5396baa3b963b9ba63ba5396baa3b963b996a561b465b3ba63ba5360b26451a3b963b996a565b3ba63ba53b26194b0a3b963b996a561b465b361b39083ba63ba538031a3b963b964b596a565b381939183ba6363b996a598b365b391b3b083ba53))).map Grid.toRows)
private def box27970_11_gram8_run0 : Option (Grid 12) := box27970_11_gram8_run0Rows.map Grid.ofRows
private theorem box27970_11_gram8_run0_eq : (box27970_11_gram6_right.bind (run row27970Orientation.signs 32 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53645196baa3b963b961b3ba63ba5396baa3b963b9ba63ba5396baa3b963b996a561b465b3ba63ba5360b26451a3b963b996a565b3ba63ba53b26194b0a3b963b996a561b465b361b39083ba63ba538031a3b963b964b596a565b381939183ba6363b996a598b365b391b3b083ba53)) = box27970_11_gram8_run0 := by decide +kernel

private def box27970_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram8_run0.bind (run row27970Orientation.signs 32 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53645196baa3b963b961b3ba63ba5396baa3b963b9ba63ba5396baa3b963b996a561b465b3ba63ba5360b26451a3b9))).map Grid.toRows)
private def box27970_11_gram8_run32 : Option (Grid 12) := box27970_11_gram8_run32Rows.map Grid.ofRows
private theorem box27970_11_gram8_run32_eq : (box27970_11_gram8_run0.bind (run row27970Orientation.signs 32 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53645196baa3b963b961b3ba63ba5396baa3b963b9ba63ba5396baa3b963b996a561b465b3ba63ba5360b26451a3b9)) = box27970_11_gram8_run32 := by decide +kernel

private def box27970_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram8_run32.bind (run row27970Orientation.signs 32 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b9))).map Grid.toRows)
private def box27970_11_gram8_run64 : Option (Grid 12) := box27970_11_gram8_run64Rows.map Grid.ofRows
private theorem box27970_11_gram8_run64_eq : (box27970_11_gram8_run32.bind (run row27970Orientation.signs 32 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b9)) = box27970_11_gram8_run64 := by decide +kernel

private def box27970_11_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram8_run64.bind (run row27970Orientation.signs 32 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b6))).map Grid.toRows)
private def box27970_11_gram8_run96 : Option (Grid 12) := box27970_11_gram8_run96Rows.map Grid.ofRows
private theorem box27970_11_gram8_run96_eq : (box27970_11_gram8_run64.bind (run row27970Orientation.signs 32 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b6)) = box27970_11_gram8_run96 := by decide +kernel

private def box27970_11_gram8_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram8_run96.bind (run row27970Orientation.signs 3 0x96baa3b963b9))).map Grid.toRows)
private def box27970_11_gram8_run128 : Option (Grid 12) := box27970_11_gram8_run128Rows.map Grid.ofRows
private theorem box27970_11_gram8_run128_eq : (box27970_11_gram8_run96.bind (run row27970Orientation.signs 3 0x96baa3b963b9)) = box27970_11_gram8_run128 := by decide +kernel

private theorem box27970_11_gram8_run : box27970_11_gram6_right.bind (run row27970Orientation.signs 131 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53645196baa3b963b961b3ba63ba5396baa3b963b9ba63ba5396baa3b963b996a561b465b3ba63ba5360b26451a3b963b996a565b3ba63ba53b26194b0a3b963b996a561b465b361b39083ba63ba538031a3b963b964b596a565b381939183ba6363b996a598b365b391b3b083ba53) = box27970_11_gram8_run128 :=
  run_from_eq row27970Orientation.signs 32 99 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53645196baa3b963b961b3ba63ba5396baa3b963b9ba63ba5396baa3b963b996a561b465b3ba63ba5360b26451a3b963b996a565b3ba63ba53b26194b0a3b963b996a561b465b361b39083ba63ba538031a3b963b964b596a565b381939183ba6363b996a598b365b391b3b083ba53 box27970_11_gram8_run0_eq (run_from_eq row27970Orientation.signs 32 67 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53645196baa3b963b961b3ba63ba5396baa3b963b9ba63ba5396baa3b963b996a561b465b3ba63ba5360b26451a3b9 box27970_11_gram8_run32_eq (run_from_eq row27970Orientation.signs 32 35 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b9 box27970_11_gram8_run64_eq (run_from_eq row27970Orientation.signs 32 3 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b6 box27970_11_gram8_run96_eq (box27970_11_gram8_run128_eq))))

private def box27970_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram8_run128 0 0 1 11 (35226167862705) false).map Grid.toRows)
private def box27970_11_gram8_left : Option (Grid 12) := box27970_11_gram8_leftRows.map Grid.ofRows
private theorem box27970_11_gram8_left_eq : splitChild? row27970Orientation.signs box27970_11_gram8_run128 0 0 1 11 (35226167862705) false = box27970_11_gram8_left := by decide +kernel

private def box27970_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram8_run128 0 0 1 11 (35226167862705) true).map Grid.toRows)
private def box27970_11_gram8_right : Option (Grid 12) := box27970_11_gram8_rightRows.map Grid.ofRows
private theorem box27970_11_gram8_right_eq : splitChild? row27970Orientation.signs box27970_11_gram8_run128 0 0 1 11 (35226167862705) true = box27970_11_gram8_right := by decide +kernel

private def box27970_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram8_left.bind (run row27970Orientation.signs 32 0x928198718271972192505240823042302130321043b652b621b692a632a663b471b497a461b380b350a3a062a7b164b153b143b1a2b150b140b1b781b261b451b031a1b094a0ba9021303210))).map Grid.toRows)
private def box27970_11_gram9_run0 : Option (Grid 12) := box27970_11_gram9_run0Rows.map Grid.ofRows
private theorem box27970_11_gram9_run0_eq : (box27970_11_gram8_left.bind (run row27970Orientation.signs 32 0x928198718271972192505240823042302130321043b652b621b692a632a663b471b497a461b380b350a3a062a7b164b153b143b1a2b150b140b1b781b261b451b031a1b094a0ba9021303210)) = box27970_11_gram9_run0 := by decide +kernel

private def box27970_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram9_run0.bind (run row27970Orientation.signs 6 0x928198718271972192505240))).map Grid.toRows)
private def box27970_11_gram9_run32 : Option (Grid 12) := box27970_11_gram9_run32Rows.map Grid.ofRows
private theorem box27970_11_gram9_run32_eq : (box27970_11_gram9_run0.bind (run row27970Orientation.signs 6 0x928198718271972192505240)) = box27970_11_gram9_run32 := by decide +kernel

private theorem box27970_11_gram9_run : box27970_11_gram8_left.bind (run row27970Orientation.signs 38 0x928198718271972192505240823042302130321043b652b621b692a632a663b471b497a461b380b350a3a062a7b164b153b143b1a2b150b140b1b781b261b451b031a1b094a0ba9021303210) = box27970_11_gram9_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x928198718271972192505240823042302130321043b652b621b692a632a663b471b497a461b380b350a3a062a7b164b153b143b1a2b150b140b1b781b261b451b031a1b094a0ba9021303210 box27970_11_gram9_run0_eq (box27970_11_gram9_run32_eq)

def box27970_11_gram9 : Tree 12 := .close 38 0x928198718271972192505240823042302130321043b652b621b692a632a663b471b497a461b380b350a3a062a7b164b153b143b1a2b150b140b1b781b261b451b031a1b094a0ba9021303210
private theorem box27970_11_gram9_checked : box27970_11_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram9_run (by decide +kernel)

private def box27970_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram8_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_11_gram10_run0 : Option (Grid 12) := box27970_11_gram10_run0Rows.map Grid.ofRows
private theorem box27970_11_gram10_run0_eq : (box27970_11_gram8_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_11_gram10_run0 := by decide +kernel

private theorem box27970_11_gram10_run : box27970_11_gram8_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_11_gram10_run0 :=
  box27970_11_gram10_run0_eq

def box27970_11_gram10 : Tree 12 := .close 1 0xb031
private theorem box27970_11_gram10_checked : box27970_11_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram10_run (by decide +kernel)

def box27970_11_gram8 : Tree 12 := .split 131 0x96baa3b963b960a9a1b621b661b3ba63a062a2b1a1b0ba902130321096baa3b963b960b9a1b621b661b3ba6360b2a062a2b1b261ba902130321096baa3b963b960b9a1b621b661b461b3ba6360b2a062a2b1b2616451ba902130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53a05360b2a062a2b1b26164512130321096baa3b963b960b9a1b621b661b465b361b3ba63ba53645196baa3b963b961b3ba63ba5396baa3b963b9ba63ba5396baa3b963b996a561b465b3ba63ba5360b26451a3b963b996a565b3ba63ba53b26194b0a3b963b996a561b465b361b39083ba63ba538031a3b963b964b596a565b381939183ba6363b996a598b365b391b3b083ba53 1 11 (35226167862705) box27970_11_gram9 box27970_11_gram10
private theorem box27970_11_gram8_checked : box27970_11_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram8_run box27970_11_gram8_left_eq box27970_11_gram8_right_eq box27970_11_gram9_checked box27970_11_gram10_checked

def box27970_11_gram6 : Tree 12 := .split 29 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a5a39553b180b150b1b451b031 3 11 (-173960149593593) box27970_11_gram7 box27970_11_gram8
private theorem box27970_11_gram6_checked : box27970_11_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram6_run box27970_11_gram6_left_eq box27970_11_gram6_right_eq box27970_11_gram7_checked box27970_11_gram8_checked

private def box27970_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram5_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_11_gram11_run0 : Option (Grid 12) := box27970_11_gram11_run0Rows.map Grid.ofRows
private theorem box27970_11_gram11_run0_eq : (box27970_11_gram5_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_11_gram11_run0 := by decide +kernel

private theorem box27970_11_gram11_run : box27970_11_gram5_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_11_gram11_run0 :=
  box27970_11_gram11_run0_eq

def box27970_11_gram11 : Tree 12 := .close 1 0xb031
private theorem box27970_11_gram11_checked : box27970_11_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram11_run (by decide +kernel)

def box27970_11_gram5 : Tree 12 := .split 4 0xb083809198b391b3 1 11 (44956365320312) box27970_11_gram6 box27970_11_gram11
private theorem box27970_11_gram5_checked : box27970_11_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram5_run box27970_11_gram5_left_eq box27970_11_gram5_right_eq box27970_11_gram6_checked box27970_11_gram11_checked

def box27970_11_gram3 : Tree 12 := .split 0 0x0 3 11 (-185380471069631) box27970_11_gram4 box27970_11_gram5
theorem box27970_11_gram3_checked : box27970_11_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram3_run box27970_11_gram3_left_eq box27970_11_gram3_right_eq box27970_11_gram4_checked box27970_11_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
