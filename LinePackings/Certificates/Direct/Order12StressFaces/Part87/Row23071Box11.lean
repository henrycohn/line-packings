module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box23071_11_start : Option (Grid 12) := box23071_11_startRows.map Grid.ofRows
private theorem box23071_11_start_eq : (some (angleStart row23071Pattern row23071Cuts (209329421742506, 209698857649439))) = box23071_11_start := by decide +kernel

private def box23071_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_start.bind (run row23071Orientation.signs 17 0x7385b1857185a9648051502164902130321064a985b7a58797a62185b27576a2a062))).map Grid.toRows)
private def box23071_11_gram0_run0 : Option (Grid 12) := box23071_11_gram0_run0Rows.map Grid.ofRows
private theorem box23071_11_gram0_run0_eq : (box23071_11_start.bind (run row23071Orientation.signs 17 0x7385b1857185a9648051502164902130321064a985b7a58797a62185b27576a2a062)) = box23071_11_gram0_run0 := by decide +kernel

private theorem box23071_11_gram0_run : box23071_11_start.bind (run row23071Orientation.signs 17 0x7385b1857185a9648051502164902130321064a985b7a58797a62185b27576a2a062) = box23071_11_gram0_run0 :=
  box23071_11_gram0_run0_eq

private def box23071_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram0_run0 0 0 0 7 (141232035525505) false).map Grid.toRows)
private def box23071_11_gram0_left : Option (Grid 12) := box23071_11_gram0_leftRows.map Grid.ofRows
private theorem box23071_11_gram0_left_eq : splitChild? row23071Orientation.signs box23071_11_gram0_run0 0 0 0 7 (141232035525505) false = box23071_11_gram0_left := by decide +kernel

private def box23071_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram0_run0 0 0 0 7 (141232035525505) true).map Grid.toRows)
private def box23071_11_gram0_right : Option (Grid 12) := box23071_11_gram0_rightRows.map Grid.ofRows
private theorem box23071_11_gram0_right_eq : splitChild? row23071Orientation.signs box23071_11_gram0_run0 0 0 0 7 (141232035525505) true = box23071_11_gram0_right := by decide +kernel

private def box23071_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram0_left.bind (run row23071Orientation.signs 26 0x73203210b4a7a0642153607270626490746071302130321076a26072a253215376a221303210b487a25321535021746021303210))).map Grid.toRows)
private def box23071_11_gram1_run0 : Option (Grid 12) := box23071_11_gram1_run0Rows.map Grid.ofRows
private theorem box23071_11_gram1_run0_eq : (box23071_11_gram0_left.bind (run row23071Orientation.signs 26 0x73203210b4a7a0642153607270626490746071302130321076a26072a253215376a221303210b487a25321535021746021303210)) = box23071_11_gram1_run0 := by decide +kernel

private theorem box23071_11_gram1_run : box23071_11_gram0_left.bind (run row23071Orientation.signs 26 0x73203210b4a7a0642153607270626490746071302130321076a26072a253215376a221303210b487a25321535021746021303210) = box23071_11_gram1_run0 :=
  box23071_11_gram1_run0_eq

private def box23071_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram1_run0 0 0 2 11 (97753605639841) false).map Grid.toRows)
private def box23071_11_gram1_left : Option (Grid 12) := box23071_11_gram1_leftRows.map Grid.ofRows
private theorem box23071_11_gram1_left_eq : splitChild? row23071Orientation.signs box23071_11_gram1_run0 0 0 2 11 (97753605639841) false = box23071_11_gram1_left := by decide +kernel

private def box23071_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram1_run0 0 0 2 11 (97753605639841) true).map Grid.toRows)
private def box23071_11_gram1_right : Option (Grid 12) := box23071_11_gram1_rightRows.map Grid.ofRows
private theorem box23071_11_gram1_right_eq : splitChild? row23071Orientation.signs box23071_11_gram1_run0 0 0 2 11 (97753605639841) true = box23071_11_gram1_right := by decide +kernel

private theorem box23071_11_gram2_run : box23071_11_gram1_left.bind (run row23071Orientation.signs 0 0x0) = box23071_11_gram1_left :=
  run_from_zero row23071Orientation.signs 0 box23071_11_gram1_left

private def box23071_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram1_left 0 0 0 7 (106998966282546) false).map Grid.toRows)
private def box23071_11_gram2_left : Option (Grid 12) := box23071_11_gram2_leftRows.map Grid.ofRows
private theorem box23071_11_gram2_left_eq : splitChild? row23071Orientation.signs box23071_11_gram1_left 0 0 0 7 (106998966282546) false = box23071_11_gram2_left := by decide +kernel

private def box23071_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram1_left 0 0 0 7 (106998966282546) true).map Grid.toRows)
private def box23071_11_gram2_right : Option (Grid 12) := box23071_11_gram2_rightRows.map Grid.ofRows
private theorem box23071_11_gram2_right_eq : splitChild? row23071Orientation.signs box23071_11_gram1_left 0 0 0 7 (106998966282546) true = box23071_11_gram2_right := by decide +kernel

private def box23071_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram2_left.bind (run row23071Orientation.signs 4 0x7031713073207310))).map Grid.toRows)
private def box23071_11_gram3_run0 : Option (Grid 12) := box23071_11_gram3_run0Rows.map Grid.ofRows
private theorem box23071_11_gram3_run0_eq : (box23071_11_gram2_left.bind (run row23071Orientation.signs 4 0x7031713073207310)) = box23071_11_gram3_run0 := by decide +kernel

private theorem box23071_11_gram3_run : box23071_11_gram2_left.bind (run row23071Orientation.signs 4 0x7031713073207310) = box23071_11_gram3_run0 :=
  box23071_11_gram3_run0_eq

def box23071_11_gram3 : Tree 12 := .close 4 0x7031713073207310
private theorem box23071_11_gram3_checked : box23071_11_gram3.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box23071_11_gram3_run (by decide +kernel)

private def box23071_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram2_right.bind (run row23071Orientation.signs 32 0x321032b721b57385b173217373b2b372b352537173517130321071b821b57385b175b273b372b352758153717351713021303210b18721b573855371735171302130b1877385537173517130))).map Grid.toRows)
private def box23071_11_gram4_run0 : Option (Grid 12) := box23071_11_gram4_run0Rows.map Grid.ofRows
private theorem box23071_11_gram4_run0_eq : (box23071_11_gram2_right.bind (run row23071Orientation.signs 32 0x321032b721b57385b173217373b2b372b352537173517130321071b821b57385b175b273b372b352758153717351713021303210b18721b573855371735171302130b1877385537173517130)) = box23071_11_gram4_run0 := by decide +kernel

private def box23071_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram4_run0.bind (run row23071Orientation.signs 6 0x321032b721b57385b1732173))).map Grid.toRows)
private def box23071_11_gram4_run32 : Option (Grid 12) := box23071_11_gram4_run32Rows.map Grid.ofRows
private theorem box23071_11_gram4_run32_eq : (box23071_11_gram4_run0.bind (run row23071Orientation.signs 6 0x321032b721b57385b1732173)) = box23071_11_gram4_run32 := by decide +kernel

private theorem box23071_11_gram4_run : box23071_11_gram2_right.bind (run row23071Orientation.signs 38 0x321032b721b57385b173217373b2b372b352537173517130321071b821b57385b175b273b372b352758153717351713021303210b18721b573855371735171302130b1877385537173517130) = box23071_11_gram4_run32 :=
  run_from_eq row23071Orientation.signs 32 6 0x321032b721b57385b173217373b2b372b352537173517130321071b821b57385b175b273b372b352758153717351713021303210b18721b573855371735171302130b1877385537173517130 box23071_11_gram4_run0_eq (box23071_11_gram4_run32_eq)

def box23071_11_gram4 : Tree 12 := .close 38 0x321032b721b57385b173217373b2b372b352537173517130321071b821b57385b175b273b372b352758153717351713021303210b18721b573855371735171302130b1877385537173517130
private theorem box23071_11_gram4_checked : box23071_11_gram4.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram4_run (by decide +kernel)

def box23071_11_gram2 : Tree 12 := .split 0 0x0 0 7 (106998966282546) box23071_11_gram3 box23071_11_gram4
private theorem box23071_11_gram2_checked : box23071_11_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box23071_11_gram2_run box23071_11_gram2_left_eq box23071_11_gram2_right_eq box23071_11_gram3_checked box23071_11_gram4_checked

private def box23071_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram1_right.bind (run row23071Orientation.signs 17 0xb96464b0b9a0b470a94074baa0b7b4a7a087807274b0b960b460b94082b7b072b052))).map Grid.toRows)
private def box23071_11_gram5_run0 : Option (Grid 12) := box23071_11_gram5_run0Rows.map Grid.ofRows
private theorem box23071_11_gram5_run0_eq : (box23071_11_gram1_right.bind (run row23071Orientation.signs 17 0xb96464b0b9a0b470a94074baa0b7b4a7a087807274b0b960b460b94082b7b072b052)) = box23071_11_gram5_run0 := by decide +kernel

private theorem box23071_11_gram5_run : box23071_11_gram1_right.bind (run row23071Orientation.signs 17 0xb96464b0b9a0b470a94074baa0b7b4a7a087807274b0b960b460b94082b7b072b052) = box23071_11_gram5_run0 :=
  box23071_11_gram5_run0_eq

def box23071_11_gram5 : Tree 12 := .close 17 0xb96464b0b9a0b470a94074baa0b7b4a7a087807274b0b960b460b94082b7b072b052
private theorem box23071_11_gram5_checked : box23071_11_gram5.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram5_run (by decide +kernel)

def box23071_11_gram1 : Tree 12 := .split 26 0x73203210b4a7a0642153607270626490746071302130321076a26072a253215376a221303210b487a25321535021746021303210 2 11 (97753605639841) box23071_11_gram2 box23071_11_gram5
private theorem box23071_11_gram1_checked : box23071_11_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23071_11_gram1_run box23071_11_gram1_left_eq box23071_11_gram1_right_eq box23071_11_gram2_checked box23071_11_gram5_checked

private def box23071_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram0_right.bind (run row23071Orientation.signs 19 0x21303210215321303210a2532153502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23071_11_gram6_run0 : Option (Grid 12) := box23071_11_gram6_run0Rows.map Grid.ofRows
private theorem box23071_11_gram6_run0_eq : (box23071_11_gram0_right.bind (run row23071Orientation.signs 19 0x21303210215321303210a2532153502121303210215321303210215321303210215321303210)) = box23071_11_gram6_run0 := by decide +kernel

private theorem box23071_11_gram6_run : box23071_11_gram0_right.bind (run row23071Orientation.signs 19 0x21303210215321303210a2532153502121303210215321303210215321303210215321303210) = box23071_11_gram6_run0 :=
  box23071_11_gram6_run0_eq

private def box23071_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram6_run0 0 0 2 11 (97753605639841) false).map Grid.toRows)
private def box23071_11_gram6_left : Option (Grid 12) := box23071_11_gram6_leftRows.map Grid.ofRows
private theorem box23071_11_gram6_left_eq : splitChild? row23071Orientation.signs box23071_11_gram6_run0 0 0 2 11 (97753605639841) false = box23071_11_gram6_left := by decide +kernel

private def box23071_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram6_run0 0 0 2 11 (97753605639841) true).map Grid.toRows)
private def box23071_11_gram6_right : Option (Grid 12) := box23071_11_gram6_rightRows.map Grid.ofRows
private theorem box23071_11_gram6_right_eq : splitChild? row23071Orientation.signs box23071_11_gram6_run0 0 0 2 11 (97753605639841) true = box23071_11_gram6_right := by decide +kernel

private def box23071_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram6_left.bind (run row23071Orientation.signs 1 0xb062))).map Grid.toRows)
private def box23071_11_gram7_run0 : Option (Grid 12) := box23071_11_gram7_run0Rows.map Grid.ofRows
private theorem box23071_11_gram7_run0_eq : (box23071_11_gram6_left.bind (run row23071Orientation.signs 1 0xb062)) = box23071_11_gram7_run0 := by decide +kernel

private theorem box23071_11_gram7_run : box23071_11_gram6_left.bind (run row23071Orientation.signs 1 0xb062) = box23071_11_gram7_run0 :=
  box23071_11_gram7_run0_eq

private def box23071_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram7_run0 0 0 0 7 (175465446587472) false).map Grid.toRows)
private def box23071_11_gram7_left : Option (Grid 12) := box23071_11_gram7_leftRows.map Grid.ofRows
private theorem box23071_11_gram7_left_eq : splitChild? row23071Orientation.signs box23071_11_gram7_run0 0 0 0 7 (175465446587472) false = box23071_11_gram7_left := by decide +kernel

private def box23071_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram7_run0 0 0 0 7 (175465446587472) true).map Grid.toRows)
private def box23071_11_gram7_right : Option (Grid 12) := box23071_11_gram7_rightRows.map Grid.ofRows
private theorem box23071_11_gram7_right_eq : splitChild? row23071Orientation.signs box23071_11_gram7_run0 0 0 0 7 (175465446587472) true = box23071_11_gram7_right := by decide +kernel

private def box23071_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram7_left.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_11_gram8_run0 : Option (Grid 12) := box23071_11_gram8_run0Rows.map Grid.ofRows
private theorem box23071_11_gram8_run0_eq : (box23071_11_gram7_left.bind (run row23071Orientation.signs 1 0xb072)) = box23071_11_gram8_run0 := by decide +kernel

private theorem box23071_11_gram8_run : box23071_11_gram7_left.bind (run row23071Orientation.signs 1 0xb072) = box23071_11_gram8_run0 :=
  box23071_11_gram8_run0_eq

private def box23071_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram8_run0 0 0 2 11 (63814988796721) false).map Grid.toRows)
private def box23071_11_gram8_left : Option (Grid 12) := box23071_11_gram8_leftRows.map Grid.ofRows
private theorem box23071_11_gram8_left_eq : splitChild? row23071Orientation.signs box23071_11_gram8_run0 0 0 2 11 (63814988796721) false = box23071_11_gram8_left := by decide +kernel

private def box23071_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram8_run0 0 0 2 11 (63814988796721) true).map Grid.toRows)
private def box23071_11_gram8_right : Option (Grid 12) := box23071_11_gram8_rightRows.map Grid.ofRows
private theorem box23071_11_gram8_right_eq : splitChild? row23071Orientation.signs box23071_11_gram8_run0 0 0 2 11 (63814988796721) true = box23071_11_gram8_right := by decide +kernel

private def box23071_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram8_left.bind (run row23071Orientation.signs 1 0x65b2))).map Grid.toRows)
private def box23071_11_gram9_run0 : Option (Grid 12) := box23071_11_gram9_run0Rows.map Grid.ofRows
private theorem box23071_11_gram9_run0_eq : (box23071_11_gram8_left.bind (run row23071Orientation.signs 1 0x65b2)) = box23071_11_gram9_run0 := by decide +kernel

private theorem box23071_11_gram9_run : box23071_11_gram8_left.bind (run row23071Orientation.signs 1 0x65b2) = box23071_11_gram9_run0 :=
  box23071_11_gram9_run0_eq

def box23071_11_gram9 : Tree 12 := .close 1 0x65b2
private theorem box23071_11_gram9_checked : box23071_11_gram9.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box23071_11_gram9_run (by decide +kernel)

private def box23071_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram8_right.bind (run row23071Orientation.signs 27 0x312021a661a4a164a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a287218582b782a782baa2b7a27373b8b37085b775b2b052))).map Grid.toRows)
private def box23071_11_gram10_run0 : Option (Grid 12) := box23071_11_gram10_run0Rows.map Grid.ofRows
private theorem box23071_11_gram10_run0_eq : (box23071_11_gram8_right.bind (run row23071Orientation.signs 27 0x312021a661a4a164a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a287218582b782a782baa2b7a27373b8b37085b775b2b052)) = box23071_11_gram10_run0 := by decide +kernel

private theorem box23071_11_gram10_run : box23071_11_gram8_right.bind (run row23071Orientation.signs 27 0x312021a661a4a164a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a287218582b782a782baa2b7a27373b8b37085b775b2b052) = box23071_11_gram10_run0 :=
  box23071_11_gram10_run0_eq

def box23071_11_gram10 : Tree 12 := .close 27 0x312021a661a4a164a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a287218582b782a782baa2b7a27373b8b37085b775b2b052
private theorem box23071_11_gram10_checked : box23071_11_gram10.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram10_run (by decide +kernel)

def box23071_11_gram8 : Tree 12 := .split 1 0xb072 2 11 (63814988796721) box23071_11_gram9 box23071_11_gram10
private theorem box23071_11_gram8_checked : box23071_11_gram8.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box23071_11_gram8_run box23071_11_gram8_left_eq box23071_11_gram8_right_eq box23071_11_gram9_checked box23071_11_gram10_checked

private def box23071_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram7_right.bind (run row23071Orientation.signs 4 0xa087713073207120))).map Grid.toRows)
private def box23071_11_gram11_run0 : Option (Grid 12) := box23071_11_gram11_run0Rows.map Grid.ofRows
private theorem box23071_11_gram11_run0_eq : (box23071_11_gram7_right.bind (run row23071Orientation.signs 4 0xa087713073207120)) = box23071_11_gram11_run0 := by decide +kernel

private theorem box23071_11_gram11_run : box23071_11_gram7_right.bind (run row23071Orientation.signs 4 0xa087713073207120) = box23071_11_gram11_run0 :=
  box23071_11_gram11_run0_eq

private def box23071_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram11_run0 0 0 2 11 (63814988796721) false).map Grid.toRows)
private def box23071_11_gram11_left : Option (Grid 12) := box23071_11_gram11_leftRows.map Grid.ofRows
private theorem box23071_11_gram11_left_eq : splitChild? row23071Orientation.signs box23071_11_gram11_run0 0 0 2 11 (63814988796721) false = box23071_11_gram11_left := by decide +kernel

private def box23071_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram11_run0 0 0 2 11 (63814988796721) true).map Grid.toRows)
private def box23071_11_gram11_right : Option (Grid 12) := box23071_11_gram11_rightRows.map Grid.ofRows
private theorem box23071_11_gram11_right_eq : splitChild? row23071Orientation.signs box23071_11_gram11_run0 0 0 2 11 (63814988796721) true = box23071_11_gram11_right := by decide +kernel

private def box23071_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram11_left.bind (run row23071Orientation.signs 1 0x65b2))).map Grid.toRows)
private def box23071_11_gram12_run0 : Option (Grid 12) := box23071_11_gram12_run0Rows.map Grid.ofRows
private theorem box23071_11_gram12_run0_eq : (box23071_11_gram11_left.bind (run row23071Orientation.signs 1 0x65b2)) = box23071_11_gram12_run0 := by decide +kernel

private theorem box23071_11_gram12_run : box23071_11_gram11_left.bind (run row23071Orientation.signs 1 0x65b2) = box23071_11_gram12_run0 :=
  box23071_11_gram12_run0_eq

def box23071_11_gram12 : Tree 12 := .close 1 0x65b2
private theorem box23071_11_gram12_checked : box23071_11_gram12.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box23071_11_gram12_run (by decide +kernel)

private def box23071_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram11_right.bind (run row23071Orientation.signs 32 0xb78373b2b3a2a382b352537171203210b2a882a7a2877385218571b2b17285325371813021307120321082b721b780b782a7a287b187b0877185b17571b2b152823081302130b1207120321080b782a7b08721b5a253b05250212130b120321080baa5b785b7a0b721b5b17575b2b072b052))).map Grid.toRows)
private def box23071_11_gram13_run0 : Option (Grid 12) := box23071_11_gram13_run0Rows.map Grid.ofRows
private theorem box23071_11_gram13_run0_eq : (box23071_11_gram11_right.bind (run row23071Orientation.signs 32 0xb78373b2b3a2a382b352537171203210b2a882a7a2877385218571b2b17285325371813021307120321082b721b780b782a7a287b187b0877185b17571b2b152823081302130b1207120321080b782a7b08721b5a253b05250212130b120321080baa5b785b7a0b721b5b17575b2b072b052)) = box23071_11_gram13_run0 := by decide +kernel

private def box23071_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram13_run0.bind (run row23071Orientation.signs 25 0xb78373b2b3a2a382b352537171203210b2a882a7a2877385218571b2b17285325371813021307120321082b721b780b782a7))).map Grid.toRows)
private def box23071_11_gram13_run32 : Option (Grid 12) := box23071_11_gram13_run32Rows.map Grid.ofRows
private theorem box23071_11_gram13_run32_eq : (box23071_11_gram13_run0.bind (run row23071Orientation.signs 25 0xb78373b2b3a2a382b352537171203210b2a882a7a2877385218571b2b17285325371813021307120321082b721b780b782a7)) = box23071_11_gram13_run32 := by decide +kernel

private theorem box23071_11_gram13_run : box23071_11_gram11_right.bind (run row23071Orientation.signs 57 0xb78373b2b3a2a382b352537171203210b2a882a7a2877385218571b2b17285325371813021307120321082b721b780b782a7a287b187b0877185b17571b2b152823081302130b1207120321080b782a7b08721b5a253b05250212130b120321080baa5b785b7a0b721b5b17575b2b072b052) = box23071_11_gram13_run32 :=
  run_from_eq row23071Orientation.signs 32 25 0xb78373b2b3a2a382b352537171203210b2a882a7a2877385218571b2b17285325371813021307120321082b721b780b782a7a287b187b0877185b17571b2b152823081302130b1207120321080b782a7b08721b5a253b05250212130b120321080baa5b785b7a0b721b5b17575b2b072b052 box23071_11_gram13_run0_eq (box23071_11_gram13_run32_eq)

def box23071_11_gram13 : Tree 12 := .close 57 0xb78373b2b3a2a382b352537171203210b2a882a7a2877385218571b2b17285325371813021307120321082b721b780b782a7a287b187b0877185b17571b2b152823081302130b1207120321080b782a7b08721b5a253b05250212130b120321080baa5b785b7a0b721b5b17575b2b072b052
private theorem box23071_11_gram13_checked : box23071_11_gram13.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram13_run (by decide +kernel)

def box23071_11_gram11 : Tree 12 := .split 4 0xa087713073207120 2 11 (63814988796721) box23071_11_gram12 box23071_11_gram13
private theorem box23071_11_gram11_checked : box23071_11_gram11.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box23071_11_gram11_run box23071_11_gram11_left_eq box23071_11_gram11_right_eq box23071_11_gram12_checked box23071_11_gram13_checked

def box23071_11_gram7 : Tree 12 := .split 1 0xb062 0 7 (175465446587472) box23071_11_gram8 box23071_11_gram11
private theorem box23071_11_gram7_checked : box23071_11_gram7.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box23071_11_gram7_run box23071_11_gram7_left_eq box23071_11_gram7_right_eq box23071_11_gram8_checked box23071_11_gram11_checked

private def box23071_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram6_right.bind (run row23071Orientation.signs 1 0x82b7))).map Grid.toRows)
private def box23071_11_gram14_run0 : Option (Grid 12) := box23071_11_gram14_run0Rows.map Grid.ofRows
private theorem box23071_11_gram14_run0_eq : (box23071_11_gram6_right.bind (run row23071Orientation.signs 1 0x82b7)) = box23071_11_gram14_run0 := by decide +kernel

private theorem box23071_11_gram14_run : box23071_11_gram6_right.bind (run row23071Orientation.signs 1 0x82b7) = box23071_11_gram14_run0 :=
  box23071_11_gram14_run0_eq

private def box23071_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram14_run0 0 0 0 7 (175465446587472) false).map Grid.toRows)
private def box23071_11_gram14_left : Option (Grid 12) := box23071_11_gram14_leftRows.map Grid.ofRows
private theorem box23071_11_gram14_left_eq : splitChild? row23071Orientation.signs box23071_11_gram14_run0 0 0 0 7 (175465446587472) false = box23071_11_gram14_left := by decide +kernel

private def box23071_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram14_run0 0 0 0 7 (175465446587472) true).map Grid.toRows)
private def box23071_11_gram14_right : Option (Grid 12) := box23071_11_gram14_rightRows.map Grid.ofRows
private theorem box23071_11_gram14_right_eq : splitChild? row23071Orientation.signs box23071_11_gram14_run0 0 0 0 7 (175465446587472) true = box23071_11_gram14_right := by decide +kernel

private theorem box23071_11_gram15_run : box23071_11_gram14_left.bind (run row23071Orientation.signs 0 0x0) = box23071_11_gram14_left :=
  run_from_zero row23071Orientation.signs 0 box23071_11_gram14_left

private def box23071_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram14_left 0 0 2 11 (131692222482960) false).map Grid.toRows)
private def box23071_11_gram15_left : Option (Grid 12) := box23071_11_gram15_leftRows.map Grid.ofRows
private theorem box23071_11_gram15_left_eq : splitChild? row23071Orientation.signs box23071_11_gram14_left 0 0 2 11 (131692222482960) false = box23071_11_gram15_left := by decide +kernel

private def box23071_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram14_left 0 0 2 11 (131692222482960) true).map Grid.toRows)
private def box23071_11_gram15_right : Option (Grid 12) := box23071_11_gram15_rightRows.map Grid.ofRows
private theorem box23071_11_gram15_right_eq : splitChild? row23071Orientation.signs box23071_11_gram14_left 0 0 2 11 (131692222482960) true = box23071_11_gram15_right := by decide +kernel

private def box23071_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram15_left.bind (run row23071Orientation.signs 4 0x6490605265b2b052))).map Grid.toRows)
private def box23071_11_gram16_run0 : Option (Grid 12) := box23071_11_gram16_run0Rows.map Grid.ofRows
private theorem box23071_11_gram16_run0_eq : (box23071_11_gram15_left.bind (run row23071Orientation.signs 4 0x6490605265b2b052)) = box23071_11_gram16_run0 := by decide +kernel

private theorem box23071_11_gram16_run : box23071_11_gram15_left.bind (run row23071Orientation.signs 4 0x6490605265b2b052) = box23071_11_gram16_run0 :=
  box23071_11_gram16_run0_eq

private def box23071_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram16_run0 0 0 0 7 (158348741056488) false).map Grid.toRows)
private def box23071_11_gram16_left : Option (Grid 12) := box23071_11_gram16_leftRows.map Grid.ofRows
private theorem box23071_11_gram16_left_eq : splitChild? row23071Orientation.signs box23071_11_gram16_run0 0 0 0 7 (158348741056488) false = box23071_11_gram16_left := by decide +kernel

private def box23071_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram16_run0 0 0 0 7 (158348741056488) true).map Grid.toRows)
private def box23071_11_gram16_right : Option (Grid 12) := box23071_11_gram16_rightRows.map Grid.ofRows
private theorem box23071_11_gram16_right_eq : splitChild? row23071Orientation.signs box23071_11_gram16_run0 0 0 0 7 (158348741056488) true = box23071_11_gram16_right := by decide +kernel

private def box23071_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram16_left.bind (run row23071Orientation.signs 32 0xa97292a0a290a960a9409720a0b792b6b096907297b0b9a092a0a94097b8a0b740b7a28792b6b064a06482716490b940713040b7b4a77351713074ba74b0b4a0b960b460b940a0b7a087b072))).map Grid.toRows)
private def box23071_11_gram17_run0 : Option (Grid 12) := box23071_11_gram17_run0Rows.map Grid.ofRows
private theorem box23071_11_gram17_run0_eq : (box23071_11_gram16_left.bind (run row23071Orientation.signs 32 0xa97292a0a290a960a9409720a0b792b6b096907297b0b9a092a0a94097b8a0b740b7a28792b6b064a06482716490b940713040b7b4a77351713074ba74b0b4a0b960b460b940a0b7a087b072)) = box23071_11_gram17_run0 := by decide +kernel

private def box23071_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram17_run0.bind (run row23071Orientation.signs 6 0xa97292a0a290a960a9409720))).map Grid.toRows)
private def box23071_11_gram17_run32 : Option (Grid 12) := box23071_11_gram17_run32Rows.map Grid.ofRows
private theorem box23071_11_gram17_run32_eq : (box23071_11_gram17_run0.bind (run row23071Orientation.signs 6 0xa97292a0a290a960a9409720)) = box23071_11_gram17_run32 := by decide +kernel

private theorem box23071_11_gram17_run : box23071_11_gram16_left.bind (run row23071Orientation.signs 38 0xa97292a0a290a960a9409720a0b792b6b096907297b0b9a092a0a94097b8a0b740b7a28792b6b064a06482716490b940713040b7b4a77351713074ba74b0b4a0b960b460b940a0b7a087b072) = box23071_11_gram17_run32 :=
  run_from_eq row23071Orientation.signs 32 6 0xa97292a0a290a960a9409720a0b792b6b096907297b0b9a092a0a94097b8a0b740b7a28792b6b064a06482716490b940713040b7b4a77351713074ba74b0b4a0b960b460b940a0b7a087b072 box23071_11_gram17_run0_eq (box23071_11_gram17_run32_eq)

def box23071_11_gram17 : Tree 12 := .close 38 0xa97292a0a290a960a9409720a0b792b6b096907297b0b9a092a0a94097b8a0b740b7a28792b6b064a06482716490b940713040b7b4a77351713074ba74b0b4a0b960b460b940a0b7a087b072
private theorem box23071_11_gram17_checked : box23071_11_gram17.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box23071_11_gram17_run (by decide +kernel)

private def box23071_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram16_right.bind (run row23071Orientation.signs 1 0xa087))).map Grid.toRows)
private def box23071_11_gram18_run0 : Option (Grid 12) := box23071_11_gram18_run0Rows.map Grid.ofRows
private theorem box23071_11_gram18_run0_eq : (box23071_11_gram16_right.bind (run row23071Orientation.signs 1 0xa087)) = box23071_11_gram18_run0 := by decide +kernel

private theorem box23071_11_gram18_run : box23071_11_gram16_right.bind (run row23071Orientation.signs 1 0xa087) = box23071_11_gram18_run0 :=
  box23071_11_gram18_run0_eq

private def box23071_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram18_run0 0 0 2 11 (114722914061400) false).map Grid.toRows)
private def box23071_11_gram18_left : Option (Grid 12) := box23071_11_gram18_leftRows.map Grid.ofRows
private theorem box23071_11_gram18_left_eq : splitChild? row23071Orientation.signs box23071_11_gram18_run0 0 0 2 11 (114722914061400) false = box23071_11_gram18_left := by decide +kernel

private def box23071_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram18_run0 0 0 2 11 (114722914061400) true).map Grid.toRows)
private def box23071_11_gram18_right : Option (Grid 12) := box23071_11_gram18_rightRows.map Grid.ofRows
private theorem box23071_11_gram18_right_eq : splitChild? row23071Orientation.signs box23071_11_gram18_run0 0 0 2 11 (114722914061400) true = box23071_11_gram18_right := by decide +kernel

private def box23071_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram18_left.bind (run row23071Orientation.signs 32 0x109390a2a94291329231423191302130321092a691a421a443a291a290a2a14292a042a032a0a960a940a130213092a642a640a6a164a0642153a6b2a382a13232a0649082baa2b7a2b5617561846052a9407130a5b7a0b776b275b265b2b072))).map Grid.toRows)
private def box23071_11_gram19_run0 : Option (Grid 12) := box23071_11_gram19_run0Rows.map Grid.ofRows
private theorem box23071_11_gram19_run0_eq : (box23071_11_gram18_left.bind (run row23071Orientation.signs 32 0x109390a2a94291329231423191302130321092a691a421a443a291a290a2a14292a042a032a0a960a940a130213092a642a640a6a164a0642153a6b2a382a13232a0649082baa2b7a2b5617561846052a9407130a5b7a0b776b275b265b2b072)) = box23071_11_gram19_run0 := by decide +kernel

private def box23071_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram19_run0.bind (run row23071Orientation.signs 16 0x109390a2a94291329231423191302130321092a691a421a443a291a290a2a142))).map Grid.toRows)
private def box23071_11_gram19_run32 : Option (Grid 12) := box23071_11_gram19_run32Rows.map Grid.ofRows
private theorem box23071_11_gram19_run32_eq : (box23071_11_gram19_run0.bind (run row23071Orientation.signs 16 0x109390a2a94291329231423191302130321092a691a421a443a291a290a2a142)) = box23071_11_gram19_run32 := by decide +kernel

private theorem box23071_11_gram19_run : box23071_11_gram18_left.bind (run row23071Orientation.signs 48 0x109390a2a94291329231423191302130321092a691a421a443a291a290a2a14292a042a032a0a960a940a130213092a642a640a6a164a0642153a6b2a382a13232a0649082baa2b7a2b5617561846052a9407130a5b7a0b776b275b265b2b072) = box23071_11_gram19_run32 :=
  run_from_eq row23071Orientation.signs 32 16 0x109390a2a94291329231423191302130321092a691a421a443a291a290a2a14292a042a032a0a960a940a130213092a642a640a6a164a0642153a6b2a382a13232a0649082baa2b7a2b5617561846052a9407130a5b7a0b776b275b265b2b072 box23071_11_gram19_run0_eq (box23071_11_gram19_run32_eq)

def box23071_11_gram19 : Tree 12 := .close 48 0x109390a2a94291329231423191302130321092a691a421a443a291a290a2a14292a042a032a0a960a940a130213092a642a640a6a164a0642153a6b2a382a13232a0649082baa2b7a2b5617561846052a9407130a5b7a0b776b275b265b2b072
private theorem box23071_11_gram19_checked : box23071_11_gram19.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box23071_11_gram19_run (by decide +kernel)

private def box23071_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram18_right.bind (run row23071Orientation.signs 11 0x60a4a6946052a9b064b0b4a0b960a0b765b2b072b052))).map Grid.toRows)
private def box23071_11_gram20_run0 : Option (Grid 12) := box23071_11_gram20_run0Rows.map Grid.ofRows
private theorem box23071_11_gram20_run0_eq : (box23071_11_gram18_right.bind (run row23071Orientation.signs 11 0x60a4a6946052a9b064b0b4a0b960a0b765b2b072b052)) = box23071_11_gram20_run0 := by decide +kernel

private theorem box23071_11_gram20_run : box23071_11_gram18_right.bind (run row23071Orientation.signs 11 0x60a4a6946052a9b064b0b4a0b960a0b765b2b072b052) = box23071_11_gram20_run0 :=
  box23071_11_gram20_run0_eq

def box23071_11_gram20 : Tree 12 := .close 11 0x60a4a6946052a9b064b0b4a0b960a0b765b2b072b052
private theorem box23071_11_gram20_checked : box23071_11_gram20.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram20_run (by decide +kernel)

def box23071_11_gram18 : Tree 12 := .split 1 0xa087 2 11 (114722914061400) box23071_11_gram19 box23071_11_gram20
private theorem box23071_11_gram18_checked : box23071_11_gram18.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box23071_11_gram18_run box23071_11_gram18_left_eq box23071_11_gram18_right_eq box23071_11_gram19_checked box23071_11_gram20_checked

def box23071_11_gram16 : Tree 12 := .split 4 0x6490605265b2b052 0 7 (158348741056488) box23071_11_gram17 box23071_11_gram18
private theorem box23071_11_gram16_checked : box23071_11_gram16.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box23071_11_gram16_run box23071_11_gram16_left_eq box23071_11_gram16_right_eq box23071_11_gram17_checked box23071_11_gram18_checked

private def box23071_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram15_right.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_11_gram21_run0 : Option (Grid 12) := box23071_11_gram21_run0Rows.map Grid.ofRows
private theorem box23071_11_gram21_run0_eq : (box23071_11_gram15_right.bind (run row23071Orientation.signs 1 0xb072)) = box23071_11_gram21_run0 := by decide +kernel

private theorem box23071_11_gram21_run : box23071_11_gram15_right.bind (run row23071Orientation.signs 1 0xb072) = box23071_11_gram21_run0 :=
  box23071_11_gram21_run0_eq

def box23071_11_gram21 : Tree 12 := .close 1 0xb072
private theorem box23071_11_gram21_checked : box23071_11_gram21.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram21_run (by decide +kernel)

def box23071_11_gram15 : Tree 12 := .split 0 0x0 2 11 (131692222482960) box23071_11_gram16 box23071_11_gram21
private theorem box23071_11_gram15_checked : box23071_11_gram15.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box23071_11_gram15_run box23071_11_gram15_left_eq box23071_11_gram15_right_eq box23071_11_gram16_checked box23071_11_gram21_checked

private theorem box23071_11_gram22_run : box23071_11_gram14_right.bind (run row23071Orientation.signs 0 0x0) = box23071_11_gram14_right :=
  run_from_zero row23071Orientation.signs 0 box23071_11_gram14_right

private def box23071_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram14_right 0 0 2 11 (131692222482960) false).map Grid.toRows)
private def box23071_11_gram22_left : Option (Grid 12) := box23071_11_gram22_leftRows.map Grid.ofRows
private theorem box23071_11_gram22_left_eq : splitChild? row23071Orientation.signs box23071_11_gram14_right 0 0 2 11 (131692222482960) false = box23071_11_gram22_left := by decide +kernel

private def box23071_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram14_right 0 0 2 11 (131692222482960) true).map Grid.toRows)
private def box23071_11_gram22_right : Option (Grid 12) := box23071_11_gram22_rightRows.map Grid.ofRows
private theorem box23071_11_gram22_right_eq : splitChild? row23071Orientation.signs box23071_11_gram14_right 0 0 2 11 (131692222482960) true = box23071_11_gram22_right := by decide +kernel

private def box23071_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram22_left.bind (run row23071Orientation.signs 1 0x6152))).map Grid.toRows)
private def box23071_11_gram23_run0 : Option (Grid 12) := box23071_11_gram23_run0Rows.map Grid.ofRows
private theorem box23071_11_gram23_run0_eq : (box23071_11_gram22_left.bind (run row23071Orientation.signs 1 0x6152)) = box23071_11_gram23_run0 := by decide +kernel

private theorem box23071_11_gram23_run : box23071_11_gram22_left.bind (run row23071Orientation.signs 1 0x6152) = box23071_11_gram23_run0 :=
  box23071_11_gram23_run0_eq

private def box23071_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram23_run0 0 0 0 7 (192582152118455) false).map Grid.toRows)
private def box23071_11_gram23_left : Option (Grid 12) := box23071_11_gram23_leftRows.map Grid.ofRows
private theorem box23071_11_gram23_left_eq : splitChild? row23071Orientation.signs box23071_11_gram23_run0 0 0 0 7 (192582152118455) false = box23071_11_gram23_left := by decide +kernel

private def box23071_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram23_run0 0 0 0 7 (192582152118455) true).map Grid.toRows)
private def box23071_11_gram23_right : Option (Grid 12) := box23071_11_gram23_rightRows.map Grid.ofRows
private theorem box23071_11_gram23_right_eq : splitChild? row23071Orientation.signs box23071_11_gram23_run0 0 0 0 7 (192582152118455) true = box23071_11_gram23_right := by decide +kernel

private def box23071_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram23_left.bind (run row23071Orientation.signs 1 0xa087))).map Grid.toRows)
private def box23071_11_gram24_run0 : Option (Grid 12) := box23071_11_gram24_run0Rows.map Grid.ofRows
private theorem box23071_11_gram24_run0_eq : (box23071_11_gram23_left.bind (run row23071Orientation.signs 1 0xa087)) = box23071_11_gram24_run0 := by decide +kernel

private theorem box23071_11_gram24_run : box23071_11_gram23_left.bind (run row23071Orientation.signs 1 0xa087) = box23071_11_gram24_run0 :=
  box23071_11_gram24_run0_eq

private def box23071_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram24_run0 0 0 2 11 (114722914061400) false).map Grid.toRows)
private def box23071_11_gram24_left : Option (Grid 12) := box23071_11_gram24_leftRows.map Grid.ofRows
private theorem box23071_11_gram24_left_eq : splitChild? row23071Orientation.signs box23071_11_gram24_run0 0 0 2 11 (114722914061400) false = box23071_11_gram24_left := by decide +kernel

private def box23071_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram24_run0 0 0 2 11 (114722914061400) true).map Grid.toRows)
private def box23071_11_gram24_right : Option (Grid 12) := box23071_11_gram24_rightRows.map Grid.ofRows
private theorem box23071_11_gram24_right_eq : splitChild? row23071Orientation.signs box23071_11_gram24_run0 0 0 2 11 (114722914061400) true = box23071_11_gram24_right := by decide +kernel

private def box23071_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram24_left.bind (run row23071Orientation.signs 32 0x804384a243a2a382804282414231403143212130321042b621a4b4a284a243a2a382b462a1324281213082b742a6a6b2a38232a0649082baa2b7a2b56052a5b7a0b775b265b2b072b052))).map Grid.toRows)
private def box23071_11_gram25_run0 : Option (Grid 12) := box23071_11_gram25_run0Rows.map Grid.ofRows
private theorem box23071_11_gram25_run0_eq : (box23071_11_gram24_left.bind (run row23071Orientation.signs 32 0x804384a243a2a382804282414231403143212130321042b621a4b4a284a243a2a382b462a1324281213082b742a6a6b2a38232a0649082baa2b7a2b56052a5b7a0b775b265b2b072b052)) = box23071_11_gram25_run0 := by decide +kernel

private def box23071_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram25_run0.bind (run row23071Orientation.signs 5 0x804384a243a2a3828042))).map Grid.toRows)
private def box23071_11_gram25_run32 : Option (Grid 12) := box23071_11_gram25_run32Rows.map Grid.ofRows
private theorem box23071_11_gram25_run32_eq : (box23071_11_gram25_run0.bind (run row23071Orientation.signs 5 0x804384a243a2a3828042)) = box23071_11_gram25_run32 := by decide +kernel

private theorem box23071_11_gram25_run : box23071_11_gram24_left.bind (run row23071Orientation.signs 37 0x804384a243a2a382804282414231403143212130321042b621a4b4a284a243a2a382b462a1324281213082b742a6a6b2a38232a0649082baa2b7a2b56052a5b7a0b775b265b2b072b052) = box23071_11_gram25_run32 :=
  run_from_eq row23071Orientation.signs 32 5 0x804384a243a2a382804282414231403143212130321042b621a4b4a284a243a2a382b462a1324281213082b742a6a6b2a38232a0649082baa2b7a2b56052a5b7a0b775b265b2b072b052 box23071_11_gram25_run0_eq (box23071_11_gram25_run32_eq)

def box23071_11_gram25 : Tree 12 := .close 37 0x804384a243a2a382804282414231403143212130321042b621a4b4a284a243a2a382b462a1324281213082b742a6a6b2a38232a0649082baa2b7a2b56052a5b7a0b775b265b2b072b052
private theorem box23071_11_gram25_checked : box23071_11_gram25.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box23071_11_gram25_run (by decide +kernel)

private def box23071_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram24_right.bind (run row23071Orientation.signs 31 0xb741716074bab4a7b175617571a461a4a164b46074607160a13074ba61a4a064b4906490b960a13061756052b4a0713073b8a0b776b265b2b072b352b052))).map Grid.toRows)
private def box23071_11_gram26_run0 : Option (Grid 12) := box23071_11_gram26_run0Rows.map Grid.ofRows
private theorem box23071_11_gram26_run0_eq : (box23071_11_gram24_right.bind (run row23071Orientation.signs 31 0xb741716074bab4a7b175617571a461a4a164b46074607160a13074ba61a4a064b4906490b960a13061756052b4a0713073b8a0b776b265b2b072b352b052)) = box23071_11_gram26_run0 := by decide +kernel

private theorem box23071_11_gram26_run : box23071_11_gram24_right.bind (run row23071Orientation.signs 31 0xb741716074bab4a7b175617571a461a4a164b46074607160a13074ba61a4a064b4906490b960a13061756052b4a0713073b8a0b776b265b2b072b352b052) = box23071_11_gram26_run0 :=
  box23071_11_gram26_run0_eq

def box23071_11_gram26 : Tree 12 := .close 31 0xb741716074bab4a7b175617571a461a4a164b46074607160a13074ba61a4a064b4906490b960a13061756052b4a0713073b8a0b776b265b2b072b352b052
private theorem box23071_11_gram26_checked : box23071_11_gram26.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram26_run (by decide +kernel)

def box23071_11_gram24 : Tree 12 := .split 1 0xa087 2 11 (114722914061400) box23071_11_gram25 box23071_11_gram26
private theorem box23071_11_gram24_checked : box23071_11_gram24.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box23071_11_gram24_run box23071_11_gram24_left_eq box23071_11_gram24_right_eq box23071_11_gram25_checked box23071_11_gram26_checked

private def box23071_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram23_right.bind (run row23071Orientation.signs 2 0xa0877320))).map Grid.toRows)
private def box23071_11_gram27_run0 : Option (Grid 12) := box23071_11_gram27_run0Rows.map Grid.ofRows
private theorem box23071_11_gram27_run0_eq : (box23071_11_gram23_right.bind (run row23071Orientation.signs 2 0xa0877320)) = box23071_11_gram27_run0 := by decide +kernel

private theorem box23071_11_gram27_run : box23071_11_gram23_right.bind (run row23071Orientation.signs 2 0xa0877320) = box23071_11_gram27_run0 :=
  box23071_11_gram27_run0_eq

private def box23071_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram27_run0 0 0 2 11 (114722914061400) false).map Grid.toRows)
private def box23071_11_gram27_left : Option (Grid 12) := box23071_11_gram27_leftRows.map Grid.ofRows
private theorem box23071_11_gram27_left_eq : splitChild? row23071Orientation.signs box23071_11_gram27_run0 0 0 2 11 (114722914061400) false = box23071_11_gram27_left := by decide +kernel

private def box23071_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram27_run0 0 0 2 11 (114722914061400) true).map Grid.toRows)
private def box23071_11_gram27_right : Option (Grid 12) := box23071_11_gram27_rightRows.map Grid.ofRows
private theorem box23071_11_gram27_right_eq : splitChild? row23071Orientation.signs box23071_11_gram27_run0 0 0 2 11 (114722914061400) true = box23071_11_gram27_right := by decide +kernel

private def box23071_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram27_left.bind (run row23071Orientation.signs 32 0xa3424281432121303210a3b882b7b38742a621a661a4a164a6b273b261b2b3a2a13232a0649081302130321082baa3b8a2b780b7b387a087a2b521b57385b375b1756152605273b0713080baa5b785b7a0b7b387738575b265b250b2b072b052))).map Grid.toRows)
private def box23071_11_gram28_run0 : Option (Grid 12) := box23071_11_gram28_run0Rows.map Grid.ofRows
private theorem box23071_11_gram28_run0_eq : (box23071_11_gram27_left.bind (run row23071Orientation.signs 32 0xa3424281432121303210a3b882b7b38742a621a661a4a164a6b273b261b2b3a2a13232a0649081302130321082baa3b8a2b780b7b387a087a2b521b57385b375b1756152605273b0713080baa5b785b7a0b7b387738575b265b250b2b072b052)) = box23071_11_gram28_run0 := by decide +kernel

private def box23071_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram28_run0.bind (run row23071Orientation.signs 16 0xa3424281432121303210a3b882b7b38742a621a661a4a164a6b273b261b2b3a2))).map Grid.toRows)
private def box23071_11_gram28_run32 : Option (Grid 12) := box23071_11_gram28_run32Rows.map Grid.ofRows
private theorem box23071_11_gram28_run32_eq : (box23071_11_gram28_run0.bind (run row23071Orientation.signs 16 0xa3424281432121303210a3b882b7b38742a621a661a4a164a6b273b261b2b3a2)) = box23071_11_gram28_run32 := by decide +kernel

private theorem box23071_11_gram28_run : box23071_11_gram27_left.bind (run row23071Orientation.signs 48 0xa3424281432121303210a3b882b7b38742a621a661a4a164a6b273b261b2b3a2a13232a0649081302130321082baa3b8a2b780b7b387a087a2b521b57385b375b1756152605273b0713080baa5b785b7a0b7b387738575b265b250b2b072b052) = box23071_11_gram28_run32 :=
  run_from_eq row23071Orientation.signs 32 16 0xa3424281432121303210a3b882b7b38742a621a661a4a164a6b273b261b2b3a2a13232a0649081302130321082baa3b8a2b780b7b387a087a2b521b57385b375b1756152605273b0713080baa5b785b7a0b7b387738575b265b250b2b072b052 box23071_11_gram28_run0_eq (box23071_11_gram28_run32_eq)

def box23071_11_gram28 : Tree 12 := .close 48 0xa3424281432121303210a3b882b7b38742a621a661a4a164a6b273b261b2b3a2a13232a0649081302130321082baa3b8a2b780b7b387a087a2b521b57385b375b1756152605273b0713080baa5b785b7a0b7b387738575b265b250b2b072b052
private theorem box23071_11_gram28_checked : box23071_11_gram28.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box23071_11_gram28_run (by decide +kernel)

private def box23071_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram27_right.bind (run row23071Orientation.signs 32 0x73b8b35232a0a3b8b387a087b352803232a0a3b873b8b387a087b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8a08780a2b3528032b4a032a0b460a3b8b387a087a06480a2803264907652605273b8a2b782b7a0b776b265b2b072b352b052))).map Grid.toRows)
private def box23071_11_gram29_run0 : Option (Grid 12) := box23071_11_gram29_run0Rows.map Grid.ofRows
private theorem box23071_11_gram29_run0_eq : (box23071_11_gram27_right.bind (run row23071Orientation.signs 32 0x73b8b35232a0a3b8b387a087b352803232a0a3b873b8b387a087b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8a08780a2b3528032b4a032a0b460a3b8b387a087a06480a2803264907652605273b8a2b782b7a0b776b265b2b072b352b052)) = box23071_11_gram29_run0 := by decide +kernel

private def box23071_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram29_run0.bind (run row23071Orientation.signs 27 0x73b8b35232a0a3b8b387a087b352803232a0a3b873b8b387a087b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8b387))).map Grid.toRows)
private def box23071_11_gram29_run32 : Option (Grid 12) := box23071_11_gram29_run32Rows.map Grid.ofRows
private theorem box23071_11_gram29_run32_eq : (box23071_11_gram29_run0.bind (run row23071Orientation.signs 27 0x73b8b35232a0a3b8b387a087b352803232a0a3b873b8b387a087b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8b387)) = box23071_11_gram29_run32 := by decide +kernel

private theorem box23071_11_gram29_run : box23071_11_gram27_right.bind (run row23071Orientation.signs 59 0x73b8b35232a0a3b8b387a087b352803232a0a3b873b8b387a087b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8a08780a2b3528032b4a032a0b460a3b8b387a087a06480a2803264907652605273b8a2b782b7a0b776b265b2b072b352b052) = box23071_11_gram29_run32 :=
  run_from_eq row23071Orientation.signs 32 27 0x73b8b35232a0a3b8b387a087b352803232a0a3b873b8b387a087b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8a08780a2b3528032b4a032a0b460a3b8b387a087a06480a2803264907652605273b8a2b782b7a0b776b265b2b072b352b052 box23071_11_gram29_run0_eq (box23071_11_gram29_run32_eq)

private def box23071_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram29_run32 0 0 0 7 (201140504883947) false).map Grid.toRows)
private def box23071_11_gram29_left : Option (Grid 12) := box23071_11_gram29_leftRows.map Grid.ofRows
private theorem box23071_11_gram29_left_eq : splitChild? row23071Orientation.signs box23071_11_gram29_run32 0 0 0 7 (201140504883947) false = box23071_11_gram29_left := by decide +kernel

private def box23071_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_11_gram29_run32 0 0 0 7 (201140504883947) true).map Grid.toRows)
private def box23071_11_gram29_right : Option (Grid 12) := box23071_11_gram29_rightRows.map Grid.ofRows
private theorem box23071_11_gram29_right_eq : splitChild? row23071Orientation.signs box23071_11_gram29_run32 0 0 0 7 (201140504883947) true = box23071_11_gram29_right := by decide +kernel

private def box23071_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram29_left.bind (run row23071Orientation.signs 32 0x6471764164a06490713074ba73b840b7b4a7a087617571a461a4a164b35280327461406164a032a06490b460a187a087617571a461a4a164a06480327461406132a0a130713074baa3b873b8a087617561a4b352803232a0b460a1307130a3b880b7a087b072))).map Grid.toRows)
private def box23071_11_gram30_run0 : Option (Grid 12) := box23071_11_gram30_run0Rows.map Grid.ofRows
private theorem box23071_11_gram30_run0_eq : (box23071_11_gram29_left.bind (run row23071Orientation.signs 32 0x6471764164a06490713074ba73b840b7b4a7a087617571a461a4a164b35280327461406164a032a06490b460a187a087617571a461a4a164a06480327461406132a0a130713074baa3b873b8a087617561a4b352803232a0b460a1307130a3b880b7a087b072)) = box23071_11_gram30_run0 := by decide +kernel

private def box23071_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram30_run0.bind (run row23071Orientation.signs 19 0x6471764164a06490713074ba73b840b7b4a7a087617571a461a4a164b35280327461406164a0))).map Grid.toRows)
private def box23071_11_gram30_run32 : Option (Grid 12) := box23071_11_gram30_run32Rows.map Grid.ofRows
private theorem box23071_11_gram30_run32_eq : (box23071_11_gram30_run0.bind (run row23071Orientation.signs 19 0x6471764164a06490713074ba73b840b7b4a7a087617571a461a4a164b35280327461406164a0)) = box23071_11_gram30_run32 := by decide +kernel

private theorem box23071_11_gram30_run : box23071_11_gram29_left.bind (run row23071Orientation.signs 51 0x6471764164a06490713074ba73b840b7b4a7a087617571a461a4a164b35280327461406164a032a06490b460a187a087617571a461a4a164a06480327461406132a0a130713074baa3b873b8a087617561a4b352803232a0b460a1307130a3b880b7a087b072) = box23071_11_gram30_run32 :=
  run_from_eq row23071Orientation.signs 32 19 0x6471764164a06490713074ba73b840b7b4a7a087617571a461a4a164b35280327461406164a032a06490b460a187a087617571a461a4a164a06480327461406132a0a130713074baa3b873b8a087617561a4b352803232a0b460a1307130a3b880b7a087b072 box23071_11_gram30_run0_eq (box23071_11_gram30_run32_eq)

def box23071_11_gram30 : Tree 12 := .close 51 0x6471764164a06490713074ba73b840b7b4a7a087617571a461a4a164b35280327461406164a032a06490b460a187a087617571a461a4a164a06480327461406132a0a130713074baa3b873b8a087617561a4b352803232a0b460a1307130a3b880b7a087b072
private theorem box23071_11_gram30_checked : box23071_11_gram30.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box23071_11_gram30_run (by decide +kernel)

private def box23071_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram29_right.bind (run row23071Orientation.signs 32 0x6471764164a06490713074ba73b8617571a461a4a16490a3b3527461406164a032a06490b460a940a130713074baa3b873b8b387b087a087617571a461a4a164a064b35280327461406132a0b460a130713074baa3b873b8b387b087a087617561a4b352803232a0b4607130a3b873b8a0b780b7b387a187b087a0878073b3528032327071307320))).map Grid.toRows)
private def box23071_11_gram31_run0 : Option (Grid 12) := box23071_11_gram31_run0Rows.map Grid.ofRows
private theorem box23071_11_gram31_run0_eq : (box23071_11_gram29_right.bind (run row23071Orientation.signs 32 0x6471764164a06490713074ba73b8617571a461a4a16490a3b3527461406164a032a06490b460a940a130713074baa3b873b8b387b087a087617571a461a4a164a064b35280327461406132a0b460a130713074baa3b873b8b387b087a087617561a4b352803232a0b4607130a3b873b8a0b780b7b387a187b087a0878073b3528032327071307320)) = box23071_11_gram31_run0 := by decide +kernel

private def box23071_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram31_run0.bind (run row23071Orientation.signs 32 0x6471764164a06490713074ba73b8617571a461a4a16490a3b3527461406164a032a06490b460a940a130713074baa3b873b8b387b087a087617571a461a4a164a064b35280327461))).map Grid.toRows)
private def box23071_11_gram31_run32 : Option (Grid 12) := box23071_11_gram31_run32Rows.map Grid.ofRows
private theorem box23071_11_gram31_run32_eq : (box23071_11_gram31_run0.bind (run row23071Orientation.signs 32 0x6471764164a06490713074ba73b8617571a461a4a16490a3b3527461406164a032a06490b460a940a130713074baa3b873b8b387b087a087617571a461a4a164a064b35280327461)) = box23071_11_gram31_run32 := by decide +kernel

private def box23071_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram31_run32.bind (run row23071Orientation.signs 4 0x6471764164a06490))).map Grid.toRows)
private def box23071_11_gram31_run64 : Option (Grid 12) := box23071_11_gram31_run64Rows.map Grid.ofRows
private theorem box23071_11_gram31_run64_eq : (box23071_11_gram31_run32.bind (run row23071Orientation.signs 4 0x6471764164a06490)) = box23071_11_gram31_run64 := by decide +kernel

private theorem box23071_11_gram31_run : box23071_11_gram29_right.bind (run row23071Orientation.signs 68 0x6471764164a06490713074ba73b8617571a461a4a16490a3b3527461406164a032a06490b460a940a130713074baa3b873b8b387b087a087617571a461a4a164a064b35280327461406132a0b460a130713074baa3b873b8b387b087a087617561a4b352803232a0b4607130a3b873b8a0b780b7b387a187b087a0878073b3528032327071307320) = box23071_11_gram31_run64 :=
  run_from_eq row23071Orientation.signs 32 36 0x6471764164a06490713074ba73b8617571a461a4a16490a3b3527461406164a032a06490b460a940a130713074baa3b873b8b387b087a087617571a461a4a164a064b35280327461406132a0b460a130713074baa3b873b8b387b087a087617561a4b352803232a0b4607130a3b873b8a0b780b7b387a187b087a0878073b3528032327071307320 box23071_11_gram31_run0_eq (run_from_eq row23071Orientation.signs 32 4 0x6471764164a06490713074ba73b8617571a461a4a16490a3b3527461406164a032a06490b460a940a130713074baa3b873b8b387b087a087617571a461a4a164a064b35280327461 box23071_11_gram31_run32_eq (box23071_11_gram31_run64_eq))

def box23071_11_gram31 : Tree 12 := .close 68 0x6471764164a06490713074ba73b8617571a461a4a16490a3b3527461406164a032a06490b460a940a130713074baa3b873b8b387b087a087617571a461a4a164a064b35280327461406132a0b460a130713074baa3b873b8b387b087a087617561a4b352803232a0b4607130a3b873b8a0b780b7b387a187b087a0878073b3528032327071307320
private theorem box23071_11_gram31_checked : box23071_11_gram31.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram31_run (by decide +kernel)

def box23071_11_gram29 : Tree 12 := .split 59 0x73b8b35232a0a3b8b387a087b352803232a0a3b873b8b387a087b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8b387a0878073b352803232a0a3b873b8a08780a2b3528032b4a032a0b460a3b8b387a087a06480a2803264907652605273b8a2b782b7a0b776b265b2b072b352b052 0 7 (201140504883947) box23071_11_gram30 box23071_11_gram31
private theorem box23071_11_gram29_checked : box23071_11_gram29.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box23071_11_gram29_run box23071_11_gram29_left_eq box23071_11_gram29_right_eq box23071_11_gram30_checked box23071_11_gram31_checked

def box23071_11_gram27 : Tree 12 := .split 2 0xa0877320 2 11 (114722914061400) box23071_11_gram28 box23071_11_gram29
private theorem box23071_11_gram27_checked : box23071_11_gram27.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box23071_11_gram27_run box23071_11_gram27_left_eq box23071_11_gram27_right_eq box23071_11_gram28_checked box23071_11_gram29_checked

def box23071_11_gram23 : Tree 12 := .split 1 0x6152 0 7 (192582152118455) box23071_11_gram24 box23071_11_gram27
private theorem box23071_11_gram23_checked : box23071_11_gram23.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box23071_11_gram23_run box23071_11_gram23_left_eq box23071_11_gram23_right_eq box23071_11_gram24_checked box23071_11_gram27_checked

private def box23071_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_11_gram22_right.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_11_gram32_run0 : Option (Grid 12) := box23071_11_gram32_run0Rows.map Grid.ofRows
private theorem box23071_11_gram32_run0_eq : (box23071_11_gram22_right.bind (run row23071Orientation.signs 1 0xb072)) = box23071_11_gram32_run0 := by decide +kernel

private theorem box23071_11_gram32_run : box23071_11_gram22_right.bind (run row23071Orientation.signs 1 0xb072) = box23071_11_gram32_run0 :=
  box23071_11_gram32_run0_eq

def box23071_11_gram32 : Tree 12 := .close 1 0xb072
private theorem box23071_11_gram32_checked : box23071_11_gram32.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box23071_11_gram32_run (by decide +kernel)

def box23071_11_gram22 : Tree 12 := .split 0 0x0 2 11 (131692222482960) box23071_11_gram23 box23071_11_gram32
private theorem box23071_11_gram22_checked : box23071_11_gram22.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box23071_11_gram22_run box23071_11_gram22_left_eq box23071_11_gram22_right_eq box23071_11_gram23_checked box23071_11_gram32_checked

def box23071_11_gram14 : Tree 12 := .split 1 0x82b7 0 7 (175465446587472) box23071_11_gram15 box23071_11_gram22
private theorem box23071_11_gram14_checked : box23071_11_gram14.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box23071_11_gram14_run box23071_11_gram14_left_eq box23071_11_gram14_right_eq box23071_11_gram15_checked box23071_11_gram22_checked

def box23071_11_gram6 : Tree 12 := .split 19 0x21303210215321303210a2532153502121303210215321303210215321303210215321303210 2 11 (97753605639841) box23071_11_gram7 box23071_11_gram14
private theorem box23071_11_gram6_checked : box23071_11_gram6.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23071_11_gram6_run box23071_11_gram6_left_eq box23071_11_gram6_right_eq box23071_11_gram7_checked box23071_11_gram14_checked

def box23071_11_gram0 : Tree 12 := .split 17 0x7385b1857185a9648051502164902130321064a985b7a58797a62185b27576a2a062 0 7 (141232035525505) box23071_11_gram1 box23071_11_gram6
private theorem box23071_11_gram0_checked : box23071_11_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_11_start = true :=
  Tree.checkToFrom_split_eq box23071_11_gram0_run box23071_11_gram0_left_eq box23071_11_gram0_right_eq box23071_11_gram1_checked box23071_11_gram6_checked

def box23071_11 : CoherenceTree 12 := .box box23071_11_gram0

theorem box23071_11_checked : box23071_11.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23071_11_gram0)
    box23071_11_start_eq box23071_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
