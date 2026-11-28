module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

/-! # Gram checks for row 23072 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23072_13_gram2_run : box23072_13_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_13_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_13_gram1_left

private def box23072_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram1_left 0 0 0 5 (165996850333630) false).map Grid.toRows)
private def box23072_13_gram2_left : Option (Grid 12) := box23072_13_gram2_leftRows.map Grid.ofRows
private theorem box23072_13_gram2_left_eq : splitChild? row23072Orientation.signs box23072_13_gram1_left 0 0 0 5 (165996850333630) false = box23072_13_gram2_left := by decide +kernel

private def box23072_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram1_left 0 0 0 5 (165996850333630) true).map Grid.toRows)
private def box23072_13_gram2_right : Option (Grid 12) := box23072_13_gram2_rightRows.map Grid.ofRows
private theorem box23072_13_gram2_right_eq : splitChild? row23072Orientation.signs box23072_13_gram1_left 0 0 0 5 (165996850333630) true = box23072_13_gram2_right := by decide +kernel

private def box23072_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram2_left.bind (run row23072Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150))).map Grid.toRows)
private def box23072_13_gram3_run0 : Option (Grid 12) := box23072_13_gram3_run0Rows.map Grid.ofRows
private theorem box23072_13_gram3_run0_eq : (box23072_13_gram2_left.bind (run row23072Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150)) = box23072_13_gram3_run0 := by decide +kernel

private theorem box23072_13_gram3_run : box23072_13_gram2_left.bind (run row23072Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150) = box23072_13_gram3_run0 :=
  box23072_13_gram3_run0_eq

def box23072_13_gram3 : Tree 12 := .close 18 0x502121502130321021533251532150212150213053203210215350212130532032102150
private theorem box23072_13_gram3_checked : box23072_13_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram3_run (by decide +kernel)

private def box23072_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2))).map Grid.toRows)
private def box23072_13_gram4_run0 : Option (Grid 12) := box23072_13_gram4_run0Rows.map Grid.ofRows
private theorem box23072_13_gram4_run0_eq : (box23072_13_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2)) = box23072_13_gram4_run0 := by decide +kernel

private theorem box23072_13_gram4_run : box23072_13_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2) = box23072_13_gram4_run0 :=
  box23072_13_gram4_run0_eq

private def box23072_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram4_run0 0 0 1 11 (49564264991083) false).map Grid.toRows)
private def box23072_13_gram4_left : Option (Grid 12) := box23072_13_gram4_leftRows.map Grid.ofRows
private theorem box23072_13_gram4_left_eq : splitChild? row23072Orientation.signs box23072_13_gram4_run0 0 0 1 11 (49564264991083) false = box23072_13_gram4_left := by decide +kernel

private def box23072_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram4_run0 0 0 1 11 (49564264991083) true).map Grid.toRows)
private def box23072_13_gram4_right : Option (Grid 12) := box23072_13_gram4_rightRows.map Grid.ofRows
private theorem box23072_13_gram4_right_eq : splitChild? row23072Orientation.signs box23072_13_gram4_run0 0 0 1 11 (49564264991083) true = box23072_13_gram4_right := by decide +kernel

private def box23072_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram4_left.bind (run row23072Orientation.signs 26 0xb261b25161b02130321021b66152b052b271b25121307120321021b661a465a2a5b1a2b17051a1b871b561b5a8b2b251b0517120))).map Grid.toRows)
private def box23072_13_gram5_run0 : Option (Grid 12) := box23072_13_gram5_run0Rows.map Grid.ofRows
private theorem box23072_13_gram5_run0_eq : (box23072_13_gram4_left.bind (run row23072Orientation.signs 26 0xb261b25161b02130321021b66152b052b271b25121307120321021b661a465a2a5b1a2b17051a1b871b561b5a8b2b251b0517120)) = box23072_13_gram5_run0 := by decide +kernel

private theorem box23072_13_gram5_run : box23072_13_gram4_left.bind (run row23072Orientation.signs 26 0xb261b25161b02130321021b66152b052b271b25121307120321021b661a465a2a5b1a2b17051a1b871b561b5a8b2b251b0517120) = box23072_13_gram5_run0 :=
  box23072_13_gram5_run0_eq

def box23072_13_gram5 : Tree 12 := .close 26 0xb261b25161b02130321021b66152b052b271b25121307120321021b661a465a2a5b1a2b17051a1b871b561b5a8b2b251b0517120
private theorem box23072_13_gram5_checked : box23072_13_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram5_run (by decide +kernel)

private def box23072_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram4_right.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_13_gram6_run0 : Option (Grid 12) := box23072_13_gram6_run0Rows.map Grid.ofRows
private theorem box23072_13_gram6_run0_eq : (box23072_13_gram4_right.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_13_gram6_run0 := by decide +kernel

private theorem box23072_13_gram6_run : box23072_13_gram4_right.bind (run row23072Orientation.signs 1 0x61b5) = box23072_13_gram6_run0 :=
  box23072_13_gram6_run0_eq

private def box23072_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram6_run0 0 0 0 5 (187478418084601) false).map Grid.toRows)
private def box23072_13_gram6_left : Option (Grid 12) := box23072_13_gram6_leftRows.map Grid.ofRows
private theorem box23072_13_gram6_left_eq : splitChild? row23072Orientation.signs box23072_13_gram6_run0 0 0 0 5 (187478418084601) false = box23072_13_gram6_left := by decide +kernel

private def box23072_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram6_run0 0 0 0 5 (187478418084601) true).map Grid.toRows)
private def box23072_13_gram6_right : Option (Grid 12) := box23072_13_gram6_rightRows.map Grid.ofRows
private theorem box23072_13_gram6_right_eq : splitChild? row23072Orientation.signs box23072_13_gram6_run0 0 0 0 5 (187478418084601) true = box23072_13_gram6_right := by decide +kernel

private def box23072_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram6_left.bind (run row23072Orientation.signs 5 0x21303210213032102150))).map Grid.toRows)
private def box23072_13_gram7_run0 : Option (Grid 12) := box23072_13_gram7_run0Rows.map Grid.ofRows
private theorem box23072_13_gram7_run0_eq : (box23072_13_gram6_left.bind (run row23072Orientation.signs 5 0x21303210213032102150)) = box23072_13_gram7_run0 := by decide +kernel

private theorem box23072_13_gram7_run : box23072_13_gram6_left.bind (run row23072Orientation.signs 5 0x21303210213032102150) = box23072_13_gram7_run0 :=
  box23072_13_gram7_run0_eq

private def box23072_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram7_run0 0 0 1 11 (60505251435460) false).map Grid.toRows)
private def box23072_13_gram7_left : Option (Grid 12) := box23072_13_gram7_leftRows.map Grid.ofRows
private theorem box23072_13_gram7_left_eq : splitChild? row23072Orientation.signs box23072_13_gram7_run0 0 0 1 11 (60505251435460) false = box23072_13_gram7_left := by decide +kernel

private def box23072_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram7_run0 0 0 1 11 (60505251435460) true).map Grid.toRows)
private def box23072_13_gram7_right : Option (Grid 12) := box23072_13_gram7_rightRows.map Grid.ofRows
private theorem box23072_13_gram7_right_eq : splitChild? row23072Orientation.signs box23072_13_gram7_run0 0 0 1 11 (60505251435460) true = box23072_13_gram7_right := by decide +kernel

private def box23072_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram7_left.bind (run row23072Orientation.signs 29 0xa16461b2a6b164b1b4a1b261b25161b064902130321021b561a4a1646052b2616490651061a46052405165b061b0a1b8a1b5a8b254b1b251b051))).map Grid.toRows)
private def box23072_13_gram8_run0 : Option (Grid 12) := box23072_13_gram8_run0Rows.map Grid.ofRows
private theorem box23072_13_gram8_run0_eq : (box23072_13_gram7_left.bind (run row23072Orientation.signs 29 0xa16461b2a6b164b1b4a1b261b25161b064902130321021b561a4a1646052b2616490651061a46052405165b061b0a1b8a1b5a8b254b1b251b051)) = box23072_13_gram8_run0 := by decide +kernel

private theorem box23072_13_gram8_run : box23072_13_gram7_left.bind (run row23072Orientation.signs 29 0xa16461b2a6b164b1b4a1b261b25161b064902130321021b561a4a1646052b2616490651061a46052405165b061b0a1b8a1b5a8b254b1b251b051) = box23072_13_gram8_run0 :=
  box23072_13_gram8_run0_eq

def box23072_13_gram8 : Tree 12 := .close 29 0xa16461b2a6b164b1b4a1b261b25161b064902130321021b561a4a1646052b2616490651061a46052405165b061b0a1b8a1b5a8b254b1b251b051
private theorem box23072_13_gram8_checked : box23072_13_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram8_run (by decide +kernel)

private def box23072_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram7_right.bind (run row23072Orientation.signs 32 0x824182312130321084ba81baa1b842b621b642b5a1b481b461b484b154b1b481b261b490649084ba61a440b1b4a18461b490b96084baa1b8a164a8b1a861405161b06490a164605286b154b1405161b0b490b460a1b454b1405165b0b4906490b960605254b165b0b490b960b460b251b051))).map Grid.toRows)
private def box23072_13_gram9_run0 : Option (Grid 12) := box23072_13_gram9_run0Rows.map Grid.ofRows
private theorem box23072_13_gram9_run0_eq : (box23072_13_gram7_right.bind (run row23072Orientation.signs 32 0x824182312130321084ba81baa1b842b621b642b5a1b481b461b484b154b1b481b261b490649084ba61a440b1b4a18461b490b96084baa1b8a164a8b1a861405161b06490a164605286b154b1405161b0b490b460a1b454b1405165b0b4906490b960605254b165b0b490b960b460b251b051)) = box23072_13_gram9_run0 := by decide +kernel

private def box23072_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram9_run0.bind (run row23072Orientation.signs 25 0x824182312130321084ba81baa1b842b621b642b5a1b481b461b484b154b1b481b261b490649084ba61a440b1b4a18461b490))).map Grid.toRows)
private def box23072_13_gram9_run32 : Option (Grid 12) := box23072_13_gram9_run32Rows.map Grid.ofRows
private theorem box23072_13_gram9_run32_eq : (box23072_13_gram9_run0.bind (run row23072Orientation.signs 25 0x824182312130321084ba81baa1b842b621b642b5a1b481b461b484b154b1b481b261b490649084ba61a440b1b4a18461b490)) = box23072_13_gram9_run32 := by decide +kernel

private theorem box23072_13_gram9_run : box23072_13_gram7_right.bind (run row23072Orientation.signs 57 0x824182312130321084ba81baa1b842b621b642b5a1b481b461b484b154b1b481b261b490649084ba61a440b1b4a18461b490b96084baa1b8a164a8b1a861405161b06490a164605286b154b1405161b0b490b460a1b454b1405165b0b4906490b960605254b165b0b490b960b460b251b051) = box23072_13_gram9_run32 :=
  run_from_eq row23072Orientation.signs 32 25 0x824182312130321084ba81baa1b842b621b642b5a1b481b461b484b154b1b481b261b490649084ba61a440b1b4a18461b490b96084baa1b8a164a8b1a861405161b06490a164605286b154b1405161b0b490b460a1b454b1405165b0b4906490b960605254b165b0b490b960b460b251b051 box23072_13_gram9_run0_eq (box23072_13_gram9_run32_eq)

def box23072_13_gram9 : Tree 12 := .close 57 0x824182312130321084ba81baa1b842b621b642b5a1b481b461b484b154b1b481b261b490649084ba61a440b1b4a18461b490b96084baa1b8a164a8b1a861405161b06490a164605286b154b1405161b0b490b460a1b454b1405165b0b4906490b960605254b165b0b490b960b460b251b051
private theorem box23072_13_gram9_checked : box23072_13_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram9_run (by decide +kernel)

def box23072_13_gram7 : Tree 12 := .split 5 0x21303210213032102150 1 11 (60505251435460) box23072_13_gram8 box23072_13_gram9
private theorem box23072_13_gram7_checked : box23072_13_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram7_run box23072_13_gram7_left_eq box23072_13_gram7_right_eq box23072_13_gram8_checked box23072_13_gram9_checked

private def box23072_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram6_right.bind (run row23072Orientation.signs 6 0x7120b460b720b251b0512150))).map Grid.toRows)
private def box23072_13_gram10_run0 : Option (Grid 12) := box23072_13_gram10_run0Rows.map Grid.ofRows
private theorem box23072_13_gram10_run0_eq : (box23072_13_gram6_right.bind (run row23072Orientation.signs 6 0x7120b460b720b251b0512150)) = box23072_13_gram10_run0 := by decide +kernel

private theorem box23072_13_gram10_run : box23072_13_gram6_right.bind (run row23072Orientation.signs 6 0x7120b460b720b251b0512150) = box23072_13_gram10_run0 :=
  box23072_13_gram10_run0_eq

private def box23072_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram10_run0 0 0 1 11 (60505251435460) false).map Grid.toRows)
private def box23072_13_gram10_left : Option (Grid 12) := box23072_13_gram10_leftRows.map Grid.ofRows
private theorem box23072_13_gram10_left_eq : splitChild? row23072Orientation.signs box23072_13_gram10_run0 0 0 1 11 (60505251435460) false = box23072_13_gram10_left := by decide +kernel

private def box23072_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram10_run0 0 0 1 11 (60505251435460) true).map Grid.toRows)
private def box23072_13_gram10_right : Option (Grid 12) := box23072_13_gram10_rightRows.map Grid.ofRows
private theorem box23072_13_gram10_right_eq : splitChild? row23072Orientation.signs box23072_13_gram10_run0 0 0 1 11 (60505251435460) true = box23072_13_gram10_right := by decide +kernel

private def box23072_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram10_left.bind (run row23072Orientation.signs 25 0xa6b1a64161b0649061a4a164605265b160b140b1b4a1b0616510a1b861a4a194a8b191b061b0b960a1b8a8b7a1b4b781b051))).map Grid.toRows)
private def box23072_13_gram11_run0 : Option (Grid 12) := box23072_13_gram11_run0Rows.map Grid.ofRows
private theorem box23072_13_gram11_run0_eq : (box23072_13_gram10_left.bind (run row23072Orientation.signs 25 0xa6b1a64161b0649061a4a164605265b160b140b1b4a1b0616510a1b861a4a194a8b191b061b0b960a1b8a8b7a1b4b781b051)) = box23072_13_gram11_run0 := by decide +kernel

private theorem box23072_13_gram11_run : box23072_13_gram10_left.bind (run row23072Orientation.signs 25 0xa6b1a64161b0649061a4a164605265b160b140b1b4a1b0616510a1b861a4a194a8b191b061b0b960a1b8a8b7a1b4b781b051) = box23072_13_gram11_run0 :=
  box23072_13_gram11_run0_eq

def box23072_13_gram11 : Tree 12 := .close 25 0xa6b1a64161b0649061a4a164605265b160b140b1b4a1b0616510a1b861a4a194a8b191b061b0b960a1b8a8b7a1b4b781b051
private theorem box23072_13_gram11_checked : box23072_13_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram11_run (by decide +kernel)

private def box23072_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram10_right.bind (run row23072Orientation.signs 4 0xa19491b0b960b051))).map Grid.toRows)
private def box23072_13_gram12_run0 : Option (Grid 12) := box23072_13_gram12_run0Rows.map Grid.ofRows
private theorem box23072_13_gram12_run0_eq : (box23072_13_gram10_right.bind (run row23072Orientation.signs 4 0xa19491b0b960b051)) = box23072_13_gram12_run0 := by decide +kernel

private theorem box23072_13_gram12_run : box23072_13_gram10_right.bind (run row23072Orientation.signs 4 0xa19491b0b960b051) = box23072_13_gram12_run0 :=
  box23072_13_gram12_run0_eq

private def box23072_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram12_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23072_13_gram12_left : Option (Grid 12) := box23072_13_gram12_leftRows.map Grid.ofRows
private theorem box23072_13_gram12_left_eq : splitChild? row23072Orientation.signs box23072_13_gram12_run0 0 0 0 5 (198219201960087) false = box23072_13_gram12_left := by decide +kernel

private def box23072_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram12_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23072_13_gram12_right : Option (Grid 12) := box23072_13_gram12_rightRows.map Grid.ofRows
private theorem box23072_13_gram12_right_eq : splitChild? row23072Orientation.signs box23072_13_gram12_run0 0 0 0 5 (198219201960087) true = box23072_13_gram12_right := by decide +kernel

private def box23072_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram12_left.bind (run row23072Orientation.signs 20 0xb481b490b96084ba81baa1b46052a8b140b1b4a1651061a4a16461b0b490a1b8a8b2b251b0512150))).map Grid.toRows)
private def box23072_13_gram13_run0 : Option (Grid 12) := box23072_13_gram13_run0Rows.map Grid.ofRows
private theorem box23072_13_gram13_run0_eq : (box23072_13_gram12_left.bind (run row23072Orientation.signs 20 0xb481b490b96084ba81baa1b46052a8b140b1b4a1651061a4a16461b0b490a1b8a8b2b251b0512150)) = box23072_13_gram13_run0 := by decide +kernel

private theorem box23072_13_gram13_run : box23072_13_gram12_left.bind (run row23072Orientation.signs 20 0xb481b490b96084ba81baa1b46052a8b140b1b4a1651061a4a16461b0b490a1b8a8b2b251b0512150) = box23072_13_gram13_run0 :=
  box23072_13_gram13_run0_eq

def box23072_13_gram13 : Tree 12 := .close 20 0xb481b490b96084ba81baa1b46052a8b140b1b4a1651061a4a16461b0b490a1b8a8b2b251b0512150
private theorem box23072_13_gram13_checked : box23072_13_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram13_run (by decide +kernel)

private def box23072_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram12_right.bind (run row23072Orientation.signs 30 0xb1a4a18484538153a8b154b1b4a14351853143b0b490b31084ba81baa1b8b1a4a164a8b154b140b1b4a161b0b490b960a1b8a8b2b251b05121505310))).map Grid.toRows)
private def box23072_13_gram14_run0 : Option (Grid 12) := box23072_13_gram14_run0Rows.map Grid.ofRows
private theorem box23072_13_gram14_run0_eq : (box23072_13_gram12_right.bind (run row23072Orientation.signs 30 0xb1a4a18484538153a8b154b1b4a14351853143b0b490b31084ba81baa1b8b1a4a164a8b154b140b1b4a161b0b490b960a1b8a8b2b251b05121505310)) = box23072_13_gram14_run0 := by decide +kernel

private theorem box23072_13_gram14_run : box23072_13_gram12_right.bind (run row23072Orientation.signs 30 0xb1a4a18484538153a8b154b1b4a14351853143b0b490b31084ba81baa1b8b1a4a164a8b154b140b1b4a161b0b490b960a1b8a8b2b251b05121505310) = box23072_13_gram14_run0 :=
  box23072_13_gram14_run0_eq

def box23072_13_gram14 : Tree 12 := .close 30 0xb1a4a18484538153a8b154b1b4a14351853143b0b490b31084ba81baa1b8b1a4a164a8b154b140b1b4a161b0b490b960a1b8a8b2b251b05121505310
private theorem box23072_13_gram14_checked : box23072_13_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram14_run (by decide +kernel)

def box23072_13_gram12 : Tree 12 := .split 4 0xa19491b0b960b051 0 5 (198219201960087) box23072_13_gram13 box23072_13_gram14
private theorem box23072_13_gram12_checked : box23072_13_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram12_run box23072_13_gram12_left_eq box23072_13_gram12_right_eq box23072_13_gram13_checked box23072_13_gram14_checked

def box23072_13_gram10 : Tree 12 := .split 6 0x7120b460b720b251b0512150 1 11 (60505251435460) box23072_13_gram11 box23072_13_gram12
private theorem box23072_13_gram10_checked : box23072_13_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram10_run box23072_13_gram10_left_eq box23072_13_gram10_right_eq box23072_13_gram11_checked box23072_13_gram12_checked

def box23072_13_gram6 : Tree 12 := .split 1 0x61b5 0 5 (187478418084601) box23072_13_gram7 box23072_13_gram10
private theorem box23072_13_gram6_checked : box23072_13_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram6_run box23072_13_gram6_left_eq box23072_13_gram6_right_eq box23072_13_gram7_checked box23072_13_gram10_checked

def box23072_13_gram4 : Tree 12 := .split 2 0x706276a2 1 11 (49564264991083) box23072_13_gram5 box23072_13_gram6
private theorem box23072_13_gram4_checked : box23072_13_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram4_run box23072_13_gram4_left_eq box23072_13_gram4_right_eq box23072_13_gram5_checked box23072_13_gram6_checked

def box23072_13_gram2 : Tree 12 := .split 0 0x0 0 5 (165996850333630) box23072_13_gram3 box23072_13_gram4
theorem box23072_13_gram2_checked : box23072_13_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram2_run box23072_13_gram2_left_eq box23072_13_gram2_right_eq box23072_13_gram3_checked box23072_13_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
