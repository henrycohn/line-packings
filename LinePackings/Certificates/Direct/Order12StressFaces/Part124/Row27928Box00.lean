module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27928 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27928_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27928Pattern row27928Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27928_0_start : Option (Grid 12) := box27928_0_startRows.map Grid.ofRows
private theorem box27928_0_start_eq : (some (angleStart row27928Pattern row27928Cuts (203787883138514, 204157319045446))) = box27928_0_start := by decide +kernel

private def box27928_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_start.bind (run row27928Orientation.signs 2 0x2130b398))).map Grid.toRows)
private def box27928_0_gram0_run0 : Option (Grid 12) := box27928_0_gram0_run0Rows.map Grid.ofRows
private theorem box27928_0_gram0_run0_eq : (box27928_0_start.bind (run row27928Orientation.signs 2 0x2130b398)) = box27928_0_gram0_run0 := by decide +kernel

private theorem box27928_0_gram0_run : box27928_0_start.bind (run row27928Orientation.signs 2 0x2130b398) = box27928_0_gram0_run0 :=
  box27928_0_gram0_run0_eq

private def box27928_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram0_run0 0 0 1 6 (107995360240737) false).map Grid.toRows)
private def box27928_0_gram0_left : Option (Grid 12) := box27928_0_gram0_leftRows.map Grid.ofRows
private theorem box27928_0_gram0_left_eq : splitChild? row27928Orientation.signs box27928_0_gram0_run0 0 0 1 6 (107995360240737) false = box27928_0_gram0_left := by decide +kernel

private def box27928_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram0_run0 0 0 1 6 (107995360240737) true).map Grid.toRows)
private def box27928_0_gram0_right : Option (Grid 12) := box27928_0_gram0_rightRows.map Grid.ofRows
private theorem box27928_0_gram0_right_eq : splitChild? row27928Orientation.signs box27928_0_gram0_run0 0 0 1 6 (107995360240737) true = box27928_0_gram0_right := by decide +kernel

private theorem box27928_0_gram1_run : box27928_0_gram0_left.bind (run row27928Orientation.signs 0 0x0) = box27928_0_gram0_left :=
  run_from_zero row27928Orientation.signs 0 box27928_0_gram0_left

private def box27928_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram0_left 0 0 1 9 (111320701832466) false).map Grid.toRows)
private def box27928_0_gram1_left : Option (Grid 12) := box27928_0_gram1_leftRows.map Grid.ofRows
private theorem box27928_0_gram1_left_eq : splitChild? row27928Orientation.signs box27928_0_gram0_left 0 0 1 9 (111320701832466) false = box27928_0_gram1_left := by decide +kernel

private def box27928_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram0_left 0 0 1 9 (111320701832466) true).map Grid.toRows)
private def box27928_0_gram1_right : Option (Grid 12) := box27928_0_gram1_rightRows.map Grid.ofRows
private theorem box27928_0_gram1_right_eq : splitChild? row27928Orientation.signs box27928_0_gram0_left 0 0 1 9 (111320701832466) true = box27928_0_gram1_right := by decide +kernel

private def box27928_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram1_left.bind (run row27928Orientation.signs 2 0x82308091))).map Grid.toRows)
private def box27928_0_gram2_run0 : Option (Grid 12) := box27928_0_gram2_run0Rows.map Grid.ofRows
private theorem box27928_0_gram2_run0_eq : (box27928_0_gram1_left.bind (run row27928Orientation.signs 2 0x82308091)) = box27928_0_gram2_run0 := by decide +kernel

private theorem box27928_0_gram2_run : box27928_0_gram1_left.bind (run row27928Orientation.signs 2 0x82308091) = box27928_0_gram2_run0 :=
  box27928_0_gram2_run0_eq

private def box27928_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram2_run0 0 0 1 6 (60802619157323) false).map Grid.toRows)
private def box27928_0_gram2_left : Option (Grid 12) := box27928_0_gram2_leftRows.map Grid.ofRows
private theorem box27928_0_gram2_left_eq : splitChild? row27928Orientation.signs box27928_0_gram2_run0 0 0 1 6 (60802619157323) false = box27928_0_gram2_left := by decide +kernel

private def box27928_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram2_run0 0 0 1 6 (60802619157323) true).map Grid.toRows)
private def box27928_0_gram2_right : Option (Grid 12) := box27928_0_gram2_rightRows.map Grid.ofRows
private theorem box27928_0_gram2_right_eq : splitChild? row27928Orientation.signs box27928_0_gram2_run0 0 0 1 6 (60802619157323) true = box27928_0_gram2_right := by decide +kernel

private theorem box27928_0_gram3_run : box27928_0_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_0_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_0_gram2_left

private def box27928_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram2_left 0 0 1 9 (64902393225976) false).map Grid.toRows)
private def box27928_0_gram3_left : Option (Grid 12) := box27928_0_gram3_leftRows.map Grid.ofRows
private theorem box27928_0_gram3_left_eq : splitChild? row27928Orientation.signs box27928_0_gram2_left 0 0 1 9 (64902393225976) false = box27928_0_gram3_left := by decide +kernel

private def box27928_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram2_left 0 0 1 9 (64902393225976) true).map Grid.toRows)
private def box27928_0_gram3_right : Option (Grid 12) := box27928_0_gram3_rightRows.map Grid.ofRows
private theorem box27928_0_gram3_right_eq : splitChild? row27928Orientation.signs box27928_0_gram2_left 0 0 1 9 (64902393225976) true = box27928_0_gram3_right := by decide +kernel

private def box27928_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram3_left.bind (run row27928Orientation.signs 29 0xb386b653b386b653b386b653b386b653b386b653b386b6533210b386b653a0912190b386a186b083b65386918091b398b986b685856381638691))).map Grid.toRows)
private def box27928_0_gram4_run0 : Option (Grid 12) := box27928_0_gram4_run0Rows.map Grid.ofRows
private theorem box27928_0_gram4_run0_eq : (box27928_0_gram3_left.bind (run row27928Orientation.signs 29 0xb386b653b386b653b386b653b386b653b386b653b386b6533210b386b653a0912190b386a186b083b65386918091b398b986b685856381638691)) = box27928_0_gram4_run0 := by decide +kernel

private theorem box27928_0_gram4_run : box27928_0_gram3_left.bind (run row27928Orientation.signs 29 0xb386b653b386b653b386b653b386b653b386b653b386b6533210b386b653a0912190b386a186b083b65386918091b398b986b685856381638691) = box27928_0_gram4_run0 :=
  box27928_0_gram4_run0_eq

private def box27928_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram4_run0 0 0 1 6 (37206248615616) false).map Grid.toRows)
private def box27928_0_gram4_left : Option (Grid 12) := box27928_0_gram4_leftRows.map Grid.ofRows
private theorem box27928_0_gram4_left_eq : splitChild? row27928Orientation.signs box27928_0_gram4_run0 0 0 1 6 (37206248615616) false = box27928_0_gram4_left := by decide +kernel

private def box27928_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram4_run0 0 0 1 6 (37206248615616) true).map Grid.toRows)
private def box27928_0_gram4_right : Option (Grid 12) := box27928_0_gram4_rightRows.map Grid.ofRows
private theorem box27928_0_gram4_right_eq : splitChild? row27928Orientation.signs box27928_0_gram4_run0 0 0 1 6 (37206248615616) true = box27928_0_gram4_right := by decide +kernel

private def box27928_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram4_left.bind (run row27928Orientation.signs 30 0x4320321042b743a13261b4a0b4904290213063b8ba96ba86a386a186a08680b3b983b2838163b653b053869182915361926132615061635160316021))).map Grid.toRows)
private def box27928_0_gram5_run0 : Option (Grid 12) := box27928_0_gram5_run0Rows.map Grid.ofRows
private theorem box27928_0_gram5_run0_eq : (box27928_0_gram4_left.bind (run row27928Orientation.signs 30 0x4320321042b743a13261b4a0b4904290213063b8ba96ba86a386a186a08680b3b983b2838163b653b053869182915361926132615061635160316021)) = box27928_0_gram5_run0 := by decide +kernel

private theorem box27928_0_gram5_run : box27928_0_gram4_left.bind (run row27928Orientation.signs 30 0x4320321042b743a13261b4a0b4904290213063b8ba96ba86a386a186a08680b3b983b2838163b653b053869182915361926132615061635160316021) = box27928_0_gram5_run0 :=
  box27928_0_gram5_run0_eq

def box27928_0_gram5 : Tree 12 := .close 30 0x4320321042b743a13261b4a0b4904290213063b8ba96ba86a386a186a08680b3b983b2838163b653b053869182915361926132615061635160316021
private theorem box27928_0_gram5_checked : box27928_0_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_0_gram5_run (by decide +kernel)

private def box27928_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram4_right.bind (run row27928Orientation.signs 12 0x942042b7b2838261b490b98394a1b051b186a18650616031))).map Grid.toRows)
private def box27928_0_gram6_run0 : Option (Grid 12) := box27928_0_gram6_run0Rows.map Grid.ofRows
private theorem box27928_0_gram6_run0_eq : (box27928_0_gram4_right.bind (run row27928Orientation.signs 12 0x942042b7b2838261b490b98394a1b051b186a18650616031)) = box27928_0_gram6_run0 := by decide +kernel

private theorem box27928_0_gram6_run : box27928_0_gram4_right.bind (run row27928Orientation.signs 12 0x942042b7b2838261b490b98394a1b051b186a18650616031) = box27928_0_gram6_run0 :=
  box27928_0_gram6_run0_eq

def box27928_0_gram6 : Tree 12 := .close 12 0x942042b7b2838261b490b98394a1b051b186a18650616031
private theorem box27928_0_gram6_checked : box27928_0_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram6_run (by decide +kernel)

def box27928_0_gram4 : Tree 12 := .split 29 0xb386b653b386b653b386b653b386b653b386b653b386b6533210b386b653a0912190b386a186b083b65386918091b398b986b685856381638691 1 6 (37206248615616) box27928_0_gram5 box27928_0_gram6
private theorem box27928_0_gram4_checked : box27928_0_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_0_gram4_run box27928_0_gram4_left_eq box27928_0_gram4_right_eq box27928_0_gram5_checked box27928_0_gram6_checked

private def box27928_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram3_right.bind (run row27928Orientation.signs 4 0x3210219081939031))).map Grid.toRows)
private def box27928_0_gram7_run0 : Option (Grid 12) := box27928_0_gram7_run0Rows.map Grid.ofRows
private theorem box27928_0_gram7_run0_eq : (box27928_0_gram3_right.bind (run row27928Orientation.signs 4 0x3210219081939031)) = box27928_0_gram7_run0 := by decide +kernel

private theorem box27928_0_gram7_run : box27928_0_gram3_right.bind (run row27928Orientation.signs 4 0x3210219081939031) = box27928_0_gram7_run0 :=
  box27928_0_gram7_run0_eq

private def box27928_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram7_run0 0 0 1 6 (37206248615616) false).map Grid.toRows)
private def box27928_0_gram7_left : Option (Grid 12) := box27928_0_gram7_leftRows.map Grid.ofRows
private theorem box27928_0_gram7_left_eq : splitChild? row27928Orientation.signs box27928_0_gram7_run0 0 0 1 6 (37206248615616) false = box27928_0_gram7_left := by decide +kernel

private def box27928_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram7_run0 0 0 1 6 (37206248615616) true).map Grid.toRows)
private def box27928_0_gram7_right : Option (Grid 12) := box27928_0_gram7_rightRows.map Grid.ofRows
private theorem box27928_0_gram7_right_eq : splitChild? row27928Orientation.signs box27928_0_gram7_run0 0 0 1 6 (37206248615616) true = box27928_0_gram7_right := by decide +kernel

private def box27928_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram7_left.bind (run row27928Orientation.signs 32 0x942042b7b28392618261b490b983409194a03210b398b986b685b065b983b0838563a09180918561a03190312130b398a396b986a386a18686939163b6538691536132615061635160316021))).map Grid.toRows)
private def box27928_0_gram8_run0 : Option (Grid 12) := box27928_0_gram8_run0Rows.map Grid.ofRows
private theorem box27928_0_gram8_run0_eq : (box27928_0_gram7_left.bind (run row27928Orientation.signs 32 0x942042b7b28392618261b490b983409194a03210b398b986b685b065b983b0838563a09180918561a03190312130b398a396b986a386a18686939163b6538691536132615061635160316021)) = box27928_0_gram8_run0 := by decide +kernel

private def box27928_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram8_run0.bind (run row27928Orientation.signs 6 0x942042b7b28392618261b490))).map Grid.toRows)
private def box27928_0_gram8_run32 : Option (Grid 12) := box27928_0_gram8_run32Rows.map Grid.ofRows
private theorem box27928_0_gram8_run32_eq : (box27928_0_gram8_run0.bind (run row27928Orientation.signs 6 0x942042b7b28392618261b490)) = box27928_0_gram8_run32 := by decide +kernel

private theorem box27928_0_gram8_run : box27928_0_gram7_left.bind (run row27928Orientation.signs 38 0x942042b7b28392618261b490b983409194a03210b398b986b685b065b983b0838563a09180918561a03190312130b398a396b986a386a18686939163b6538691536132615061635160316021) = box27928_0_gram8_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x942042b7b28392618261b490b983409194a03210b398b986b685b065b983b0838563a09180918561a03190312130b398a396b986a386a18686939163b6538691536132615061635160316021 box27928_0_gram8_run0_eq (box27928_0_gram8_run32_eq)

def box27928_0_gram8 : Tree 12 := .close 38 0x942042b7b28392618261b490b983409194a03210b398b986b685b065b983b0838563a09180918561a03190312130b398a396b986a386a18686939163b6538691536132615061635160316021
private theorem box27928_0_gram8_checked : box27928_0_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box27928_0_gram8_run (by decide +kernel)

private def box27928_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram7_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_0_gram9_run0 : Option (Grid 12) := box27928_0_gram9_run0Rows.map Grid.ofRows
private theorem box27928_0_gram9_run0_eq : (box27928_0_gram7_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_0_gram9_run0 := by decide +kernel

private theorem box27928_0_gram9_run : box27928_0_gram7_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_0_gram9_run0 :=
  box27928_0_gram9_run0_eq

private def box27928_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram9_run0 0 0 1 9 (88111547529221) false).map Grid.toRows)
private def box27928_0_gram9_left : Option (Grid 12) := box27928_0_gram9_leftRows.map Grid.ofRows
private theorem box27928_0_gram9_left_eq : splitChild? row27928Orientation.signs box27928_0_gram9_run0 0 0 1 9 (88111547529221) false = box27928_0_gram9_left := by decide +kernel

private def box27928_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram9_run0 0 0 1 9 (88111547529221) true).map Grid.toRows)
private def box27928_0_gram9_right : Option (Grid 12) := box27928_0_gram9_rightRows.map Grid.ofRows
private theorem box27928_0_gram9_right_eq : splitChild? row27928Orientation.signs box27928_0_gram9_run0 0 0 1 9 (88111547529221) true = box27928_0_gram9_right := by decide +kernel

private def box27928_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram9_left.bind (run row27928Orientation.signs 32 0xb283b273b372734242903210b39842b77364b983b283739273827642649143918291429194a0b4902190b94097403210b386b685b983b653a06232914091b38185618261b051974194a063a9a296a386b186b68571827082a0628691a391a2918291a091a08185619261506160212190a1968193b083a062869180916091926190312190))).map Grid.toRows)
private def box27928_0_gram10_run0 : Option (Grid 12) := box27928_0_gram10_run0Rows.map Grid.ofRows
private theorem box27928_0_gram10_run0_eq : (box27928_0_gram9_left.bind (run row27928Orientation.signs 32 0xb283b273b372734242903210b39842b77364b983b283739273827642649143918291429194a0b4902190b94097403210b386b685b983b653a06232914091b38185618261b051974194a063a9a296a386b186b68571827082a0628691a391a2918291a091a08185619261506160212190a1968193b083a062869180916091926190312190)) = box27928_0_gram10_run0 := by decide +kernel

private def box27928_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram10_run0.bind (run row27928Orientation.signs 32 0xb283b273b372734242903210b39842b77364b983b283739273827642649143918291429194a0b4902190b94097403210b386b685b983b653a06232914091b38185618261))).map Grid.toRows)
private def box27928_0_gram10_run32 : Option (Grid 12) := box27928_0_gram10_run32Rows.map Grid.ofRows
private theorem box27928_0_gram10_run32_eq : (box27928_0_gram10_run0.bind (run row27928Orientation.signs 32 0xb283b273b372734242903210b39842b77364b983b283739273827642649143918291429194a0b4902190b94097403210b386b685b983b653a06232914091b38185618261)) = box27928_0_gram10_run32 := by decide +kernel

private def box27928_0_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram10_run32.bind (run row27928Orientation.signs 2 0xb283b273))).map Grid.toRows)
private def box27928_0_gram10_run64 : Option (Grid 12) := box27928_0_gram10_run64Rows.map Grid.ofRows
private theorem box27928_0_gram10_run64_eq : (box27928_0_gram10_run32.bind (run row27928Orientation.signs 2 0xb283b273)) = box27928_0_gram10_run64 := by decide +kernel

private theorem box27928_0_gram10_run : box27928_0_gram9_left.bind (run row27928Orientation.signs 66 0xb283b273b372734242903210b39842b77364b983b283739273827642649143918291429194a0b4902190b94097403210b386b685b983b653a06232914091b38185618261b051974194a063a9a296a386b186b68571827082a0628691a391a2918291a091a08185619261506160212190a1968193b083a062869180916091926190312190) = box27928_0_gram10_run64 :=
  run_from_eq row27928Orientation.signs 32 34 0xb283b273b372734242903210b39842b77364b983b283739273827642649143918291429194a0b4902190b94097403210b386b685b983b653a06232914091b38185618261b051974194a063a9a296a386b186b68571827082a0628691a391a2918291a091a08185619261506160212190a1968193b083a062869180916091926190312190 box27928_0_gram10_run0_eq (run_from_eq row27928Orientation.signs 32 2 0xb283b273b372734242903210b39842b77364b983b283739273827642649143918291429194a0b4902190b94097403210b386b685b983b653a06232914091b38185618261 box27928_0_gram10_run32_eq (box27928_0_gram10_run64_eq))

def box27928_0_gram10 : Tree 12 := .close 66 0xb283b273b372734242903210b39842b77364b983b283739273827642649143918291429194a0b4902190b94097403210b386b685b983b653a06232914091b38185618261b051974194a063a9a296a386b186b68571827082a0628691a391a2918291a091a08185619261506160212190a1968193b083a062869180916091926190312190
private theorem box27928_0_gram10_checked : box27928_0_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27928_0_gram10_run (by decide +kernel)

private def box27928_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram9_right.bind (run row27928Orientation.signs 32 0x84212130321084b742b7b486b6858274876481932193b28387637392b38273828472764291328691849164918291429132918561b451b2519741543192318621852194a02130321084938193b283b1827182a062913286914391829132914091b2519231602194a021303210a29681932193a062a291329152619231903160212190))).map Grid.toRows)
private def box27928_0_gram11_run0 : Option (Grid 12) := box27928_0_gram11_run0Rows.map Grid.ofRows
private theorem box27928_0_gram11_run0_eq : (box27928_0_gram9_right.bind (run row27928Orientation.signs 32 0x84212130321084b742b7b486b6858274876481932193b28387637392b38273828472764291328691849164918291429132918561b451b2519741543192318621852194a02130321084938193b283b1827182a062913286914391829132914091b2519231602194a021303210a29681932193a062a291329152619231903160212190)) = box27928_0_gram11_run0 := by decide +kernel

private def box27928_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram11_run0.bind (run row27928Orientation.signs 32 0x84212130321084b742b7b486b6858274876481932193b28387637392b38273828472764291328691849164918291429132918561b451b25197415431923186218521))).map Grid.toRows)
private def box27928_0_gram11_run32 : Option (Grid 12) := box27928_0_gram11_run32Rows.map Grid.ofRows
private theorem box27928_0_gram11_run32_eq : (box27928_0_gram11_run0.bind (run row27928Orientation.signs 32 0x84212130321084b742b7b486b6858274876481932193b28387637392b38273828472764291328691849164918291429132918561b451b25197415431923186218521)) = box27928_0_gram11_run32 := by decide +kernel

private def box27928_0_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram11_run32.bind (run row27928Orientation.signs 1 0x8421))).map Grid.toRows)
private def box27928_0_gram11_run64 : Option (Grid 12) := box27928_0_gram11_run64Rows.map Grid.ofRows
private theorem box27928_0_gram11_run64_eq : (box27928_0_gram11_run32.bind (run row27928Orientation.signs 1 0x8421)) = box27928_0_gram11_run64 := by decide +kernel

private theorem box27928_0_gram11_run : box27928_0_gram9_right.bind (run row27928Orientation.signs 65 0x84212130321084b742b7b486b6858274876481932193b28387637392b38273828472764291328691849164918291429132918561b451b2519741543192318621852194a02130321084938193b283b1827182a062913286914391829132914091b2519231602194a021303210a29681932193a062a291329152619231903160212190) = box27928_0_gram11_run64 :=
  run_from_eq row27928Orientation.signs 32 33 0x84212130321084b742b7b486b6858274876481932193b28387637392b38273828472764291328691849164918291429132918561b451b2519741543192318621852194a02130321084938193b283b1827182a062913286914391829132914091b2519231602194a021303210a29681932193a062a291329152619231903160212190 box27928_0_gram11_run0_eq (run_from_eq row27928Orientation.signs 32 1 0x84212130321084b742b7b486b6858274876481932193b28387637392b38273828472764291328691849164918291429132918561b451b25197415431923186218521 box27928_0_gram11_run32_eq (box27928_0_gram11_run64_eq))

def box27928_0_gram11 : Tree 12 := .close 65 0x84212130321084b742b7b486b6858274876481932193b28387637392b38273828472764291328691849164918291429132918561b451b2519741543192318621852194a02130321084938193b283b1827182a062913286914391829132914091b2519231602194a021303210a29681932193a062a291329152619231903160212190
private theorem box27928_0_gram11_checked : box27928_0_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram11_run (by decide +kernel)

def box27928_0_gram9 : Tree 12 := .split 2 0xa1966031 1 9 (88111547529221) box27928_0_gram10 box27928_0_gram11
private theorem box27928_0_gram9_checked : box27928_0_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_0_gram9_run box27928_0_gram9_left_eq box27928_0_gram9_right_eq box27928_0_gram10_checked box27928_0_gram11_checked

def box27928_0_gram7 : Tree 12 := .split 4 0x3210219081939031 1 6 (37206248615616) box27928_0_gram8 box27928_0_gram9
private theorem box27928_0_gram7_checked : box27928_0_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_0_gram7_run box27928_0_gram7_left_eq box27928_0_gram7_right_eq box27928_0_gram8_checked box27928_0_gram9_checked

def box27928_0_gram3 : Tree 12 := .split 0 0x0 1 9 (64902393225976) box27928_0_gram4 box27928_0_gram7
private theorem box27928_0_gram3_checked : box27928_0_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_0_gram3_run box27928_0_gram3_left_eq box27928_0_gram3_right_eq box27928_0_gram4_checked box27928_0_gram7_checked

private theorem box27928_0_gram12_run : box27928_0_gram2_right.bind (run row27928Orientation.signs 0 0x0) = box27928_0_gram2_right :=
  run_from_zero row27928Orientation.signs 0 box27928_0_gram2_right

private def box27928_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram2_right 0 0 1 9 (64902393225976) false).map Grid.toRows)
private def box27928_0_gram12_left : Option (Grid 12) := box27928_0_gram12_leftRows.map Grid.ofRows
private theorem box27928_0_gram12_left_eq : splitChild? row27928Orientation.signs box27928_0_gram2_right 0 0 1 9 (64902393225976) false = box27928_0_gram12_left := by decide +kernel

private def box27928_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram2_right 0 0 1 9 (64902393225976) true).map Grid.toRows)
private def box27928_0_gram12_right : Option (Grid 12) := box27928_0_gram12_rightRows.map Grid.ofRows
private theorem box27928_0_gram12_right_eq : splitChild? row27928Orientation.signs box27928_0_gram2_right 0 0 1 9 (64902393225976) true = box27928_0_gram12_right := by decide +kernel

private theorem box27928_0_gram13_run : box27928_0_gram12_left.bind (run row27928Orientation.signs 0 0x0) = box27928_0_gram12_left :=
  run_from_zero row27928Orientation.signs 0 box27928_0_gram12_left

private def box27928_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram12_left 0 0 1 6 (84398989699030) false).map Grid.toRows)
private def box27928_0_gram13_left : Option (Grid 12) := box27928_0_gram13_leftRows.map Grid.ofRows
private theorem box27928_0_gram13_left_eq : splitChild? row27928Orientation.signs box27928_0_gram12_left 0 0 1 6 (84398989699030) false = box27928_0_gram13_left := by decide +kernel

private def box27928_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram12_left 0 0 1 6 (84398989699030) true).map Grid.toRows)
private def box27928_0_gram13_right : Option (Grid 12) := box27928_0_gram13_rightRows.map Grid.ofRows
private theorem box27928_0_gram13_right_eq : splitChild? row27928Orientation.signs box27928_0_gram12_left 0 0 1 6 (84398989699030) true = box27928_0_gram13_right := by decide +kernel

private def box27928_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram13_left.bind (run row27928Orientation.signs 1 0xa196))).map Grid.toRows)
private def box27928_0_gram14_run0 : Option (Grid 12) := box27928_0_gram14_run0Rows.map Grid.ofRows
private theorem box27928_0_gram14_run0_eq : (box27928_0_gram13_left.bind (run row27928Orientation.signs 1 0xa196)) = box27928_0_gram14_run0 := by decide +kernel

private theorem box27928_0_gram14_run : box27928_0_gram13_left.bind (run row27928Orientation.signs 1 0xa196) = box27928_0_gram14_run0 :=
  box27928_0_gram14_run0_eq

private def box27928_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram14_run0 0 0 1 9 (41693238922731) false).map Grid.toRows)
private def box27928_0_gram14_left : Option (Grid 12) := box27928_0_gram14_leftRows.map Grid.ofRows
private theorem box27928_0_gram14_left_eq : splitChild? row27928Orientation.signs box27928_0_gram14_run0 0 0 1 9 (41693238922731) false = box27928_0_gram14_left := by decide +kernel

private def box27928_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram14_run0 0 0 1 9 (41693238922731) true).map Grid.toRows)
private def box27928_0_gram14_right : Option (Grid 12) := box27928_0_gram14_rightRows.map Grid.ofRows
private theorem box27928_0_gram14_right_eq : splitChild? row27928Orientation.signs box27928_0_gram14_run0 0 0 1 9 (41693238922731) true = box27928_0_gram14_right := by decide +kernel

private def box27928_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram14_left.bind (run row27928Orientation.signs 30 0x42b7b25342915261326194a0b4902190b398b986b983b6534091b05194a0b398b986b186b983b083b653a09180915061a0316031b398a196b9868691))).map Grid.toRows)
private def box27928_0_gram15_run0 : Option (Grid 12) := box27928_0_gram15_run0Rows.map Grid.ofRows
private theorem box27928_0_gram15_run0_eq : (box27928_0_gram14_left.bind (run row27928Orientation.signs 30 0x42b7b25342915261326194a0b4902190b398b986b983b6534091b05194a0b398b986b186b983b083b653a09180915061a0316031b398a196b9868691)) = box27928_0_gram15_run0 := by decide +kernel

private theorem box27928_0_gram15_run : box27928_0_gram14_left.bind (run row27928Orientation.signs 30 0x42b7b25342915261326194a0b4902190b398b986b983b6534091b05194a0b398b986b186b983b083b653a09180915061a0316031b398a196b9868691) = box27928_0_gram15_run0 :=
  box27928_0_gram15_run0_eq

def box27928_0_gram15 : Tree 12 := .close 30 0x42b7b25342915261326194a0b4902190b398b986b983b6534091b05194a0b398b986b186b983b083b653a09180915061a0316031b398a196b9868691
private theorem box27928_0_gram15_checked : box27928_0_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27928_0_gram15_run (by decide +kernel)

private def box27928_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram14_right.bind (run row27928Orientation.signs 32 0x42b7b28382914291329194a0b4903210b986b386b9839083b65380914091b05194a02190b386b1869083b653a06280914091a296b386b685908394a18691809185619261506185212190a1968193b0838691a2918291809160919261526190312190))).map Grid.toRows)
private def box27928_0_gram16_run0 : Option (Grid 12) := box27928_0_gram16_run0Rows.map Grid.ofRows
private theorem box27928_0_gram16_run0_eq : (box27928_0_gram14_right.bind (run row27928Orientation.signs 32 0x42b7b28382914291329194a0b4903210b986b386b9839083b65380914091b05194a02190b386b1869083b653a06280914091a296b386b685908394a18691809185619261506185212190a1968193b0838691a2918291809160919261526190312190)) = box27928_0_gram16_run0 := by decide +kernel

private def box27928_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram16_run0.bind (run row27928Orientation.signs 17 0x42b7b28382914291329194a0b4903210b986b386b9839083b65380914091b05194a0))).map Grid.toRows)
private def box27928_0_gram16_run32 : Option (Grid 12) := box27928_0_gram16_run32Rows.map Grid.ofRows
private theorem box27928_0_gram16_run32_eq : (box27928_0_gram16_run0.bind (run row27928Orientation.signs 17 0x42b7b28382914291329194a0b4903210b986b386b9839083b65380914091b05194a0)) = box27928_0_gram16_run32 := by decide +kernel

private theorem box27928_0_gram16_run : box27928_0_gram14_right.bind (run row27928Orientation.signs 49 0x42b7b28382914291329194a0b4903210b986b386b9839083b65380914091b05194a02190b386b1869083b653a06280914091a296b386b685908394a18691809185619261506185212190a1968193b0838691a2918291809160919261526190312190) = box27928_0_gram16_run32 :=
  run_from_eq row27928Orientation.signs 32 17 0x42b7b28382914291329194a0b4903210b986b386b9839083b65380914091b05194a02190b386b1869083b653a06280914091a296b386b685908394a18691809185619261506185212190a1968193b0838691a2918291809160919261526190312190 box27928_0_gram16_run0_eq (box27928_0_gram16_run32_eq)

def box27928_0_gram16 : Tree 12 := .close 49 0x42b7b28382914291329194a0b4903210b986b386b9839083b65380914091b05194a02190b386b1869083b653a06280914091a296b386b685908394a18691809185619261506185212190a1968193b0838691a2918291809160919261526190312190
private theorem box27928_0_gram16_checked : box27928_0_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram16_run (by decide +kernel)

def box27928_0_gram14 : Tree 12 := .split 1 0xa196 1 9 (41693238922731) box27928_0_gram15 box27928_0_gram16
private theorem box27928_0_gram14_checked : box27928_0_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box27928_0_gram14_run box27928_0_gram14_left_eq box27928_0_gram14_right_eq box27928_0_gram15_checked box27928_0_gram16_checked

private def box27928_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram13_right.bind (run row27928Orientation.signs 1 0xa196))).map Grid.toRows)
private def box27928_0_gram17_run0 : Option (Grid 12) := box27928_0_gram17_run0Rows.map Grid.ofRows
private theorem box27928_0_gram17_run0_eq : (box27928_0_gram13_right.bind (run row27928Orientation.signs 1 0xa196)) = box27928_0_gram17_run0 := by decide +kernel

private theorem box27928_0_gram17_run : box27928_0_gram13_right.bind (run row27928Orientation.signs 1 0xa196) = box27928_0_gram17_run0 :=
  box27928_0_gram17_run0_eq

private def box27928_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram17_run0 0 0 1 9 (41693238922731) false).map Grid.toRows)
private def box27928_0_gram17_left : Option (Grid 12) := box27928_0_gram17_leftRows.map Grid.ofRows
private theorem box27928_0_gram17_left_eq : splitChild? row27928Orientation.signs box27928_0_gram17_run0 0 0 1 9 (41693238922731) false = box27928_0_gram17_left := by decide +kernel

private def box27928_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram17_run0 0 0 1 9 (41693238922731) true).map Grid.toRows)
private def box27928_0_gram17_right : Option (Grid 12) := box27928_0_gram17_rightRows.map Grid.ofRows
private theorem box27928_0_gram17_right_eq : splitChild? row27928Orientation.signs box27928_0_gram17_run0 0 0 1 9 (41693238922731) true = box27928_0_gram17_right := by decide +kernel

private def box27928_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram17_left.bind (run row27928Orientation.signs 32 0x9421942042b7b253526194a0b49021903210b986b386b983b0839083b6534291b091409194a0b386b186b983b653b986b386b653409194a0b386b653a062a296b386b653b386b6856083856394a186918091856181938691a291609192612190))).map Grid.toRows)
private def box27928_0_gram18_run0 : Option (Grid 12) := box27928_0_gram18_run0Rows.map Grid.ofRows
private theorem box27928_0_gram18_run0_eq : (box27928_0_gram17_left.bind (run row27928Orientation.signs 32 0x9421942042b7b253526194a0b49021903210b986b386b983b0839083b6534291b091409194a0b386b186b983b653b986b386b653409194a0b386b653a062a296b386b653b386b6856083856394a186918091856181938691a291609192612190)) = box27928_0_gram18_run0 := by decide +kernel

private def box27928_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram18_run0.bind (run row27928Orientation.signs 16 0x9421942042b7b253526194a0b49021903210b986b386b983b0839083b6534291))).map Grid.toRows)
private def box27928_0_gram18_run32 : Option (Grid 12) := box27928_0_gram18_run32Rows.map Grid.ofRows
private theorem box27928_0_gram18_run32_eq : (box27928_0_gram18_run0.bind (run row27928Orientation.signs 16 0x9421942042b7b253526194a0b49021903210b986b386b983b0839083b6534291)) = box27928_0_gram18_run32 := by decide +kernel

private theorem box27928_0_gram18_run : box27928_0_gram17_left.bind (run row27928Orientation.signs 48 0x9421942042b7b253526194a0b49021903210b986b386b983b0839083b6534291b091409194a0b386b186b983b653b986b386b653409194a0b386b653a062a296b386b653b386b6856083856394a186918091856181938691a291609192612190) = box27928_0_gram18_run32 :=
  run_from_eq row27928Orientation.signs 32 16 0x9421942042b7b253526194a0b49021903210b986b386b983b0839083b6534291b091409194a0b386b186b983b653b986b386b653409194a0b386b653a062a296b386b653b386b6856083856394a186918091856181938691a291609192612190 box27928_0_gram18_run0_eq (box27928_0_gram18_run32_eq)

def box27928_0_gram18 : Tree 12 := .close 48 0x9421942042b7b253526194a0b49021903210b986b386b983b0839083b6534291b091409194a0b386b186b983b653b986b386b653409194a0b386b653a062a296b386b653b386b6856083856394a186918091856181938691a291609192612190
private theorem box27928_0_gram18_checked : box27928_0_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27928_0_gram18_run (by decide +kernel)

private def box27928_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram17_right.bind (run row27928Orientation.signs 32 0x42b7b463b653b253649143914291532194a02190b386b6859083a0628691329180918561526132618621852160212190a2968193526360926391a29182913291926190312190))).map Grid.toRows)
private def box27928_0_gram19_run0 : Option (Grid 12) := box27928_0_gram19_run0Rows.map Grid.ofRows
private theorem box27928_0_gram19_run0_eq : (box27928_0_gram17_right.bind (run row27928Orientation.signs 32 0x42b7b463b653b253649143914291532194a02190b386b6859083a0628691329180918561526132618621852160212190a2968193526360926391a29182913291926190312190)) = box27928_0_gram19_run0 := by decide +kernel

private def box27928_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram19_run0.bind (run row27928Orientation.signs 3 0x42b7b463b653))).map Grid.toRows)
private def box27928_0_gram19_run32 : Option (Grid 12) := box27928_0_gram19_run32Rows.map Grid.ofRows
private theorem box27928_0_gram19_run32_eq : (box27928_0_gram19_run0.bind (run row27928Orientation.signs 3 0x42b7b463b653)) = box27928_0_gram19_run32 := by decide +kernel

private theorem box27928_0_gram19_run : box27928_0_gram17_right.bind (run row27928Orientation.signs 35 0x42b7b463b653b253649143914291532194a02190b386b6859083a0628691329180918561526132618621852160212190a2968193526360926391a29182913291926190312190) = box27928_0_gram19_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0x42b7b463b653b253649143914291532194a02190b386b6859083a0628691329180918561526132618621852160212190a2968193526360926391a29182913291926190312190 box27928_0_gram19_run0_eq (box27928_0_gram19_run32_eq)

def box27928_0_gram19 : Tree 12 := .close 35 0x42b7b463b653b253649143914291532194a02190b386b6859083a0628691329180918561526132618621852160212190a2968193526360926391a29182913291926190312190
private theorem box27928_0_gram19_checked : box27928_0_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram19_run (by decide +kernel)

def box27928_0_gram17 : Tree 12 := .split 1 0xa196 1 9 (41693238922731) box27928_0_gram18 box27928_0_gram19
private theorem box27928_0_gram17_checked : box27928_0_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box27928_0_gram17_run box27928_0_gram17_left_eq box27928_0_gram17_right_eq box27928_0_gram18_checked box27928_0_gram19_checked

def box27928_0_gram13 : Tree 12 := .split 0 0x0 1 6 (84398989699030) box27928_0_gram14 box27928_0_gram17
private theorem box27928_0_gram13_checked : box27928_0_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box27928_0_gram13_run box27928_0_gram13_left_eq box27928_0_gram13_right_eq box27928_0_gram14_checked box27928_0_gram17_checked

private def box27928_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram12_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031))).map Grid.toRows)
private def box27928_0_gram20_run0 : Option (Grid 12) := box27928_0_gram20_run0Rows.map Grid.ofRows
private theorem box27928_0_gram20_run0_eq : (box27928_0_gram12_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031)) = box27928_0_gram20_run0 := by decide +kernel

private theorem box27928_0_gram20_run : box27928_0_gram12_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031) = box27928_0_gram20_run0 :=
  box27928_0_gram20_run0_eq

private def box27928_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram20_run0 0 0 1 6 (84398989699030) false).map Grid.toRows)
private def box27928_0_gram20_left : Option (Grid 12) := box27928_0_gram20_leftRows.map Grid.ofRows
private theorem box27928_0_gram20_left_eq : splitChild? row27928Orientation.signs box27928_0_gram20_run0 0 0 1 6 (84398989699030) false = box27928_0_gram20_left := by decide +kernel

private def box27928_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram20_run0 0 0 1 6 (84398989699030) true).map Grid.toRows)
private def box27928_0_gram20_right : Option (Grid 12) := box27928_0_gram20_rightRows.map Grid.ofRows
private theorem box27928_0_gram20_right_eq : splitChild? row27928Orientation.signs box27928_0_gram20_run0 0 0 1 6 (84398989699030) true = box27928_0_gram20_right := by decide +kernel

private def box27928_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram20_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_0_gram21_run0 : Option (Grid 12) := box27928_0_gram21_run0Rows.map Grid.ofRows
private theorem box27928_0_gram21_run0_eq : (box27928_0_gram20_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_0_gram21_run0 := by decide +kernel

private theorem box27928_0_gram21_run : box27928_0_gram20_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_0_gram21_run0 :=
  box27928_0_gram21_run0_eq

private def box27928_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram21_run0 0 0 1 9 (88111547529221) false).map Grid.toRows)
private def box27928_0_gram21_left : Option (Grid 12) := box27928_0_gram21_leftRows.map Grid.ofRows
private theorem box27928_0_gram21_left_eq : splitChild? row27928Orientation.signs box27928_0_gram21_run0 0 0 1 9 (88111547529221) false = box27928_0_gram21_left := by decide +kernel

private def box27928_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram21_run0 0 0 1 9 (88111547529221) true).map Grid.toRows)
private def box27928_0_gram21_right : Option (Grid 12) := box27928_0_gram21_rightRows.map Grid.ofRows
private theorem box27928_0_gram21_right_eq : splitChild? row27928Orientation.signs box27928_0_gram21_run0 0 0 1 9 (88111547529221) true = box27928_0_gram21_right := by decide +kernel

private def box27928_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram21_left.bind (run row27928Orientation.signs 29 0x42b7b463b653649143914291b25194a02190b386b186b685a0628691856192615261862185212190a29681935263869182913291926190312190))).map Grid.toRows)
private def box27928_0_gram22_run0 : Option (Grid 12) := box27928_0_gram22_run0Rows.map Grid.ofRows
private theorem box27928_0_gram22_run0_eq : (box27928_0_gram21_left.bind (run row27928Orientation.signs 29 0x42b7b463b653649143914291b25194a02190b386b186b685a0628691856192615261862185212190a29681935263869182913291926190312190)) = box27928_0_gram22_run0 := by decide +kernel

private theorem box27928_0_gram22_run : box27928_0_gram21_left.bind (run row27928Orientation.signs 29 0x42b7b463b653649143914291b25194a02190b386b186b685a0628691856192615261862185212190a29681935263869182913291926190312190) = box27928_0_gram22_run0 :=
  box27928_0_gram22_run0_eq

def box27928_0_gram22 : Tree 12 := .close 29 0x42b7b463b653649143914291b25194a02190b386b186b685a0628691856192615261862185212190a29681935263869182913291926190312190
private theorem box27928_0_gram22_checked : box27928_0_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27928_0_gram22_run (by decide +kernel)

private def box27928_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram21_right.bind (run row27928Orientation.signs 3 0x321021963291))).map Grid.toRows)
private def box27928_0_gram23_run0 : Option (Grid 12) := box27928_0_gram23_run0Rows.map Grid.ofRows
private theorem box27928_0_gram23_run0_eq : (box27928_0_gram21_right.bind (run row27928Orientation.signs 3 0x321021963291)) = box27928_0_gram23_run0 := by decide +kernel

private theorem box27928_0_gram23_run : box27928_0_gram21_right.bind (run row27928Orientation.signs 3 0x321021963291) = box27928_0_gram23_run0 :=
  box27928_0_gram23_run0_eq

def box27928_0_gram23 : Tree 12 := .close 3 0x321021963291
private theorem box27928_0_gram23_checked : box27928_0_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram23_run (by decide +kernel)

def box27928_0_gram21 : Tree 12 := .split 1 0x6031 1 9 (88111547529221) box27928_0_gram22 box27928_0_gram23
private theorem box27928_0_gram21_checked : box27928_0_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box27928_0_gram21_run box27928_0_gram21_left_eq box27928_0_gram21_right_eq box27928_0_gram22_checked box27928_0_gram23_checked

private def box27928_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram20_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_0_gram24_run0 : Option (Grid 12) := box27928_0_gram24_run0Rows.map Grid.ofRows
private theorem box27928_0_gram24_run0_eq : (box27928_0_gram20_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_0_gram24_run0 := by decide +kernel

private theorem box27928_0_gram24_run : box27928_0_gram20_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_0_gram24_run0 :=
  box27928_0_gram24_run0_eq

def box27928_0_gram24 : Tree 12 := .close 2 0x92102196
private theorem box27928_0_gram24_checked : box27928_0_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram24_run (by decide +kernel)

def box27928_0_gram20 : Tree 12 := .split 5 0xa2912190a19681939031 1 6 (84398989699030) box27928_0_gram21 box27928_0_gram24
private theorem box27928_0_gram20_checked : box27928_0_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27928_0_gram20_run box27928_0_gram20_left_eq box27928_0_gram20_right_eq box27928_0_gram21_checked box27928_0_gram24_checked

def box27928_0_gram12 : Tree 12 := .split 0 0x0 1 9 (64902393225976) box27928_0_gram13 box27928_0_gram20
private theorem box27928_0_gram12_checked : box27928_0_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_0_gram12_run box27928_0_gram12_left_eq box27928_0_gram12_right_eq box27928_0_gram13_checked box27928_0_gram20_checked

def box27928_0_gram2 : Tree 12 := .split 2 0x82308091 1 6 (60802619157323) box27928_0_gram3 box27928_0_gram12
private theorem box27928_0_gram2_checked : box27928_0_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_0_gram2_run box27928_0_gram2_left_eq box27928_0_gram2_right_eq box27928_0_gram3_checked box27928_0_gram12_checked

private theorem box27928_0_gram25_run : box27928_0_gram1_right.bind (run row27928Orientation.signs 0 0x0) = box27928_0_gram1_right :=
  run_from_zero row27928Orientation.signs 0 box27928_0_gram1_right

private def box27928_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram1_right 0 0 1 6 (60802619157323) false).map Grid.toRows)
private def box27928_0_gram25_left : Option (Grid 12) := box27928_0_gram25_leftRows.map Grid.ofRows
private theorem box27928_0_gram25_left_eq : splitChild? row27928Orientation.signs box27928_0_gram1_right 0 0 1 6 (60802619157323) false = box27928_0_gram25_left := by decide +kernel

private def box27928_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram1_right 0 0 1 6 (60802619157323) true).map Grid.toRows)
private def box27928_0_gram25_right : Option (Grid 12) := box27928_0_gram25_rightRows.map Grid.ofRows
private theorem box27928_0_gram25_right_eq : splitChild? row27928Orientation.signs box27928_0_gram1_right 0 0 1 6 (60802619157323) true = box27928_0_gram25_right := by decide +kernel

private def box27928_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram25_left.bind (run row27928Orientation.signs 2 0x21606031))).map Grid.toRows)
private def box27928_0_gram26_run0 : Option (Grid 12) := box27928_0_gram26_run0Rows.map Grid.ofRows
private theorem box27928_0_gram26_run0_eq : (box27928_0_gram25_left.bind (run row27928Orientation.signs 2 0x21606031)) = box27928_0_gram26_run0 := by decide +kernel

private theorem box27928_0_gram26_run : box27928_0_gram25_left.bind (run row27928Orientation.signs 2 0x21606031) = box27928_0_gram26_run0 :=
  box27928_0_gram26_run0_eq

private def box27928_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram26_run0 0 0 1 9 (157739010438956) false).map Grid.toRows)
private def box27928_0_gram26_left : Option (Grid 12) := box27928_0_gram26_leftRows.map Grid.ofRows
private theorem box27928_0_gram26_left_eq : splitChild? row27928Orientation.signs box27928_0_gram26_run0 0 0 1 9 (157739010438956) false = box27928_0_gram26_left := by decide +kernel

private def box27928_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram26_run0 0 0 1 9 (157739010438956) true).map Grid.toRows)
private def box27928_0_gram26_right : Option (Grid 12) := box27928_0_gram26_rightRows.map Grid.ofRows
private theorem box27928_0_gram26_right_eq : splitChild? row27928Orientation.signs box27928_0_gram26_run0 0 0 1 9 (157739010438956) true = box27928_0_gram26_right := by decide +kernel

private def box27928_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram26_left.bind (run row27928Orientation.signs 5 0x91323210219332102190))).map Grid.toRows)
private def box27928_0_gram27_run0 : Option (Grid 12) := box27928_0_gram27_run0Rows.map Grid.ofRows
private theorem box27928_0_gram27_run0_eq : (box27928_0_gram26_left.bind (run row27928Orientation.signs 5 0x91323210219332102190)) = box27928_0_gram27_run0 := by decide +kernel

private theorem box27928_0_gram27_run : box27928_0_gram26_left.bind (run row27928Orientation.signs 5 0x91323210219332102190) = box27928_0_gram27_run0 :=
  box27928_0_gram27_run0_eq

def box27928_0_gram27 : Tree 12 := .close 5 0x91323210219332102190
private theorem box27928_0_gram27_checked : box27928_0_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box27928_0_gram27_run (by decide +kernel)

private def box27928_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram26_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_0_gram28_run0 : Option (Grid 12) := box27928_0_gram28_run0Rows.map Grid.ofRows
private theorem box27928_0_gram28_run0_eq : (box27928_0_gram26_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_0_gram28_run0 := by decide +kernel

private theorem box27928_0_gram28_run : box27928_0_gram26_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_0_gram28_run0 :=
  box27928_0_gram28_run0_eq

def box27928_0_gram28 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_0_gram28_checked : box27928_0_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram28_run (by decide +kernel)

def box27928_0_gram26 : Tree 12 := .split 2 0x21606031 1 9 (157739010438956) box27928_0_gram27 box27928_0_gram28
private theorem box27928_0_gram26_checked : box27928_0_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box27928_0_gram26_run box27928_0_gram26_left_eq box27928_0_gram26_right_eq box27928_0_gram27_checked box27928_0_gram28_checked

private def box27928_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram25_right.bind (run row27928Orientation.signs 6 0x923121902130321021969163))).map Grid.toRows)
private def box27928_0_gram29_run0 : Option (Grid 12) := box27928_0_gram29_run0Rows.map Grid.ofRows
private theorem box27928_0_gram29_run0_eq : (box27928_0_gram25_right.bind (run row27928Orientation.signs 6 0x923121902130321021969163)) = box27928_0_gram29_run0 := by decide +kernel

private theorem box27928_0_gram29_run : box27928_0_gram25_right.bind (run row27928Orientation.signs 6 0x923121902130321021969163) = box27928_0_gram29_run0 :=
  box27928_0_gram29_run0_eq

def box27928_0_gram29 : Tree 12 := .close 6 0x923121902130321021969163
private theorem box27928_0_gram29_checked : box27928_0_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram29_run (by decide +kernel)

def box27928_0_gram25 : Tree 12 := .split 0 0x0 1 6 (60802619157323) box27928_0_gram26 box27928_0_gram29
private theorem box27928_0_gram25_checked : box27928_0_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_0_gram25_run box27928_0_gram25_left_eq box27928_0_gram25_right_eq box27928_0_gram26_checked box27928_0_gram29_checked

def box27928_0_gram1 : Tree 12 := .split 0 0x0 1 9 (111320701832466) box27928_0_gram2 box27928_0_gram25
private theorem box27928_0_gram1_checked : box27928_0_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_0_gram1_run box27928_0_gram1_left_eq box27928_0_gram1_right_eq box27928_0_gram2_checked box27928_0_gram25_checked

private def box27928_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram0_right.bind (run row27928Orientation.signs 32 0xa29684636192a062649192615261862184a9a29694a02190a0628291a09143619261a29661929162a062a291926160212190a1966192916221908230916221902130321021969162))).map Grid.toRows)
private def box27928_0_gram30_run0 : Option (Grid 12) := box27928_0_gram30_run0Rows.map Grid.ofRows
private theorem box27928_0_gram30_run0_eq : (box27928_0_gram0_right.bind (run row27928Orientation.signs 32 0xa29684636192a062649192615261862184a9a29694a02190a0628291a09143619261a29661929162a062a291926160212190a1966192916221908230916221902130321021969162)) = box27928_0_gram30_run0 := by decide +kernel

private def box27928_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram30_run0.bind (run row27928Orientation.signs 4 0xa29684636192a062))).map Grid.toRows)
private def box27928_0_gram30_run32 : Option (Grid 12) := box27928_0_gram30_run32Rows.map Grid.ofRows
private theorem box27928_0_gram30_run32_eq : (box27928_0_gram30_run0.bind (run row27928Orientation.signs 4 0xa29684636192a062)) = box27928_0_gram30_run32 := by decide +kernel

private theorem box27928_0_gram30_run : box27928_0_gram0_right.bind (run row27928Orientation.signs 36 0xa29684636192a062649192615261862184a9a29694a02190a0628291a09143619261a29661929162a062a291926160212190a1966192916221908230916221902130321021969162) = box27928_0_gram30_run32 :=
  run_from_eq row27928Orientation.signs 32 4 0xa29684636192a062649192615261862184a9a29694a02190a0628291a09143619261a29661929162a062a291926160212190a1966192916221908230916221902130321021969162 box27928_0_gram30_run0_eq (box27928_0_gram30_run32_eq)

private def box27928_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram30_run32 0 0 1 9 (36391099740068) false).map Grid.toRows)
private def box27928_0_gram30_left : Option (Grid 12) := box27928_0_gram30_leftRows.map Grid.ofRows
private theorem box27928_0_gram30_left_eq : splitChild? row27928Orientation.signs box27928_0_gram30_run32 0 0 1 9 (36391099740068) false = box27928_0_gram30_left := by decide +kernel

private def box27928_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_0_gram30_run32 0 0 1 9 (36391099740068) true).map Grid.toRows)
private def box27928_0_gram30_right : Option (Grid 12) := box27928_0_gram30_rightRows.map Grid.ofRows
private theorem box27928_0_gram30_right_eq : splitChild? row27928Orientation.signs box27928_0_gram30_run32 0 0 1 9 (36391099740068) true = box27928_0_gram30_right := by decide +kernel

private def box27928_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram30_left.bind (run row27928Orientation.signs 28 0x9421942042b7b486b283b65384918291648192618621532194a021903210b3988193b9536192a06284918291429152619031952194a02190))).map Grid.toRows)
private def box27928_0_gram31_run0 : Option (Grid 12) := box27928_0_gram31_run0Rows.map Grid.ofRows
private theorem box27928_0_gram31_run0_eq : (box27928_0_gram30_left.bind (run row27928Orientation.signs 28 0x9421942042b7b486b283b65384918291648192618621532194a021903210b3988193b9536192a06284918291429152619031952194a02190)) = box27928_0_gram31_run0 := by decide +kernel

private theorem box27928_0_gram31_run : box27928_0_gram30_left.bind (run row27928Orientation.signs 28 0x9421942042b7b486b283b65384918291648192618621532194a021903210b3988193b9536192a06284918291429152619031952194a02190) = box27928_0_gram31_run0 :=
  box27928_0_gram31_run0_eq

def box27928_0_gram31 : Tree 12 := .close 28 0x9421942042b7b486b283b65384918291648192618621532194a021903210b3988193b9536192a06284918291429152619031952194a02190
private theorem box27928_0_gram31_checked : box27928_0_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box27928_0_gram31_run (by decide +kernel)

private def box27928_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_0_gram30_right.bind (run row27928Orientation.signs 4 0x3210219632912190))).map Grid.toRows)
private def box27928_0_gram32_run0 : Option (Grid 12) := box27928_0_gram32_run0Rows.map Grid.ofRows
private theorem box27928_0_gram32_run0_eq : (box27928_0_gram30_right.bind (run row27928Orientation.signs 4 0x3210219632912190)) = box27928_0_gram32_run0 := by decide +kernel

private theorem box27928_0_gram32_run : box27928_0_gram30_right.bind (run row27928Orientation.signs 4 0x3210219632912190) = box27928_0_gram32_run0 :=
  box27928_0_gram32_run0_eq

def box27928_0_gram32 : Tree 12 := .close 4 0x3210219632912190
private theorem box27928_0_gram32_checked : box27928_0_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box27928_0_gram32_run (by decide +kernel)

def box27928_0_gram30 : Tree 12 := .split 36 0xa29684636192a062649192615261862184a9a29694a02190a0628291a09143619261a29661929162a062a291926160212190a1966192916221908230916221902130321021969162 1 9 (36391099740068) box27928_0_gram31 box27928_0_gram32
private theorem box27928_0_gram30_checked : box27928_0_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_0_gram30_run box27928_0_gram30_left_eq box27928_0_gram30_right_eq box27928_0_gram31_checked box27928_0_gram32_checked

def box27928_0_gram0 : Tree 12 := .split 2 0x2130b398 1 6 (107995360240737) box27928_0_gram1 box27928_0_gram30
private theorem box27928_0_gram0_checked : box27928_0_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_0_start = true :=
  Tree.checkToFrom_split_eq box27928_0_gram0_run box27928_0_gram0_left_eq box27928_0_gram0_right_eq box27928_0_gram1_checked box27928_0_gram30_checked

def box27928_0 : CoherenceTree 12 := .box box27928_0_gram0

theorem box27928_0_checked : box27928_0.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27928_0_gram0)
    box27928_0_start_eq box27928_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
