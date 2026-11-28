module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box02.Bounds

/-! # Gram checks for row 23817 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram0_right.bind (run row23817Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box23817_2_gram6_run0 : Option (Grid 12) := box23817_2_gram6_run0Rows.map Grid.ofRows
private theorem box23817_2_gram6_run0_eq : (box23817_2_gram0_right.bind (run row23817Orientation.signs 2 0x21303210)) = box23817_2_gram6_run0 := by decide +kernel

private theorem box23817_2_gram6_run : box23817_2_gram0_right.bind (run row23817Orientation.signs 2 0x21303210) = box23817_2_gram6_run0 :=
  box23817_2_gram6_run0_eq

private def box23817_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram6_run0 0 0 0 7 (167089709655262) false).map Grid.toRows)
private def box23817_2_gram6_left : Option (Grid 12) := box23817_2_gram6_leftRows.map Grid.ofRows
private theorem box23817_2_gram6_left_eq : splitChild? row23817Orientation.signs box23817_2_gram6_run0 0 0 0 7 (167089709655262) false = box23817_2_gram6_left := by decide +kernel

private def box23817_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram6_run0 0 0 0 7 (167089709655262) true).map Grid.toRows)
private def box23817_2_gram6_right : Option (Grid 12) := box23817_2_gram6_rightRows.map Grid.ofRows
private theorem box23817_2_gram6_right_eq : splitChild? row23817Orientation.signs box23817_2_gram6_run0 0 0 0 7 (167089709655262) true = box23817_2_gram6_right := by decide +kernel

private theorem box23817_2_gram7_run : box23817_2_gram6_left.bind (run row23817Orientation.signs 0 0x0) = box23817_2_gram6_left :=
  run_from_zero row23817Orientation.signs 0 box23817_2_gram6_left

private def box23817_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram6_left 0 0 1 2 (78994580998040) false).map Grid.toRows)
private def box23817_2_gram7_left : Option (Grid 12) := box23817_2_gram7_leftRows.map Grid.ofRows
private theorem box23817_2_gram7_left_eq : splitChild? row23817Orientation.signs box23817_2_gram6_left 0 0 1 2 (78994580998040) false = box23817_2_gram7_left := by decide +kernel

private def box23817_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram6_left 0 0 1 2 (78994580998040) true).map Grid.toRows)
private def box23817_2_gram7_right : Option (Grid 12) := box23817_2_gram7_rightRows.map Grid.ofRows
private theorem box23817_2_gram7_right_eq : splitChild? row23817Orientation.signs box23817_2_gram6_left 0 0 1 2 (78994580998040) true = box23817_2_gram7_right := by decide +kernel

private theorem box23817_2_gram8_run : box23817_2_gram7_left.bind (run row23817Orientation.signs 0 0x0) = box23817_2_gram7_left :=
  run_from_zero row23817Orientation.signs 0 box23817_2_gram7_left

private def box23817_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram7_left 0 0 0 7 (148186469053237) false).map Grid.toRows)
private def box23817_2_gram8_left : Option (Grid 12) := box23817_2_gram8_leftRows.map Grid.ofRows
private theorem box23817_2_gram8_left_eq : splitChild? row23817Orientation.signs box23817_2_gram7_left 0 0 0 7 (148186469053237) false = box23817_2_gram8_left := by decide +kernel

private def box23817_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram7_left 0 0 0 7 (148186469053237) true).map Grid.toRows)
private def box23817_2_gram8_right : Option (Grid 12) := box23817_2_gram8_rightRows.map Grid.ofRows
private theorem box23817_2_gram8_right_eq : splitChild? row23817Orientation.signs box23817_2_gram7_left 0 0 0 7 (148186469053237) true = box23817_2_gram8_right := by decide +kernel

private theorem box23817_2_gram9_run : box23817_2_gram8_left.bind (run row23817Orientation.signs 0 0x0) = box23817_2_gram8_left :=
  run_from_zero row23817Orientation.signs 0 box23817_2_gram8_left

private def box23817_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram8_left 0 0 1 2 (65041210940438) false).map Grid.toRows)
private def box23817_2_gram9_left : Option (Grid 12) := box23817_2_gram9_leftRows.map Grid.ofRows
private theorem box23817_2_gram9_left_eq : splitChild? row23817Orientation.signs box23817_2_gram8_left 0 0 1 2 (65041210940438) false = box23817_2_gram9_left := by decide +kernel

private def box23817_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram8_left 0 0 1 2 (65041210940438) true).map Grid.toRows)
private def box23817_2_gram9_right : Option (Grid 12) := box23817_2_gram9_rightRows.map Grid.ofRows
private theorem box23817_2_gram9_right_eq : splitChild? row23817Orientation.signs box23817_2_gram8_left 0 0 1 2 (65041210940438) true = box23817_2_gram9_right := by decide +kernel

private def box23817_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram9_left.bind (run row23817Orientation.signs 10 0x76a9a67176219760716076206052502121606120))).map Grid.toRows)
private def box23817_2_gram10_run0 : Option (Grid 12) := box23817_2_gram10_run0Rows.map Grid.ofRows
private theorem box23817_2_gram10_run0_eq : (box23817_2_gram9_left.bind (run row23817Orientation.signs 10 0x76a9a67176219760716076206052502121606120)) = box23817_2_gram10_run0 := by decide +kernel

private theorem box23817_2_gram10_run : box23817_2_gram9_left.bind (run row23817Orientation.signs 10 0x76a9a67176219760716076206052502121606120) = box23817_2_gram10_run0 :=
  box23817_2_gram10_run0_eq

def box23817_2_gram10 : Tree 12 := .close 10 0x76a9a67176219760716076206052502121606120
private theorem box23817_2_gram10_checked : box23817_2_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box23817_2_gram10_run (by decide +kernel)

private def box23817_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram9_right.bind (run row23817Orientation.signs 6 0x916063526152713253213210))).map Grid.toRows)
private def box23817_2_gram11_run0 : Option (Grid 12) := box23817_2_gram11_run0Rows.map Grid.ofRows
private theorem box23817_2_gram11_run0_eq : (box23817_2_gram9_right.bind (run row23817Orientation.signs 6 0x916063526152713253213210)) = box23817_2_gram11_run0 := by decide +kernel

private theorem box23817_2_gram11_run : box23817_2_gram9_right.bind (run row23817Orientation.signs 6 0x916063526152713253213210) = box23817_2_gram11_run0 :=
  box23817_2_gram11_run0_eq

private def box23817_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram11_run0 0 0 0 7 (138734848752224) false).map Grid.toRows)
private def box23817_2_gram11_left : Option (Grid 12) := box23817_2_gram11_leftRows.map Grid.ofRows
private theorem box23817_2_gram11_left_eq : splitChild? row23817Orientation.signs box23817_2_gram11_run0 0 0 0 7 (138734848752224) false = box23817_2_gram11_left := by decide +kernel

private def box23817_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram11_run0 0 0 0 7 (138734848752224) true).map Grid.toRows)
private def box23817_2_gram11_right : Option (Grid 12) := box23817_2_gram11_rightRows.map Grid.ofRows
private theorem box23817_2_gram11_right_eq : splitChild? row23817Orientation.signs box23817_2_gram11_run0 0 0 0 7 (138734848752224) true = box23817_2_gram11_right := by decide +kernel

private def box23817_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram11_left.bind (run row23817Orientation.signs 7 0x76a997537532a671762173217120))).map Grid.toRows)
private def box23817_2_gram12_run0 : Option (Grid 12) := box23817_2_gram12_run0Rows.map Grid.ofRows
private theorem box23817_2_gram12_run0_eq : (box23817_2_gram11_left.bind (run row23817Orientation.signs 7 0x76a997537532a671762173217120)) = box23817_2_gram12_run0 := by decide +kernel

private theorem box23817_2_gram12_run : box23817_2_gram11_left.bind (run row23817Orientation.signs 7 0x76a997537532a671762173217120) = box23817_2_gram12_run0 :=
  box23817_2_gram12_run0_eq

def box23817_2_gram12 : Tree 12 := .close 7 0x76a997537532a671762173217120
private theorem box23817_2_gram12_checked : box23817_2_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box23817_2_gram12_run (by decide +kernel)

private def box23817_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram11_right.bind (run row23817Orientation.signs 14 0xa096a076a693a372a67176a9a396a2969753a6719231762173217120))).map Grid.toRows)
private def box23817_2_gram13_run0 : Option (Grid 12) := box23817_2_gram13_run0Rows.map Grid.ofRows
private theorem box23817_2_gram13_run0_eq : (box23817_2_gram11_right.bind (run row23817Orientation.signs 14 0xa096a076a693a372a67176a9a396a2969753a6719231762173217120)) = box23817_2_gram13_run0 := by decide +kernel

private theorem box23817_2_gram13_run : box23817_2_gram11_right.bind (run row23817Orientation.signs 14 0xa096a076a693a372a67176a9a396a2969753a6719231762173217120) = box23817_2_gram13_run0 :=
  box23817_2_gram13_run0_eq

def box23817_2_gram13 : Tree 12 := .close 14 0xa096a076a693a372a67176a9a396a2969753a6719231762173217120
private theorem box23817_2_gram13_checked : box23817_2_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box23817_2_gram13_run (by decide +kernel)

def box23817_2_gram11 : Tree 12 := .split 6 0x916063526152713253213210 0 7 (138734848752224) box23817_2_gram12 box23817_2_gram13
private theorem box23817_2_gram11_checked : box23817_2_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box23817_2_gram11_run box23817_2_gram11_left_eq box23817_2_gram11_right_eq box23817_2_gram12_checked box23817_2_gram13_checked

def box23817_2_gram9 : Tree 12 := .split 0 0x0 1 2 (65041210940438) box23817_2_gram10 box23817_2_gram11
private theorem box23817_2_gram9_checked : box23817_2_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box23817_2_gram9_run box23817_2_gram9_left_eq box23817_2_gram9_right_eq box23817_2_gram10_checked box23817_2_gram11_checked

private theorem box23817_2_gram14_run : box23817_2_gram8_right.bind (run row23817Orientation.signs 0 0x0) = box23817_2_gram8_right :=
  run_from_zero row23817Orientation.signs 0 box23817_2_gram8_right

private def box23817_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram8_right 0 0 1 2 (65041210940438) false).map Grid.toRows)
private def box23817_2_gram14_left : Option (Grid 12) := box23817_2_gram14_leftRows.map Grid.ofRows
private theorem box23817_2_gram14_left_eq : splitChild? row23817Orientation.signs box23817_2_gram8_right 0 0 1 2 (65041210940438) false = box23817_2_gram14_left := by decide +kernel

private def box23817_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram8_right 0 0 1 2 (65041210940438) true).map Grid.toRows)
private def box23817_2_gram14_right : Option (Grid 12) := box23817_2_gram14_rightRows.map Grid.ofRows
private theorem box23817_2_gram14_right_eq : splitChild? row23817Orientation.signs box23817_2_gram8_right 0 0 1 2 (65041210940438) true = box23817_2_gram14_right := by decide +kernel

private def box23817_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram14_left.bind (run row23817Orientation.signs 28 0x74a994a797a47461762194b064b094a7b963b063b382b362605282715021976074607160216076206410631060523251b321502121606120))).map Grid.toRows)
private def box23817_2_gram15_run0 : Option (Grid 12) := box23817_2_gram15_run0Rows.map Grid.ofRows
private theorem box23817_2_gram15_run0_eq : (box23817_2_gram14_left.bind (run row23817Orientation.signs 28 0x74a994a797a47461762194b064b094a7b963b063b382b362605282715021976074607160216076206410631060523251b321502121606120)) = box23817_2_gram15_run0 := by decide +kernel

private theorem box23817_2_gram15_run : box23817_2_gram14_left.bind (run row23817Orientation.signs 28 0x74a994a797a47461762194b064b094a7b963b063b382b362605282715021976074607160216076206410631060523251b321502121606120) = box23817_2_gram15_run0 :=
  box23817_2_gram15_run0_eq

def box23817_2_gram15 : Tree 12 := .close 28 0x74a994a797a47461762194b064b094a7b963b063b382b362605282715021976074607160216076206410631060523251b321502121606120
private theorem box23817_2_gram15_checked : box23817_2_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box23817_2_gram15_run (by decide +kernel)

private def box23817_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram14_right.bind (run row23817Orientation.signs 11 0x91609153b1626352615260524251b321532150213210))).map Grid.toRows)
private def box23817_2_gram16_run0 : Option (Grid 12) := box23817_2_gram16_run0Rows.map Grid.ofRows
private theorem box23817_2_gram16_run0_eq : (box23817_2_gram14_right.bind (run row23817Orientation.signs 11 0x91609153b1626352615260524251b321532150213210)) = box23817_2_gram16_run0 := by decide +kernel

private theorem box23817_2_gram16_run : box23817_2_gram14_right.bind (run row23817Orientation.signs 11 0x91609153b1626352615260524251b321532150213210) = box23817_2_gram16_run0 :=
  box23817_2_gram16_run0_eq

private def box23817_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram16_run0 0 0 0 7 (157638089354249) false).map Grid.toRows)
private def box23817_2_gram16_left : Option (Grid 12) := box23817_2_gram16_leftRows.map Grid.ofRows
private theorem box23817_2_gram16_left_eq : splitChild? row23817Orientation.signs box23817_2_gram16_run0 0 0 0 7 (157638089354249) false = box23817_2_gram16_left := by decide +kernel

private def box23817_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram16_run0 0 0 0 7 (157638089354249) true).map Grid.toRows)
private def box23817_2_gram16_right : Option (Grid 12) := box23817_2_gram16_rightRows.map Grid.ofRows
private theorem box23817_2_gram16_right_eq : splitChild? row23817Orientation.signs box23817_2_gram16_run0 0 0 0 7 (157638089354249) true = box23817_2_gram16_right := by decide +kernel

private def box23817_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram16_left.bind (run row23817Orientation.signs 32 0x907697a59043607276a1a54194a043a0a690a340a396a096a176a0764321a690a07254614261a641a172a160a296a0729231a29691627532a6719231762173217120))).map Grid.toRows)
private def box23817_2_gram17_run0 : Option (Grid 12) := box23817_2_gram17_run0Rows.map Grid.ofRows
private theorem box23817_2_gram17_run0_eq : (box23817_2_gram16_left.bind (run row23817Orientation.signs 32 0x907697a59043607276a1a54194a043a0a690a340a396a096a176a0764321a690a07254614261a641a172a160a296a0729231a29691627532a6719231762173217120)) = box23817_2_gram17_run0 := by decide +kernel

private def box23817_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram17_run0.bind (run row23817Orientation.signs 1 0x9076))).map Grid.toRows)
private def box23817_2_gram17_run32 : Option (Grid 12) := box23817_2_gram17_run32Rows.map Grid.ofRows
private theorem box23817_2_gram17_run32_eq : (box23817_2_gram17_run0.bind (run row23817Orientation.signs 1 0x9076)) = box23817_2_gram17_run32 := by decide +kernel

private theorem box23817_2_gram17_run : box23817_2_gram16_left.bind (run row23817Orientation.signs 33 0x907697a59043607276a1a54194a043a0a690a340a396a096a176a0764321a690a07254614261a641a172a160a296a0729231a29691627532a6719231762173217120) = box23817_2_gram17_run32 :=
  run_from_eq row23817Orientation.signs 32 1 0x907697a59043607276a1a54194a043a0a690a340a396a096a176a0764321a690a07254614261a641a172a160a296a0729231a29691627532a6719231762173217120 box23817_2_gram17_run0_eq (box23817_2_gram17_run32_eq)

def box23817_2_gram17 : Tree 12 := .close 33 0x907697a59043607276a1a54194a043a0a690a340a396a096a176a0764321a690a07254614261a641a172a160a296a0729231a29691627532a6719231762173217120
private theorem box23817_2_gram17_checked : box23817_2_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box23817_2_gram17_run (by decide +kernel)

private def box23817_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram16_right.bind (run row23817Orientation.signs 32 0x21b8b14242714261649074a994a797a4946074a994a797a4746164b0649097609460716094a797a47461406164b0946094a797a47461b0614061762164b097609460716094a7b1327461b261b061762164b09760b382b1328271b261b0617160b382b1328132827176217160b382827176217120))).map Grid.toRows)
private def box23817_2_gram18_run0 : Option (Grid 12) := box23817_2_gram18_run0Rows.map Grid.ofRows
private theorem box23817_2_gram18_run0_eq : (box23817_2_gram16_right.bind (run row23817Orientation.signs 32 0x21b8b14242714261649074a994a797a4946074a994a797a4746164b0649097609460716094a797a47461406164b0946094a797a47461b0614061762164b097609460716094a7b1327461b261b061762164b09760b382b1328271b261b0617160b382b1328132827176217160b382827176217120)) = box23817_2_gram18_run0 := by decide +kernel

private def box23817_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram18_run0.bind (run row23817Orientation.signs 26 0x21b8b14242714261649074a994a797a4946074a994a797a4746164b0649097609460716094a797a47461406164b0946094a797a4))).map Grid.toRows)
private def box23817_2_gram18_run32 : Option (Grid 12) := box23817_2_gram18_run32Rows.map Grid.ofRows
private theorem box23817_2_gram18_run32_eq : (box23817_2_gram18_run0.bind (run row23817Orientation.signs 26 0x21b8b14242714261649074a994a797a4946074a994a797a4746164b0649097609460716094a797a47461406164b0946094a797a4)) = box23817_2_gram18_run32 := by decide +kernel

private theorem box23817_2_gram18_run : box23817_2_gram16_right.bind (run row23817Orientation.signs 58 0x21b8b14242714261649074a994a797a4946074a994a797a4746164b0649097609460716094a797a47461406164b0946094a797a47461b0614061762164b097609460716094a7b1327461b261b061762164b09760b382b1328271b261b0617160b382b1328132827176217160b382827176217120) = box23817_2_gram18_run32 :=
  run_from_eq row23817Orientation.signs 32 26 0x21b8b14242714261649074a994a797a4946074a994a797a4746164b0649097609460716094a797a47461406164b0946094a797a47461b0614061762164b097609460716094a7b1327461b261b061762164b09760b382b1328271b261b0617160b382b1328132827176217160b382827176217120 box23817_2_gram18_run0_eq (box23817_2_gram18_run32_eq)

def box23817_2_gram18 : Tree 12 := .close 58 0x21b8b14242714261649074a994a797a4946074a994a797a4746164b0649097609460716094a797a47461406164b0946094a797a47461b0614061762164b097609460716094a7b1327461b261b061762164b09760b382b1328271b261b0617160b382b1328132827176217160b382827176217120
private theorem box23817_2_gram18_checked : box23817_2_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box23817_2_gram18_run (by decide +kernel)

def box23817_2_gram16 : Tree 12 := .split 11 0x91609153b1626352615260524251b321532150213210 0 7 (157638089354249) box23817_2_gram17 box23817_2_gram18
private theorem box23817_2_gram16_checked : box23817_2_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box23817_2_gram16_run box23817_2_gram16_left_eq box23817_2_gram16_right_eq box23817_2_gram17_checked box23817_2_gram18_checked

def box23817_2_gram14 : Tree 12 := .split 0 0x0 1 2 (65041210940438) box23817_2_gram15 box23817_2_gram16
private theorem box23817_2_gram14_checked : box23817_2_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box23817_2_gram14_run box23817_2_gram14_left_eq box23817_2_gram14_right_eq box23817_2_gram15_checked box23817_2_gram16_checked

def box23817_2_gram8 : Tree 12 := .split 0 0x0 0 7 (148186469053237) box23817_2_gram9 box23817_2_gram14
private theorem box23817_2_gram8_checked : box23817_2_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box23817_2_gram8_run box23817_2_gram8_left_eq box23817_2_gram8_right_eq box23817_2_gram9_checked box23817_2_gram14_checked

private def box23817_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram7_right.bind (run row23817Orientation.signs 32 0xb061b1828132827142613210b162b06261526052813271328271405182315021213071203210213032108132827182312130712032102130321081328271213071203210543281328271426182314321213071203210615242614360213063104210321061526052502121303210))).map Grid.toRows)
private def box23817_2_gram19_run0 : Option (Grid 12) := box23817_2_gram19_run0Rows.map Grid.ofRows
private theorem box23817_2_gram19_run0_eq : (box23817_2_gram7_right.bind (run row23817Orientation.signs 32 0xb061b1828132827142613210b162b06261526052813271328271405182315021213071203210213032108132827182312130712032102130321081328271213071203210543281328271426182314321213071203210615242614360213063104210321061526052502121303210)) = box23817_2_gram19_run0 := by decide +kernel

private def box23817_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram19_run0.bind (run row23817Orientation.signs 23 0xb061b1828132827142613210b162b062615260528132713282714051823150212130712032102130321081328271))).map Grid.toRows)
private def box23817_2_gram19_run32 : Option (Grid 12) := box23817_2_gram19_run32Rows.map Grid.ofRows
private theorem box23817_2_gram19_run32_eq : (box23817_2_gram19_run0.bind (run row23817Orientation.signs 23 0xb061b1828132827142613210b162b062615260528132713282714051823150212130712032102130321081328271)) = box23817_2_gram19_run32 := by decide +kernel

private theorem box23817_2_gram19_run : box23817_2_gram7_right.bind (run row23817Orientation.signs 55 0xb061b1828132827142613210b162b06261526052813271328271405182315021213071203210213032108132827182312130712032102130321081328271213071203210543281328271426182314321213071203210615242614360213063104210321061526052502121303210) = box23817_2_gram19_run32 :=
  run_from_eq row23817Orientation.signs 32 23 0xb061b1828132827142613210b162b06261526052813271328271405182315021213071203210213032108132827182312130712032102130321081328271213071203210543281328271426182314321213071203210615242614360213063104210321061526052502121303210 box23817_2_gram19_run0_eq (box23817_2_gram19_run32_eq)

private def box23817_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram19_run32 0 0 0 7 (148186469053237) false).map Grid.toRows)
private def box23817_2_gram19_left : Option (Grid 12) := box23817_2_gram19_leftRows.map Grid.ofRows
private theorem box23817_2_gram19_left_eq : splitChild? row23817Orientation.signs box23817_2_gram19_run32 0 0 0 7 (148186469053237) false = box23817_2_gram19_left := by decide +kernel

private def box23817_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram19_run32 0 0 0 7 (148186469053237) true).map Grid.toRows)
private def box23817_2_gram19_right : Option (Grid 12) := box23817_2_gram19_rightRows.map Grid.ofRows
private theorem box23817_2_gram19_right_eq : splitChild? row23817Orientation.signs box23817_2_gram19_run32 0 0 0 7 (148186469053237) true = box23817_2_gram19_right := by decide +kernel

private def box23817_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram19_left.bind (run row23817Orientation.signs 32 0x1032325153415431437074a994a797a4946074a994a797a464b064909460b09894a797a498638671806164b06490b9609460b0989863813286718271806164b06490b960b098986381328671827180618621b960b09894a79863813286718271806174518621b960b098986397536352753281328032867153718271862176217321b9607120))).map Grid.toRows)
private def box23817_2_gram20_run0 : Option (Grid 12) := box23817_2_gram20_run0Rows.map Grid.ofRows
private theorem box23817_2_gram20_run0_eq : (box23817_2_gram19_left.bind (run row23817Orientation.signs 32 0x1032325153415431437074a994a797a4946074a994a797a464b064909460b09894a797a498638671806164b06490b9609460b0989863813286718271806164b06490b960b098986381328671827180618621b960b09894a79863813286718271806174518621b960b098986397536352753281328032867153718271862176217321b9607120)) = box23817_2_gram20_run0 := by decide +kernel

private def box23817_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram20_run0.bind (run row23817Orientation.signs 32 0x1032325153415431437074a994a797a4946074a994a797a464b064909460b09894a797a498638671806164b06490b9609460b0989863813286718271806164b06490b960b098))).map Grid.toRows)
private def box23817_2_gram20_run32 : Option (Grid 12) := box23817_2_gram20_run32Rows.map Grid.ofRows
private theorem box23817_2_gram20_run32_eq : (box23817_2_gram20_run0.bind (run row23817Orientation.signs 32 0x1032325153415431437074a994a797a4946074a994a797a464b064909460b09894a797a498638671806164b06490b9609460b0989863813286718271806164b06490b960b098)) = box23817_2_gram20_run32 := by decide +kernel

private def box23817_2_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram20_run32.bind (run row23817Orientation.signs 3 0x103232515341))).map Grid.toRows)
private def box23817_2_gram20_run64 : Option (Grid 12) := box23817_2_gram20_run64Rows.map Grid.ofRows
private theorem box23817_2_gram20_run64_eq : (box23817_2_gram20_run32.bind (run row23817Orientation.signs 3 0x103232515341)) = box23817_2_gram20_run64 := by decide +kernel

private theorem box23817_2_gram20_run : box23817_2_gram19_left.bind (run row23817Orientation.signs 67 0x1032325153415431437074a994a797a4946074a994a797a464b064909460b09894a797a498638671806164b06490b9609460b0989863813286718271806164b06490b960b098986381328671827180618621b960b09894a79863813286718271806174518621b960b098986397536352753281328032867153718271862176217321b9607120) = box23817_2_gram20_run64 :=
  run_from_eq row23817Orientation.signs 32 35 0x1032325153415431437074a994a797a4946074a994a797a464b064909460b09894a797a498638671806164b06490b9609460b0989863813286718271806164b06490b960b098986381328671827180618621b960b09894a79863813286718271806174518621b960b098986397536352753281328032867153718271862176217321b9607120 box23817_2_gram20_run0_eq (run_from_eq row23817Orientation.signs 32 3 0x1032325153415431437074a994a797a4946074a994a797a464b064909460b09894a797a498638671806164b06490b9609460b0989863813286718271806164b06490b960b098 box23817_2_gram20_run32_eq (box23817_2_gram20_run64_eq))

def box23817_2_gram20 : Tree 12 := .close 67 0x1032325153415431437074a994a797a4946074a994a797a464b064909460b09894a797a498638671806164b06490b9609460b0989863813286718271806164b06490b960b098986381328671827180618621b960b09894a79863813286718271806174518621b960b098986397536352753281328032867153718271862176217321b9607120
private theorem box23817_2_gram20_checked : box23817_2_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box23817_2_gram20_run (by decide +kernel)

private def box23817_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram19_right.bind (run row23817Orientation.signs 2 0x75327321))).map Grid.toRows)
private def box23817_2_gram21_run0 : Option (Grid 12) := box23817_2_gram21_run0Rows.map Grid.ofRows
private theorem box23817_2_gram21_run0_eq : (box23817_2_gram19_right.bind (run row23817Orientation.signs 2 0x75327321)) = box23817_2_gram21_run0 := by decide +kernel

private theorem box23817_2_gram21_run : box23817_2_gram19_right.bind (run row23817Orientation.signs 2 0x75327321) = box23817_2_gram21_run0 :=
  box23817_2_gram21_run0_eq

private def box23817_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram21_run0 0 0 1 2 (88759690163545) false).map Grid.toRows)
private def box23817_2_gram21_left : Option (Grid 12) := box23817_2_gram21_leftRows.map Grid.ofRows
private theorem box23817_2_gram21_left_eq : splitChild? row23817Orientation.signs box23817_2_gram21_run0 0 0 1 2 (88759690163545) false = box23817_2_gram21_left := by decide +kernel

private def box23817_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram21_run0 0 0 1 2 (88759690163545) true).map Grid.toRows)
private def box23817_2_gram21_right : Option (Grid 12) := box23817_2_gram21_rightRows.map Grid.ofRows
private theorem box23817_2_gram21_right_eq : splitChild? row23817Orientation.signs box23817_2_gram21_run0 0 0 1 2 (88759690163545) true = box23817_2_gram21_right := by decide +kernel

private def box23817_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram21_left.bind (run row23817Orientation.signs 28 0x74a994a797a47461762194b064b0b96094a7b0839753b382b362b06263526152605275328032745140518231b32173215321502171203210))).map Grid.toRows)
private def box23817_2_gram22_run0 : Option (Grid 12) := box23817_2_gram22_run0Rows.map Grid.ofRows
private theorem box23817_2_gram22_run0_eq : (box23817_2_gram21_left.bind (run row23817Orientation.signs 28 0x74a994a797a47461762194b064b0b96094a7b0839753b382b362b06263526152605275328032745140518231b32173215321502171203210)) = box23817_2_gram22_run0 := by decide +kernel

private theorem box23817_2_gram22_run : box23817_2_gram21_left.bind (run row23817Orientation.signs 28 0x74a994a797a47461762194b064b0b96094a7b0839753b382b362b06263526152605275328032745140518231b32173215321502171203210) = box23817_2_gram22_run0 :=
  box23817_2_gram22_run0_eq

def box23817_2_gram22 : Tree 12 := .close 28 0x74a994a797a47461762194b064b0b96094a7b0839753b382b362b06263526152605275328032745140518231b32173215321502171203210
private theorem box23817_2_gram22_checked : box23817_2_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box23817_2_gram22_run (by decide +kernel)

private def box23817_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram21_right.bind (run row23817Orientation.signs 30 0x7641762164b0712074a994a7b08380739753945343b2b382b36263526152605275325432827142617451405182317321532143215021213071203210))).map Grid.toRows)
private def box23817_2_gram23_run0 : Option (Grid 12) := box23817_2_gram23_run0Rows.map Grid.ofRows
private theorem box23817_2_gram23_run0_eq : (box23817_2_gram21_right.bind (run row23817Orientation.signs 30 0x7641762164b0712074a994a7b08380739753945343b2b382b36263526152605275325432827142617451405182317321532143215021213071203210)) = box23817_2_gram23_run0 := by decide +kernel

private theorem box23817_2_gram23_run : box23817_2_gram21_right.bind (run row23817Orientation.signs 30 0x7641762164b0712074a994a7b08380739753945343b2b382b36263526152605275325432827142617451405182317321532143215021213071203210) = box23817_2_gram23_run0 :=
  box23817_2_gram23_run0_eq

def box23817_2_gram23 : Tree 12 := .close 30 0x7641762164b0712074a994a7b08380739753945343b2b382b36263526152605275325432827142617451405182317321532143215021213071203210
private theorem box23817_2_gram23_checked : box23817_2_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box23817_2_gram23_run (by decide +kernel)

def box23817_2_gram21 : Tree 12 := .split 2 0x75327321 1 2 (88759690163545) box23817_2_gram22 box23817_2_gram23
private theorem box23817_2_gram21_checked : box23817_2_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box23817_2_gram21_run box23817_2_gram21_left_eq box23817_2_gram21_right_eq box23817_2_gram22_checked box23817_2_gram23_checked

def box23817_2_gram19 : Tree 12 := .split 55 0xb061b1828132827142613210b162b06261526052813271328271405182315021213071203210213032108132827182312130712032102130321081328271213071203210543281328271426182314321213071203210615242614360213063104210321061526052502121303210 0 7 (148186469053237) box23817_2_gram20 box23817_2_gram21
private theorem box23817_2_gram19_checked : box23817_2_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box23817_2_gram19_run box23817_2_gram19_left_eq box23817_2_gram19_right_eq box23817_2_gram20_checked box23817_2_gram21_checked

def box23817_2_gram7 : Tree 12 := .split 0 0x0 1 2 (78994580998040) box23817_2_gram8 box23817_2_gram19
private theorem box23817_2_gram7_checked : box23817_2_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box23817_2_gram7_run box23817_2_gram7_left_eq box23817_2_gram7_right_eq box23817_2_gram8_checked box23817_2_gram19_checked

private theorem box23817_2_gram24_run : box23817_2_gram6_right.bind (run row23817Orientation.signs 0 0x0) = box23817_2_gram6_right :=
  run_from_zero row23817Orientation.signs 0 box23817_2_gram6_right

private def box23817_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram6_right 0 0 1 2 (78994580998040) false).map Grid.toRows)
private def box23817_2_gram24_left : Option (Grid 12) := box23817_2_gram24_leftRows.map Grid.ofRows
private theorem box23817_2_gram24_left_eq : splitChild? row23817Orientation.signs box23817_2_gram6_right 0 0 1 2 (78994580998040) false = box23817_2_gram24_left := by decide +kernel

private def box23817_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram6_right 0 0 1 2 (78994580998040) true).map Grid.toRows)
private def box23817_2_gram24_right : Option (Grid 12) := box23817_2_gram24_rightRows.map Grid.ofRows
private theorem box23817_2_gram24_right_eq : splitChild? row23817Orientation.signs box23817_2_gram6_right 0 0 1 2 (78994580998040) true = box23817_2_gram24_right := by decide +kernel

private def box23817_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram24_left.bind (run row23817Orientation.signs 32 0x406164b0b960b061406164b0b132b061406164b0b160b382b532b13282714061762164b07160b3828271b0617621b1607160b3626352b132b06176213210b3826152827171602160631032106052762153215021716021606152605276215021716021606052762150212160712021536021612042103210))).map Grid.toRows)
private def box23817_2_gram25_run0 : Option (Grid 12) := box23817_2_gram25_run0Rows.map Grid.ofRows
private theorem box23817_2_gram25_run0_eq : (box23817_2_gram24_left.bind (run row23817Orientation.signs 32 0x406164b0b960b061406164b0b132b061406164b0b160b382b532b13282714061762164b07160b3828271b0617621b1607160b3626352b132b06176213210b3826152827171602160631032106052762153215021716021606152605276215021716021606052762150212160712021536021612042103210)) = box23817_2_gram25_run0 := by decide +kernel

private def box23817_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram25_run0.bind (run row23817Orientation.signs 28 0x406164b0b960b061406164b0b132b061406164b0b160b382b532b13282714061762164b07160b3828271b0617621b1607160b3626352b132))).map Grid.toRows)
private def box23817_2_gram25_run32 : Option (Grid 12) := box23817_2_gram25_run32Rows.map Grid.ofRows
private theorem box23817_2_gram25_run32_eq : (box23817_2_gram25_run0.bind (run row23817Orientation.signs 28 0x406164b0b960b061406164b0b132b061406164b0b160b382b532b13282714061762164b07160b3828271b0617621b1607160b3626352b132)) = box23817_2_gram25_run32 := by decide +kernel

private theorem box23817_2_gram25_run : box23817_2_gram24_left.bind (run row23817Orientation.signs 60 0x406164b0b960b061406164b0b132b061406164b0b160b382b532b13282714061762164b07160b3828271b0617621b1607160b3626352b132b06176213210b3826152827171602160631032106052762153215021716021606152605276215021716021606052762150212160712021536021612042103210) = box23817_2_gram25_run32 :=
  run_from_eq row23817Orientation.signs 32 28 0x406164b0b960b061406164b0b132b061406164b0b160b382b532b13282714061762164b07160b3828271b0617621b1607160b3626352b132b06176213210b3826152827171602160631032106052762153215021716021606152605276215021716021606052762150212160712021536021612042103210 box23817_2_gram25_run0_eq (box23817_2_gram25_run32_eq)

private def box23817_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram25_run32 0 0 0 7 (185992950257287) false).map Grid.toRows)
private def box23817_2_gram25_left : Option (Grid 12) := box23817_2_gram25_leftRows.map Grid.ofRows
private theorem box23817_2_gram25_left_eq : splitChild? row23817Orientation.signs box23817_2_gram25_run32 0 0 0 7 (185992950257287) false = box23817_2_gram25_left := by decide +kernel

private def box23817_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram25_run32 0 0 0 7 (185992950257287) true).map Grid.toRows)
private def box23817_2_gram25_right : Option (Grid 12) := box23817_2_gram25_rightRows.map Grid.ofRows
private theorem box23817_2_gram25_right_eq : splitChild? row23817Orientation.signs box23817_2_gram25_run32 0 0 0 7 (185992950257287) true = box23817_2_gram25_right := by decide +kernel

private def box23817_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram25_left.bind (run row23817Orientation.signs 11 0x406164b0b0614061b132b38282717160762164b07160))).map Grid.toRows)
private def box23817_2_gram26_run0 : Option (Grid 12) := box23817_2_gram26_run0Rows.map Grid.ofRows
private theorem box23817_2_gram26_run0_eq : (box23817_2_gram25_left.bind (run row23817Orientation.signs 11 0x406164b0b0614061b132b38282717160762164b07160)) = box23817_2_gram26_run0 := by decide +kernel

private theorem box23817_2_gram26_run : box23817_2_gram25_left.bind (run row23817Orientation.signs 11 0x406164b0b0614061b132b38282717160762164b07160) = box23817_2_gram26_run0 :=
  box23817_2_gram26_run0_eq

private def box23817_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram26_run0 0 0 1 2 (65041210940438) false).map Grid.toRows)
private def box23817_2_gram26_left : Option (Grid 12) := box23817_2_gram26_leftRows.map Grid.ofRows
private theorem box23817_2_gram26_left_eq : splitChild? row23817Orientation.signs box23817_2_gram26_run0 0 0 1 2 (65041210940438) false = box23817_2_gram26_left := by decide +kernel

private def box23817_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram26_run0 0 0 1 2 (65041210940438) true).map Grid.toRows)
private def box23817_2_gram26_right : Option (Grid 12) := box23817_2_gram26_rightRows.map Grid.ofRows
private theorem box23817_2_gram26_right_eq : splitChild? row23817Orientation.signs box23817_2_gram26_run0 0 0 1 2 (65041210940438) true = box23817_2_gram26_right := by decide +kernel

private def box23817_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram26_left.bind (run row23817Orientation.signs 32 0xb253b24343b2b3828271b32153214321b1607160216042a7a284a87482b342b3b26384b2b382b362635260528432b132813242b182717461b26142613251762153214321502164b04260b1607160216071206120))).map Grid.toRows)
private def box23817_2_gram27_run0 : Option (Grid 12) := box23817_2_gram27_run0Rows.map Grid.ofRows
private theorem box23817_2_gram27_run0_eq : (box23817_2_gram26_left.bind (run row23817Orientation.signs 32 0xb253b24343b2b3828271b32153214321b1607160216042a7a284a87482b342b3b26384b2b382b362635260528432b132813242b182717461b26142613251762153214321502164b04260b1607160216071206120)) = box23817_2_gram27_run0 := by decide +kernel

private def box23817_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram27_run0.bind (run row23817Orientation.signs 10 0xb253b24343b2b3828271b32153214321b1607160))).map Grid.toRows)
private def box23817_2_gram27_run32 : Option (Grid 12) := box23817_2_gram27_run32Rows.map Grid.ofRows
private theorem box23817_2_gram27_run32_eq : (box23817_2_gram27_run0.bind (run row23817Orientation.signs 10 0xb253b24343b2b3828271b32153214321b1607160)) = box23817_2_gram27_run32 := by decide +kernel

private theorem box23817_2_gram27_run : box23817_2_gram26_left.bind (run row23817Orientation.signs 42 0xb253b24343b2b3828271b32153214321b1607160216042a7a284a87482b342b3b26384b2b382b362635260528432b132813242b182717461b26142613251762153214321502164b04260b1607160216071206120) = box23817_2_gram27_run32 :=
  run_from_eq row23817Orientation.signs 32 10 0xb253b24343b2b3828271b32153214321b1607160216042a7a284a87482b342b3b26384b2b382b362635260528432b132813242b182717461b26142613251762153214321502164b04260b1607160216071206120 box23817_2_gram27_run0_eq (box23817_2_gram27_run32_eq)

def box23817_2_gram27 : Tree 12 := .close 42 0xb253b24343b2b3828271b32153214321b1607160216042a7a284a87482b342b3b26384b2b382b362635260528432b132813242b182717461b26142613251762153214321502164b04260b1607160216071206120
private theorem box23817_2_gram27_checked : box23817_2_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box23817_2_gram27_run (by decide +kernel)

private def box23817_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram26_right.bind (run row23817Orientation.signs 32 0x74a994a797a497537532746194b064b073b894a7b732b7617461b261b06140617621732164b09760716073b8b083b963b362b162635261526052b732b13253218021502173203210))).map Grid.toRows)
private def box23817_2_gram28_run0 : Option (Grid 12) := box23817_2_gram28_run0Rows.map Grid.ofRows
private theorem box23817_2_gram28_run0_eq : (box23817_2_gram26_right.bind (run row23817Orientation.signs 32 0x74a994a797a497537532746194b064b073b894a7b732b7617461b261b06140617621732164b09760716073b8b083b963b362b162635261526052b732b13253218021502173203210)) = box23817_2_gram28_run0 := by decide +kernel

private def box23817_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram28_run0.bind (run row23817Orientation.signs 4 0x74a994a797a49753))).map Grid.toRows)
private def box23817_2_gram28_run32 : Option (Grid 12) := box23817_2_gram28_run32Rows.map Grid.ofRows
private theorem box23817_2_gram28_run32_eq : (box23817_2_gram28_run0.bind (run row23817Orientation.signs 4 0x74a994a797a49753)) = box23817_2_gram28_run32 := by decide +kernel

private theorem box23817_2_gram28_run : box23817_2_gram26_right.bind (run row23817Orientation.signs 36 0x74a994a797a497537532746194b064b073b894a7b732b7617461b261b06140617621732164b09760716073b8b083b963b362b162635261526052b732b13253218021502173203210) = box23817_2_gram28_run32 :=
  run_from_eq row23817Orientation.signs 32 4 0x74a994a797a497537532746194b064b073b894a7b732b7617461b261b06140617621732164b09760716073b8b083b963b362b162635261526052b732b13253218021502173203210 box23817_2_gram28_run0_eq (box23817_2_gram28_run32_eq)

def box23817_2_gram28 : Tree 12 := .close 36 0x74a994a797a497537532746194b064b073b894a7b732b7617461b261b06140617621732164b09760716073b8b083b963b362b162635261526052b732b13253218021502173203210
private theorem box23817_2_gram28_checked : box23817_2_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box23817_2_gram28_run (by decide +kernel)

def box23817_2_gram26 : Tree 12 := .split 11 0x406164b0b0614061b132b38282717160762164b07160 1 2 (65041210940438) box23817_2_gram27 box23817_2_gram28
private theorem box23817_2_gram26_checked : box23817_2_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box23817_2_gram26_run box23817_2_gram26_left_eq box23817_2_gram26_right_eq box23817_2_gram27_checked box23817_2_gram28_checked

private def box23817_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram25_right.bind (run row23817Orientation.signs 32 0x94a79765746597a495b354b3b593b953b382b3626352753282717461546176217321432194b064b04260716053b932b6617595b390b3b593b263b063b953b253b38275328132827140617621732164b07160))).map Grid.toRows)
private def box23817_2_gram29_run0 : Option (Grid 12) := box23817_2_gram29_run0Rows.map Grid.ofRows
private theorem box23817_2_gram29_run0_eq : (box23817_2_gram25_right.bind (run row23817Orientation.signs 32 0x94a79765746597a495b354b3b593b953b382b3626352753282717461546176217321432194b064b04260716053b932b6617595b390b3b593b263b063b953b253b38275328132827140617621732164b07160)) = box23817_2_gram29_run0 := by decide +kernel

private def box23817_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram29_run0.bind (run row23817Orientation.signs 9 0x94a79765746597a495b354b3b593b953b382))).map Grid.toRows)
private def box23817_2_gram29_run32 : Option (Grid 12) := box23817_2_gram29_run32Rows.map Grid.ofRows
private theorem box23817_2_gram29_run32_eq : (box23817_2_gram29_run0.bind (run row23817Orientation.signs 9 0x94a79765746597a495b354b3b593b953b382)) = box23817_2_gram29_run32 := by decide +kernel

private theorem box23817_2_gram29_run : box23817_2_gram25_right.bind (run row23817Orientation.signs 41 0x94a79765746597a495b354b3b593b953b382b3626352753282717461546176217321432194b064b04260716053b932b6617595b390b3b593b263b063b953b253b38275328132827140617621732164b07160) = box23817_2_gram29_run32 :=
  run_from_eq row23817Orientation.signs 32 9 0x94a79765746597a495b354b3b593b953b382b3626352753282717461546176217321432194b064b04260716053b932b6617595b390b3b593b263b063b953b253b38275328132827140617621732164b07160 box23817_2_gram29_run0_eq (box23817_2_gram29_run32_eq)

def box23817_2_gram29 : Tree 12 := .close 41 0x94a79765746597a495b354b3b593b953b382b3626352753282717461546176217321432194b064b04260716053b932b6617595b390b3b593b263b063b953b253b38275328132827140617621732164b07160
private theorem box23817_2_gram29_checked : box23817_2_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box23817_2_gram29_run (by decide +kernel)

def box23817_2_gram25 : Tree 12 := .split 60 0x406164b0b960b061406164b0b132b061406164b0b160b382b532b13282714061762164b07160b3828271b0617621b1607160b3626352b132b06176213210b3826152827171602160631032106052762153215021716021606152605276215021716021606052762150212160712021536021612042103210 0 7 (185992950257287) box23817_2_gram26 box23817_2_gram29
private theorem box23817_2_gram25_checked : box23817_2_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box23817_2_gram25_run box23817_2_gram25_left_eq box23817_2_gram25_right_eq box23817_2_gram26_checked box23817_2_gram29_checked

private def box23817_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram24_right.bind (run row23817Orientation.signs 29 0xb083b382b362b0626352615260528271806140515021213071203210213032105461b32121303210b18261528271213071203210213073203210))).map Grid.toRows)
private def box23817_2_gram30_run0 : Option (Grid 12) := box23817_2_gram30_run0Rows.map Grid.ofRows
private theorem box23817_2_gram30_run0_eq : (box23817_2_gram24_right.bind (run row23817Orientation.signs 29 0xb083b382b362b0626352615260528271806140515021213071203210213032105461b32121303210b18261528271213071203210213073203210)) = box23817_2_gram30_run0 := by decide +kernel

private theorem box23817_2_gram30_run : box23817_2_gram24_right.bind (run row23817Orientation.signs 29 0xb083b382b362b0626352615260528271806140515021213071203210213032105461b32121303210b18261528271213071203210213073203210) = box23817_2_gram30_run0 :=
  box23817_2_gram30_run0_eq

private def box23817_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram30_run0 0 0 0 7 (185992950257287) false).map Grid.toRows)
private def box23817_2_gram30_left : Option (Grid 12) := box23817_2_gram30_leftRows.map Grid.ofRows
private theorem box23817_2_gram30_left_eq : splitChild? row23817Orientation.signs box23817_2_gram30_run0 0 0 0 7 (185992950257287) false = box23817_2_gram30_left := by decide +kernel

private def box23817_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram30_run0 0 0 0 7 (185992950257287) true).map Grid.toRows)
private def box23817_2_gram30_right : Option (Grid 12) := box23817_2_gram30_rightRows.map Grid.ofRows
private theorem box23817_2_gram30_right_eq : splitChild? row23817Orientation.signs box23817_2_gram30_run0 0 0 0 7 (185992950257287) true = box23817_2_gram30_right := by decide +kernel

private def box23817_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram30_left.bind (run row23817Orientation.signs 3 0x64b0b0838061))).map Grid.toRows)
private def box23817_2_gram31_run0 : Option (Grid 12) := box23817_2_gram31_run0Rows.map Grid.ofRows
private theorem box23817_2_gram31_run0_eq : (box23817_2_gram30_left.bind (run row23817Orientation.signs 3 0x64b0b0838061)) = box23817_2_gram31_run0 := by decide +kernel

private theorem box23817_2_gram31_run : box23817_2_gram30_left.bind (run row23817Orientation.signs 3 0x64b0b0838061) = box23817_2_gram31_run0 :=
  box23817_2_gram31_run0_eq

private def box23817_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram31_run0 0 0 1 2 (88759690163545) false).map Grid.toRows)
private def box23817_2_gram31_left : Option (Grid 12) := box23817_2_gram31_leftRows.map Grid.ofRows
private theorem box23817_2_gram31_left_eq : splitChild? row23817Orientation.signs box23817_2_gram31_run0 0 0 1 2 (88759690163545) false = box23817_2_gram31_left := by decide +kernel

private def box23817_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_2_gram31_run0 0 0 1 2 (88759690163545) true).map Grid.toRows)
private def box23817_2_gram31_right : Option (Grid 12) := box23817_2_gram31_rightRows.map Grid.ofRows
private theorem box23817_2_gram31_right_eq : splitChild? row23817Orientation.signs box23817_2_gram31_run0 0 0 1 2 (88759690163545) true = box23817_2_gram31_right := by decide +kernel

private def box23817_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram31_left.bind (run row23817Orientation.signs 32 0x53977396957697a475327461762194b064b073b894a790b3b783b083b9639753b382b362b062635261526052b73275328032827174614051762173215321502171203210))).map Grid.toRows)
private def box23817_2_gram32_run0 : Option (Grid 12) := box23817_2_gram32_run0Rows.map Grid.ofRows
private theorem box23817_2_gram32_run0_eq : (box23817_2_gram31_left.bind (run row23817Orientation.signs 32 0x53977396957697a475327461762194b064b073b894a790b3b783b083b9639753b382b362b062635261526052b73275328032827174614051762173215321502171203210)) = box23817_2_gram32_run0 := by decide +kernel

private def box23817_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram32_run0.bind (run row23817Orientation.signs 2 0x53977396))).map Grid.toRows)
private def box23817_2_gram32_run32 : Option (Grid 12) := box23817_2_gram32_run32Rows.map Grid.ofRows
private theorem box23817_2_gram32_run32_eq : (box23817_2_gram32_run0.bind (run row23817Orientation.signs 2 0x53977396)) = box23817_2_gram32_run32 := by decide +kernel

private theorem box23817_2_gram32_run : box23817_2_gram31_left.bind (run row23817Orientation.signs 34 0x53977396957697a475327461762194b064b073b894a790b3b783b083b9639753b382b362b062635261526052b73275328032827174614051762173215321502171203210) = box23817_2_gram32_run32 :=
  run_from_eq row23817Orientation.signs 32 2 0x53977396957697a475327461762194b064b073b894a790b3b783b083b9639753b382b362b062635261526052b73275328032827174614051762173215321502171203210 box23817_2_gram32_run0_eq (box23817_2_gram32_run32_eq)

def box23817_2_gram32 : Tree 12 := .close 34 0x53977396957697a475327461762194b064b073b894a790b3b783b083b9639753b382b362b062635261526052b73275328032827174614051762173215321502171203210
private theorem box23817_2_gram32_checked : box23817_2_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box23817_2_gram32_run (by decide +kernel)

private def box23817_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram31_right.bind (run row23817Orientation.signs 32 0xa394a37473b243b2b382b73282b1b781827174614361b2614261762194b064b043b06490b9602130b1207120321094a790b3b083b9639753b382b362b162b0626352615260527532827174514251405175217321532180215021213071203210))).map Grid.toRows)
private def box23817_2_gram33_run0 : Option (Grid 12) := box23817_2_gram33_run0Rows.map Grid.ofRows
private theorem box23817_2_gram33_run0_eq : (box23817_2_gram31_right.bind (run row23817Orientation.signs 32 0xa394a37473b243b2b382b73282b1b781827174614361b2614261762194b064b043b06490b9602130b1207120321094a790b3b083b9639753b382b362b162b0626352615260527532827174514251405175217321532180215021213071203210)) = box23817_2_gram33_run0 := by decide +kernel

private def box23817_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram33_run0.bind (run row23817Orientation.signs 16 0xa394a37473b243b2b382b73282b1b781827174614361b2614261762194b064b0))).map Grid.toRows)
private def box23817_2_gram33_run32 : Option (Grid 12) := box23817_2_gram33_run32Rows.map Grid.ofRows
private theorem box23817_2_gram33_run32_eq : (box23817_2_gram33_run0.bind (run row23817Orientation.signs 16 0xa394a37473b243b2b382b73282b1b781827174614361b2614261762194b064b0)) = box23817_2_gram33_run32 := by decide +kernel

private theorem box23817_2_gram33_run : box23817_2_gram31_right.bind (run row23817Orientation.signs 48 0xa394a37473b243b2b382b73282b1b781827174614361b2614261762194b064b043b06490b9602130b1207120321094a790b3b083b9639753b382b362b162b0626352615260527532827174514251405175217321532180215021213071203210) = box23817_2_gram33_run32 :=
  run_from_eq row23817Orientation.signs 32 16 0xa394a37473b243b2b382b73282b1b781827174614361b2614261762194b064b043b06490b9602130b1207120321094a790b3b083b9639753b382b362b162b0626352615260527532827174514251405175217321532180215021213071203210 box23817_2_gram33_run0_eq (box23817_2_gram33_run32_eq)

def box23817_2_gram33 : Tree 12 := .close 48 0xa394a37473b243b2b382b73282b1b781827174614361b2614261762194b064b043b06490b9602130b1207120321094a790b3b083b9639753b382b362b162b0626352615260527532827174514251405175217321532180215021213071203210
private theorem box23817_2_gram33_checked : box23817_2_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box23817_2_gram33_run (by decide +kernel)

def box23817_2_gram31 : Tree 12 := .split 3 0x64b0b0838061 1 2 (88759690163545) box23817_2_gram32 box23817_2_gram33
private theorem box23817_2_gram31_checked : box23817_2_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box23817_2_gram31_run box23817_2_gram31_left_eq box23817_2_gram31_right_eq box23817_2_gram32_checked box23817_2_gram33_checked

private def box23817_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_2_gram30_right.bind (run row23817Orientation.signs 20 0x74a994a797a47461762194b064b0b9609760716090b3b083b953b382b532803282717621b9607120))).map Grid.toRows)
private def box23817_2_gram34_run0 : Option (Grid 12) := box23817_2_gram34_run0Rows.map Grid.ofRows
private theorem box23817_2_gram34_run0_eq : (box23817_2_gram30_right.bind (run row23817Orientation.signs 20 0x74a994a797a47461762194b064b0b9609760716090b3b083b953b382b532803282717621b9607120)) = box23817_2_gram34_run0 := by decide +kernel

private theorem box23817_2_gram34_run : box23817_2_gram30_right.bind (run row23817Orientation.signs 20 0x74a994a797a47461762194b064b0b9609760716090b3b083b953b382b532803282717621b9607120) = box23817_2_gram34_run0 :=
  box23817_2_gram34_run0_eq

def box23817_2_gram34 : Tree 12 := .close 20 0x74a994a797a47461762194b064b0b9609760716090b3b083b953b382b532803282717621b9607120
private theorem box23817_2_gram34_checked : box23817_2_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box23817_2_gram34_run (by decide +kernel)

def box23817_2_gram30 : Tree 12 := .split 29 0xb083b382b362b0626352615260528271806140515021213071203210213032105461b32121303210b18261528271213071203210213073203210 0 7 (185992950257287) box23817_2_gram31 box23817_2_gram34
private theorem box23817_2_gram30_checked : box23817_2_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box23817_2_gram30_run box23817_2_gram30_left_eq box23817_2_gram30_right_eq box23817_2_gram31_checked box23817_2_gram34_checked

def box23817_2_gram24 : Tree 12 := .split 0 0x0 1 2 (78994580998040) box23817_2_gram25 box23817_2_gram30
private theorem box23817_2_gram24_checked : box23817_2_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box23817_2_gram24_run box23817_2_gram24_left_eq box23817_2_gram24_right_eq box23817_2_gram25_checked box23817_2_gram30_checked

def box23817_2_gram6 : Tree 12 := .split 2 0x21303210 0 7 (167089709655262) box23817_2_gram7 box23817_2_gram24
theorem box23817_2_gram6_checked : box23817_2_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_2_gram6_run box23817_2_gram6_left_eq box23817_2_gram6_right_eq box23817_2_gram7_checked box23817_2_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
