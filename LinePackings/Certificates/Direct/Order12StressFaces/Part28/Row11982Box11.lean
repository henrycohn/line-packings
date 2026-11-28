module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11982_11_start : Option (Grid 12) := box11982_11_startRows.map Grid.ofRows
private theorem box11982_11_start_eq : (some (angleStart row11982Pattern row11982Cuts (207851678114774, 208221114021707))) = box11982_11_start := by decide +kernel

private def box11982_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_start.bind (run row11982Orientation.signs 23 0x703260325032213053b7b376b276327692b5b2637063b372607276323276b2637063b37276328763b26332706130))).map Grid.toRows)
private def box11982_11_gram0_run0 : Option (Grid 12) := box11982_11_gram0_run0Rows.map Grid.ofRows
private theorem box11982_11_gram0_run0_eq : (box11982_11_start.bind (run row11982Orientation.signs 23 0x703260325032213053b7b376b276327692b5b2637063b372607276323276b2637063b37276328763b26332706130)) = box11982_11_gram0_run0 := by decide +kernel

private theorem box11982_11_gram0_run : box11982_11_start.bind (run row11982Orientation.signs 23 0x703260325032213053b7b376b276327692b5b2637063b372607276323276b2637063b37276328763b26332706130) = box11982_11_gram0_run0 :=
  box11982_11_gram0_run0_eq

private def box11982_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram0_run0 0 0 0 5 (103800010314553) false).map Grid.toRows)
private def box11982_11_gram0_left : Option (Grid 12) := box11982_11_gram0_leftRows.map Grid.ofRows
private theorem box11982_11_gram0_left_eq : splitChild? row11982Orientation.signs box11982_11_gram0_run0 0 0 0 5 (103800010314553) false = box11982_11_gram0_left := by decide +kernel

private def box11982_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram0_run0 0 0 0 5 (103800010314553) true).map Grid.toRows)
private def box11982_11_gram0_right : Option (Grid 12) := box11982_11_gram0_rightRows.map Grid.ofRows
private theorem box11982_11_gram0_right_eq : splitChild? row11982Orientation.signs box11982_11_gram0_run0 0 0 0 5 (103800010314553) true = box11982_11_gram0_right := by decide +kernel

private theorem box11982_11_gram1_run : box11982_11_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram0_left

private def box11982_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram0_left 0 0 3 5 (-133542197586001) false).map Grid.toRows)
private def box11982_11_gram1_left : Option (Grid 12) := box11982_11_gram1_leftRows.map Grid.ofRows
private theorem box11982_11_gram1_left_eq : splitChild? row11982Orientation.signs box11982_11_gram0_left 0 0 3 5 (-133542197586001) false = box11982_11_gram1_left := by decide +kernel

private def box11982_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram0_left 0 0 3 5 (-133542197586001) true).map Grid.toRows)
private def box11982_11_gram1_right : Option (Grid 12) := box11982_11_gram1_rightRows.map Grid.ofRows
private theorem box11982_11_gram1_right_eq : splitChild? row11982Orientation.signs box11982_11_gram0_left 0 0 3 5 (-133542197586001) true = box11982_11_gram1_right := by decide +kernel

private theorem box11982_11_gram2_run : box11982_11_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram1_left

private def box11982_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram1_left 0 0 0 5 (64647990359825) false).map Grid.toRows)
private def box11982_11_gram2_left : Option (Grid 12) := box11982_11_gram2_leftRows.map Grid.ofRows
private theorem box11982_11_gram2_left_eq : splitChild? row11982Orientation.signs box11982_11_gram1_left 0 0 0 5 (64647990359825) false = box11982_11_gram2_left := by decide +kernel

private def box11982_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram1_left 0 0 0 5 (64647990359825) true).map Grid.toRows)
private def box11982_11_gram2_right : Option (Grid 12) := box11982_11_gram2_rightRows.map Grid.ofRows
private theorem box11982_11_gram2_right_eq : splitChild? row11982Orientation.signs box11982_11_gram1_left 0 0 0 5 (64647990359825) true = box11982_11_gram2_right := by decide +kernel

private theorem box11982_11_gram3_run : box11982_11_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram2_left

private def box11982_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram2_left 0 0 3 5 (-170881655803854) false).map Grid.toRows)
private def box11982_11_gram3_left : Option (Grid 12) := box11982_11_gram3_leftRows.map Grid.ofRows
private theorem box11982_11_gram3_left_eq : splitChild? row11982Orientation.signs box11982_11_gram2_left 0 0 3 5 (-170881655803854) false = box11982_11_gram3_left := by decide +kernel

private def box11982_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram2_left 0 0 3 5 (-170881655803854) true).map Grid.toRows)
private def box11982_11_gram3_right : Option (Grid 12) := box11982_11_gram3_rightRows.map Grid.ofRows
private theorem box11982_11_gram3_right_eq : splitChild? row11982Orientation.signs box11982_11_gram2_left 0 0 3 5 (-170881655803854) true = box11982_11_gram3_right := by decide +kernel

private def box11982_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram3_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_11_gram4_run0 : Option (Grid 12) := box11982_11_gram4_run0Rows.map Grid.ofRows
private theorem box11982_11_gram4_run0_eq : (box11982_11_gram3_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_11_gram4_run0 := by decide +kernel

private theorem box11982_11_gram4_run : box11982_11_gram3_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_11_gram4_run0 :=
  box11982_11_gram4_run0_eq

def box11982_11_gram4 : Tree 12 := .close 1 0x5130
private theorem box11982_11_gram4_checked : box11982_11_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram4_run (by decide +kernel)

private def box11982_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram3_right.bind (run row11982Orientation.signs 3 0x8170a3758753))).map Grid.toRows)
private def box11982_11_gram5_run0 : Option (Grid 12) := box11982_11_gram5_run0Rows.map Grid.ofRows
private theorem box11982_11_gram5_run0_eq : (box11982_11_gram3_right.bind (run row11982Orientation.signs 3 0x8170a3758753)) = box11982_11_gram5_run0 := by decide +kernel

private theorem box11982_11_gram5_run : box11982_11_gram3_right.bind (run row11982Orientation.signs 3 0x8170a3758753) = box11982_11_gram5_run0 :=
  box11982_11_gram5_run0_eq

private def box11982_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram5_run0 0 0 0 5 (45071980382461) false).map Grid.toRows)
private def box11982_11_gram5_left : Option (Grid 12) := box11982_11_gram5_leftRows.map Grid.ofRows
private theorem box11982_11_gram5_left_eq : splitChild? row11982Orientation.signs box11982_11_gram5_run0 0 0 0 5 (45071980382461) false = box11982_11_gram5_left := by decide +kernel

private def box11982_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram5_run0 0 0 0 5 (45071980382461) true).map Grid.toRows)
private def box11982_11_gram5_right : Option (Grid 12) := box11982_11_gram5_rightRows.map Grid.ofRows
private theorem box11982_11_gram5_right_eq : splitChild? row11982Orientation.signs box11982_11_gram5_run0 0 0 0 5 (45071980382461) true = box11982_11_gram5_right := by decide +kernel

private def box11982_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram5_left.bind (run row11982Orientation.signs 1 0x5120))).map Grid.toRows)
private def box11982_11_gram6_run0 : Option (Grid 12) := box11982_11_gram6_run0Rows.map Grid.ofRows
private theorem box11982_11_gram6_run0_eq : (box11982_11_gram5_left.bind (run row11982Orientation.signs 1 0x5120)) = box11982_11_gram6_run0 := by decide +kernel

private theorem box11982_11_gram6_run : box11982_11_gram5_left.bind (run row11982Orientation.signs 1 0x5120) = box11982_11_gram6_run0 :=
  box11982_11_gram6_run0_eq

private def box11982_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram6_run0 0 0 3 5 (-152211926694928) false).map Grid.toRows)
private def box11982_11_gram6_left : Option (Grid 12) := box11982_11_gram6_leftRows.map Grid.ofRows
private theorem box11982_11_gram6_left_eq : splitChild? row11982Orientation.signs box11982_11_gram6_run0 0 0 3 5 (-152211926694928) false = box11982_11_gram6_left := by decide +kernel

private def box11982_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram6_run0 0 0 3 5 (-152211926694928) true).map Grid.toRows)
private def box11982_11_gram6_right : Option (Grid 12) := box11982_11_gram6_rightRows.map Grid.ofRows
private theorem box11982_11_gram6_right_eq : splitChild? row11982Orientation.signs box11982_11_gram6_run0 0 0 3 5 (-152211926694928) true = box11982_11_gram6_right := by decide +kernel

private def box11982_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram6_left.bind (run row11982Orientation.signs 30 0x6085915240a19286827591a451a4a154a183a67365738150518351328150213096b5a875a375a07551837083827380738753a253a053653232505130))).map Grid.toRows)
private def box11982_11_gram7_run0 : Option (Grid 12) := box11982_11_gram7_run0Rows.map Grid.ofRows
private theorem box11982_11_gram7_run0_eq : (box11982_11_gram6_left.bind (run row11982Orientation.signs 30 0x6085915240a19286827591a451a4a154a183a67365738150518351328150213096b5a875a375a07551837083827380738753a253a053653232505130)) = box11982_11_gram7_run0 := by decide +kernel

private theorem box11982_11_gram7_run : box11982_11_gram6_left.bind (run row11982Orientation.signs 30 0x6085915240a19286827591a451a4a154a183a67365738150518351328150213096b5a875a375a07551837083827380738753a253a053653232505130) = box11982_11_gram7_run0 :=
  box11982_11_gram7_run0_eq

private def box11982_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram7_run0 0 0 0 5 (35283975393779) false).map Grid.toRows)
private def box11982_11_gram7_left : Option (Grid 12) := box11982_11_gram7_leftRows.map Grid.ofRows
private theorem box11982_11_gram7_left_eq : splitChild? row11982Orientation.signs box11982_11_gram7_run0 0 0 0 5 (35283975393779) false = box11982_11_gram7_left := by decide +kernel

private def box11982_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram7_run0 0 0 0 5 (35283975393779) true).map Grid.toRows)
private def box11982_11_gram7_right : Option (Grid 12) := box11982_11_gram7_rightRows.map Grid.ofRows
private theorem box11982_11_gram7_right_eq : splitChild? row11982Orientation.signs box11982_11_gram7_run0 0 0 0 5 (35283975393779) true = box11982_11_gram7_right := by decide +kernel

private def box11982_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram7_left.bind (run row11982Orientation.signs 15 0x9321219591a4a95292519231935091502130321090859051904121505120))).map Grid.toRows)
private def box11982_11_gram8_run0 : Option (Grid 12) := box11982_11_gram8_run0Rows.map Grid.ofRows
private theorem box11982_11_gram8_run0_eq : (box11982_11_gram7_left.bind (run row11982Orientation.signs 15 0x9321219591a4a95292519231935091502130321090859051904121505120)) = box11982_11_gram8_run0 := by decide +kernel

private theorem box11982_11_gram8_run : box11982_11_gram7_left.bind (run row11982Orientation.signs 15 0x9321219591a4a95292519231935091502130321090859051904121505120) = box11982_11_gram8_run0 :=
  box11982_11_gram8_run0_eq

def box11982_11_gram8 : Tree 12 := .close 15 0x9321219591a4a95292519231935091502130321090859051904121505120
private theorem box11982_11_gram8_checked : box11982_11_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram8_run (by decide +kernel)

private def box11982_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram7_right.bind (run row11982Orientation.signs 32 0x61b996a86198b19591a4a693a673a963b1326132a9419650935091508150b130213063a8b0959085a154807370536172b062a652603290519041325021505130))).map Grid.toRows)
private def box11982_11_gram9_run0 : Option (Grid 12) := box11982_11_gram9_run0Rows.map Grid.ofRows
private theorem box11982_11_gram9_run0_eq : (box11982_11_gram7_right.bind (run row11982Orientation.signs 32 0x61b996a86198b19591a4a693a673a963b1326132a9419650935091508150b130213063a8b0959085a154807370536172b062a652603290519041325021505130)) = box11982_11_gram9_run0 := by decide +kernel

private theorem box11982_11_gram9_run : box11982_11_gram7_right.bind (run row11982Orientation.signs 32 0x61b996a86198b19591a4a693a673a963b1326132a9419650935091508150b130213063a8b0959085a154807370536172b062a652603290519041325021505130) = box11982_11_gram9_run0 :=
  box11982_11_gram9_run0_eq

def box11982_11_gram9 : Tree 12 := .close 32 0x61b996a86198b19591a4a693a673a963b1326132a9419650935091508150b130213063a8b0959085a154807370536172b062a652603290519041325021505130
private theorem box11982_11_gram9_checked : box11982_11_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram9_run (by decide +kernel)

def box11982_11_gram7 : Tree 12 := .split 30 0x6085915240a19286827591a451a4a154a183a67365738150518351328150213096b5a875a375a07551837083827380738753a253a053653232505130 0 5 (35283975393779) box11982_11_gram8 box11982_11_gram9
private theorem box11982_11_gram7_checked : box11982_11_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram7_run box11982_11_gram7_left_eq box11982_11_gram7_right_eq box11982_11_gram8_checked box11982_11_gram9_checked

private def box11982_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram6_right.bind (run row11982Orientation.signs 19 0x51a4a183815051a4a1838150928651838150968782767085a875a37593755183657382738753))).map Grid.toRows)
private def box11982_11_gram10_run0 : Option (Grid 12) := box11982_11_gram10_run0Rows.map Grid.ofRows
private theorem box11982_11_gram10_run0_eq : (box11982_11_gram6_right.bind (run row11982Orientation.signs 19 0x51a4a183815051a4a1838150928651838150968782767085a875a37593755183657382738753)) = box11982_11_gram10_run0 := by decide +kernel

private theorem box11982_11_gram10_run : box11982_11_gram6_right.bind (run row11982Orientation.signs 19 0x51a4a183815051a4a1838150928651838150968782767085a875a37593755183657382738753) = box11982_11_gram10_run0 :=
  box11982_11_gram10_run0_eq

private def box11982_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram10_run0 0 0 0 5 (35283975393779) false).map Grid.toRows)
private def box11982_11_gram10_left : Option (Grid 12) := box11982_11_gram10_leftRows.map Grid.ofRows
private theorem box11982_11_gram10_left_eq : splitChild? row11982Orientation.signs box11982_11_gram10_run0 0 0 0 5 (35283975393779) false = box11982_11_gram10_left := by decide +kernel

private def box11982_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram10_run0 0 0 0 5 (35283975393779) true).map Grid.toRows)
private def box11982_11_gram10_right : Option (Grid 12) := box11982_11_gram10_rightRows.map Grid.ofRows
private theorem box11982_11_gram10_right_eq : splitChild? row11982Orientation.signs box11982_11_gram10_run0 0 0 0 5 (35283975393779) true = box11982_11_gram10_right := by decide +kernel

private def box11982_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram10_left.bind (run row11982Orientation.signs 23 0x95729762956296527632925197216580723071302130321091a4a183807381537053915270512150513065205120))).map Grid.toRows)
private def box11982_11_gram11_run0 : Option (Grid 12) := box11982_11_gram11_run0Rows.map Grid.ofRows
private theorem box11982_11_gram11_run0_eq : (box11982_11_gram10_left.bind (run row11982Orientation.signs 23 0x95729762956296527632925197216580723071302130321091a4a183807381537053915270512150513065205120)) = box11982_11_gram11_run0 := by decide +kernel

private theorem box11982_11_gram11_run : box11982_11_gram10_left.bind (run row11982Orientation.signs 23 0x95729762956296527632925197216580723071302130321091a4a183807381537053915270512150513065205120) = box11982_11_gram11_run0 :=
  box11982_11_gram11_run0_eq

def box11982_11_gram11 : Tree 12 := .close 23 0x95729762956296527632925197216580723071302130321091a4a183807381537053915270512150513065205120
private theorem box11982_11_gram11_checked : box11982_11_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram11_run (by decide +kernel)

private def box11982_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram10_right.bind (run row11982Orientation.signs 32 0x951051a7907691a4a19471835192915292519231a950965091509076a07591a451a4a1837032603290519031815021305120321097869152763221303210908591a4a183a0536052815021505130))).map Grid.toRows)
private def box11982_11_gram12_run0 : Option (Grid 12) := box11982_11_gram12_run0Rows.map Grid.ofRows
private theorem box11982_11_gram12_run0_eq : (box11982_11_gram10_right.bind (run row11982Orientation.signs 32 0x951051a7907691a4a19471835192915292519231a950965091509076a07591a451a4a1837032603290519031815021305120321097869152763221303210908591a4a183a0536052815021505130)) = box11982_11_gram12_run0 := by decide +kernel

private def box11982_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram12_run0.bind (run row11982Orientation.signs 7 0x951051a7907691a4a19471835192))).map Grid.toRows)
private def box11982_11_gram12_run32 : Option (Grid 12) := box11982_11_gram12_run32Rows.map Grid.ofRows
private theorem box11982_11_gram12_run32_eq : (box11982_11_gram12_run0.bind (run row11982Orientation.signs 7 0x951051a7907691a4a19471835192)) = box11982_11_gram12_run32 := by decide +kernel

private theorem box11982_11_gram12_run : box11982_11_gram10_right.bind (run row11982Orientation.signs 39 0x951051a7907691a4a19471835192915292519231a950965091509076a07591a451a4a1837032603290519031815021305120321097869152763221303210908591a4a183a0536052815021505130) = box11982_11_gram12_run32 :=
  run_from_eq row11982Orientation.signs 32 7 0x951051a7907691a4a19471835192915292519231a950965091509076a07591a451a4a1837032603290519031815021305120321097869152763221303210908591a4a183a0536052815021505130 box11982_11_gram12_run0_eq (box11982_11_gram12_run32_eq)

def box11982_11_gram12 : Tree 12 := .close 39 0x951051a7907691a4a19471835192915292519231a950965091509076a07591a451a4a1837032603290519031815021305120321097869152763221303210908591a4a183a0536052815021505130
private theorem box11982_11_gram12_checked : box11982_11_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram12_run (by decide +kernel)

def box11982_11_gram10 : Tree 12 := .split 19 0x51a4a183815051a4a1838150928651838150968782767085a875a37593755183657382738753 0 5 (35283975393779) box11982_11_gram11 box11982_11_gram12
private theorem box11982_11_gram10_checked : box11982_11_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram10_run box11982_11_gram10_left_eq box11982_11_gram10_right_eq box11982_11_gram11_checked box11982_11_gram12_checked

def box11982_11_gram6 : Tree 12 := .split 1 0x5120 3 5 (-152211926694928) box11982_11_gram7 box11982_11_gram10
private theorem box11982_11_gram6_checked : box11982_11_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram6_run box11982_11_gram6_left_eq box11982_11_gram6_right_eq box11982_11_gram7_checked box11982_11_gram10_checked

private theorem box11982_11_gram13_run : box11982_11_gram5_right.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram5_right :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram5_right

private def box11982_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram5_right 0 0 3 5 (-152211926694928) false).map Grid.toRows)
private def box11982_11_gram13_left : Option (Grid 12) := box11982_11_gram13_leftRows.map Grid.ofRows
private theorem box11982_11_gram13_left_eq : splitChild? row11982Orientation.signs box11982_11_gram5_right 0 0 3 5 (-152211926694928) false = box11982_11_gram13_left := by decide +kernel

private def box11982_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram5_right 0 0 3 5 (-152211926694928) true).map Grid.toRows)
private def box11982_11_gram13_right : Option (Grid 12) := box11982_11_gram13_rightRows.map Grid.ofRows
private theorem box11982_11_gram13_right_eq : splitChild? row11982Orientation.signs box11982_11_gram5_right 0 0 3 5 (-152211926694928) true = box11982_11_gram13_right := by decide +kernel

private def box11982_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram13_left.bind (run row11982Orientation.signs 32 0x7610619891549152605254a165719651619891a451a4a154a183917254a06170813071309786928696b5a875a37582758175a0757083827380738753a0537053653240314350325021505130))).map Grid.toRows)
private def box11982_11_gram14_run0 : Option (Grid 12) := box11982_11_gram14_run0Rows.map Grid.ofRows
private theorem box11982_11_gram14_run0_eq : (box11982_11_gram13_left.bind (run row11982Orientation.signs 32 0x7610619891549152605254a165719651619891a451a4a154a183917254a06170813071309786928696b5a875a37582758175a0757083827380738753a0537053653240314350325021505130)) = box11982_11_gram14_run0 := by decide +kernel

private def box11982_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram14_run0.bind (run row11982Orientation.signs 6 0x7610619891549152605254a1))).map Grid.toRows)
private def box11982_11_gram14_run32 : Option (Grid 12) := box11982_11_gram14_run32Rows.map Grid.ofRows
private theorem box11982_11_gram14_run32_eq : (box11982_11_gram14_run0.bind (run row11982Orientation.signs 6 0x7610619891549152605254a1)) = box11982_11_gram14_run32 := by decide +kernel

private theorem box11982_11_gram14_run : box11982_11_gram13_left.bind (run row11982Orientation.signs 38 0x7610619891549152605254a165719651619891a451a4a154a183917254a06170813071309786928696b5a875a37582758175a0757083827380738753a0537053653240314350325021505130) = box11982_11_gram14_run32 :=
  run_from_eq row11982Orientation.signs 32 6 0x7610619891549152605254a165719651619891a451a4a154a183917254a06170813071309786928696b5a875a37582758175a0757083827380738753a0537053653240314350325021505130 box11982_11_gram14_run0_eq (box11982_11_gram14_run32_eq)

def box11982_11_gram14 : Tree 12 := .close 38 0x7610619891549152605254a165719651619891a451a4a154a183917254a06170813071309786928696b5a875a37582758175a0757083827380738753a0537053653240314350325021505130
private theorem box11982_11_gram14_checked : box11982_11_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram14_run (by decide +kernel)

private def box11982_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram13_right.bind (run row11982Orientation.signs 14 0x51a4a18381709286a05396878276a875a37593757083657382738753))).map Grid.toRows)
private def box11982_11_gram15_run0 : Option (Grid 12) := box11982_11_gram15_run0Rows.map Grid.ofRows
private theorem box11982_11_gram15_run0_eq : (box11982_11_gram13_right.bind (run row11982Orientation.signs 14 0x51a4a18381709286a05396878276a875a37593757083657382738753)) = box11982_11_gram15_run0 := by decide +kernel

private theorem box11982_11_gram15_run : box11982_11_gram13_right.bind (run row11982Orientation.signs 14 0x51a4a18381709286a05396878276a875a37593757083657382738753) = box11982_11_gram15_run0 :=
  box11982_11_gram15_run0_eq

private def box11982_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram15_run0 0 0 0 5 (54859985371143) false).map Grid.toRows)
private def box11982_11_gram15_left : Option (Grid 12) := box11982_11_gram15_leftRows.map Grid.ofRows
private theorem box11982_11_gram15_left_eq : splitChild? row11982Orientation.signs box11982_11_gram15_run0 0 0 0 5 (54859985371143) false = box11982_11_gram15_left := by decide +kernel

private def box11982_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram15_run0 0 0 0 5 (54859985371143) true).map Grid.toRows)
private def box11982_11_gram15_right : Option (Grid 12) := box11982_11_gram15_rightRows.map Grid.ofRows
private theorem box11982_11_gram15_right_eq : splitChild? row11982Orientation.signs box11982_11_gram15_run0 0 0 0 5 (54859985371143) true = box11982_11_gram15_right := by decide +kernel

private def box11982_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram15_left.bind (run row11982Orientation.signs 15 0x904191a451a4a183915240a1815051a4a1838150a07551a4a18381505130))).map Grid.toRows)
private def box11982_11_gram16_run0 : Option (Grid 12) := box11982_11_gram16_run0Rows.map Grid.ofRows
private theorem box11982_11_gram16_run0_eq : (box11982_11_gram15_left.bind (run row11982Orientation.signs 15 0x904191a451a4a183915240a1815051a4a1838150a07551a4a18381505130)) = box11982_11_gram16_run0 := by decide +kernel

private theorem box11982_11_gram16_run : box11982_11_gram15_left.bind (run row11982Orientation.signs 15 0x904191a451a4a183915240a1815051a4a1838150a07551a4a18381505130) = box11982_11_gram16_run0 :=
  box11982_11_gram16_run0_eq

private def box11982_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram16_run0 0 0 3 5 (-142877062140465) false).map Grid.toRows)
private def box11982_11_gram16_left : Option (Grid 12) := box11982_11_gram16_leftRows.map Grid.ofRows
private theorem box11982_11_gram16_left_eq : splitChild? row11982Orientation.signs box11982_11_gram16_run0 0 0 3 5 (-142877062140465) false = box11982_11_gram16_left := by decide +kernel

private def box11982_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram16_run0 0 0 3 5 (-142877062140465) true).map Grid.toRows)
private def box11982_11_gram16_right : Option (Grid 12) := box11982_11_gram16_rightRows.map Grid.ofRows
private theorem box11982_11_gram16_right_eq : splitChild? row11982Orientation.signs box11982_11_gram16_run0 0 0 3 5 (-142877062140465) true = box11982_11_gram16_right := by decide +kernel

private def box11982_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram16_left.bind (run row11982Orientation.signs 23 0x90529251923195809350928682769076978590857083827380738753705360726052763265329051325021505130))).map Grid.toRows)
private def box11982_11_gram17_run0 : Option (Grid 12) := box11982_11_gram17_run0Rows.map Grid.ofRows
private theorem box11982_11_gram17_run0_eq : (box11982_11_gram16_left.bind (run row11982Orientation.signs 23 0x90529251923195809350928682769076978590857083827380738753705360726052763265329051325021505130)) = box11982_11_gram17_run0 := by decide +kernel

private theorem box11982_11_gram17_run : box11982_11_gram16_left.bind (run row11982Orientation.signs 23 0x90529251923195809350928682769076978590857083827380738753705360726052763265329051325021505130) = box11982_11_gram17_run0 :=
  box11982_11_gram17_run0_eq

def box11982_11_gram17 : Tree 12 := .close 23 0x90529251923195809350928682769076978590857083827380738753705360726052763265329051325021505130
private theorem box11982_11_gram17_checked : box11982_11_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram17_run (by decide +kernel)

private def box11982_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram16_right.bind (run row11982Orientation.signs 16 0xa194a1839152923192868276a985a875a3759375817587538153915221505130))).map Grid.toRows)
private def box11982_11_gram18_run0 : Option (Grid 12) := box11982_11_gram18_run0Rows.map Grid.ofRows
private theorem box11982_11_gram18_run0_eq : (box11982_11_gram16_right.bind (run row11982Orientation.signs 16 0xa194a1839152923192868276a985a875a3759375817587538153915221505130)) = box11982_11_gram18_run0 := by decide +kernel

private theorem box11982_11_gram18_run : box11982_11_gram16_right.bind (run row11982Orientation.signs 16 0xa194a1839152923192868276a985a875a3759375817587538153915221505130) = box11982_11_gram18_run0 :=
  box11982_11_gram18_run0_eq

def box11982_11_gram18 : Tree 12 := .close 16 0xa194a1839152923192868276a985a875a3759375817587538153915221505130
private theorem box11982_11_gram18_checked : box11982_11_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram18_run (by decide +kernel)

def box11982_11_gram16 : Tree 12 := .split 15 0x904191a451a4a183915240a1815051a4a1838150a07551a4a18381505130 3 5 (-142877062140465) box11982_11_gram17 box11982_11_gram18
private theorem box11982_11_gram16_checked : box11982_11_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram16_run box11982_11_gram16_left_eq box11982_11_gram16_right_eq box11982_11_gram17_checked box11982_11_gram18_checked

private def box11982_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram15_right.bind (run row11982Orientation.signs 13 0x905292519051923190319152908591a451a4a183815021505130))).map Grid.toRows)
private def box11982_11_gram19_run0 : Option (Grid 12) := box11982_11_gram19_run0Rows.map Grid.ofRows
private theorem box11982_11_gram19_run0_eq : (box11982_11_gram15_right.bind (run row11982Orientation.signs 13 0x905292519051923190319152908591a451a4a183815021505130)) = box11982_11_gram19_run0 := by decide +kernel

private theorem box11982_11_gram19_run : box11982_11_gram15_right.bind (run row11982Orientation.signs 13 0x905292519051923190319152908591a451a4a183815021505130) = box11982_11_gram19_run0 :=
  box11982_11_gram19_run0_eq

def box11982_11_gram19 : Tree 12 := .close 13 0x905292519051923190319152908591a451a4a183815021505130
private theorem box11982_11_gram19_checked : box11982_11_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram19_run (by decide +kernel)

def box11982_11_gram15 : Tree 12 := .split 14 0x51a4a18381709286a05396878276a875a37593757083657382738753 0 5 (54859985371143) box11982_11_gram16 box11982_11_gram19
private theorem box11982_11_gram15_checked : box11982_11_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram15_run box11982_11_gram15_left_eq box11982_11_gram15_right_eq box11982_11_gram16_checked box11982_11_gram19_checked

def box11982_11_gram13 : Tree 12 := .split 0 0x0 3 5 (-152211926694928) box11982_11_gram14 box11982_11_gram15
private theorem box11982_11_gram13_checked : box11982_11_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram13_run box11982_11_gram13_left_eq box11982_11_gram13_right_eq box11982_11_gram14_checked box11982_11_gram15_checked

def box11982_11_gram5 : Tree 12 := .split 3 0x8170a3758753 0 5 (45071980382461) box11982_11_gram6 box11982_11_gram13
private theorem box11982_11_gram5_checked : box11982_11_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram5_run box11982_11_gram5_left_eq box11982_11_gram5_right_eq box11982_11_gram6_checked box11982_11_gram13_checked

def box11982_11_gram3 : Tree 12 := .split 0 0x0 3 5 (-170881655803854) box11982_11_gram4 box11982_11_gram5
private theorem box11982_11_gram3_checked : box11982_11_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram3_run box11982_11_gram3_left_eq box11982_11_gram3_right_eq box11982_11_gram4_checked box11982_11_gram5_checked

private theorem box11982_11_gram20_run : box11982_11_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram2_right

private def box11982_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram2_right 0 0 3 5 (-162953928602684) false).map Grid.toRows)
private def box11982_11_gram20_left : Option (Grid 12) := box11982_11_gram20_leftRows.map Grid.ofRows
private theorem box11982_11_gram20_left_eq : splitChild? row11982Orientation.signs box11982_11_gram2_right 0 0 3 5 (-162953928602684) false = box11982_11_gram20_left := by decide +kernel

private def box11982_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram2_right 0 0 3 5 (-162953928602684) true).map Grid.toRows)
private def box11982_11_gram20_right : Option (Grid 12) := box11982_11_gram20_rightRows.map Grid.ofRows
private theorem box11982_11_gram20_right_eq : splitChild? row11982Orientation.signs box11982_11_gram2_right 0 0 3 5 (-162953928602684) true = box11982_11_gram20_right := by decide +kernel

private def box11982_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram20_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_11_gram21_run0 : Option (Grid 12) := box11982_11_gram21_run0Rows.map Grid.ofRows
private theorem box11982_11_gram21_run0_eq : (box11982_11_gram20_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_11_gram21_run0 := by decide +kernel

private theorem box11982_11_gram21_run : box11982_11_gram20_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_11_gram21_run0 :=
  box11982_11_gram21_run0_eq

def box11982_11_gram21 : Tree 12 := .close 1 0x5130
private theorem box11982_11_gram21_checked : box11982_11_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram21_run (by decide +kernel)

private def box11982_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram20_right.bind (run row11982Orientation.signs 13 0x91a451a4a18360728170a875a3757083657380738753a0537053))).map Grid.toRows)
private def box11982_11_gram22_run0 : Option (Grid 12) := box11982_11_gram22_run0Rows.map Grid.ofRows
private theorem box11982_11_gram22_run0_eq : (box11982_11_gram20_right.bind (run row11982Orientation.signs 13 0x91a451a4a18360728170a875a3757083657380738753a0537053)) = box11982_11_gram22_run0 := by decide +kernel

private theorem box11982_11_gram22_run : box11982_11_gram20_right.bind (run row11982Orientation.signs 13 0x91a451a4a18360728170a875a3757083657380738753a0537053) = box11982_11_gram22_run0 :=
  box11982_11_gram22_run0_eq

private def box11982_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram22_run0 0 0 0 5 (84224000337189) false).map Grid.toRows)
private def box11982_11_gram22_left : Option (Grid 12) := box11982_11_gram22_leftRows.map Grid.ofRows
private theorem box11982_11_gram22_left_eq : splitChild? row11982Orientation.signs box11982_11_gram22_run0 0 0 0 5 (84224000337189) false = box11982_11_gram22_left := by decide +kernel

private def box11982_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram22_run0 0 0 0 5 (84224000337189) true).map Grid.toRows)
private def box11982_11_gram22_right : Option (Grid 12) := box11982_11_gram22_rightRows.map Grid.ofRows
private theorem box11982_11_gram22_right_eq : splitChild? row11982Orientation.signs box11982_11_gram22_run0 0 0 0 5 (84224000337189) true = box11982_11_gram22_right := by decide +kernel

private def box11982_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram22_left.bind (run row11982Orientation.signs 32 0x9041915292b696509041915240314321421092b6403143219650421090414031432143504210915240a192b6b27642a59085a075a154a2536052763265324051325021505130))).map Grid.toRows)
private def box11982_11_gram23_run0 : Option (Grid 12) := box11982_11_gram23_run0Rows.map Grid.ofRows
private theorem box11982_11_gram23_run0_eq : (box11982_11_gram22_left.bind (run row11982Orientation.signs 32 0x9041915292b696509041915240314321421092b6403143219650421090414031432143504210915240a192b6b27642a59085a075a154a2536052763265324051325021505130)) = box11982_11_gram23_run0 := by decide +kernel

private def box11982_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram23_run0.bind (run row11982Orientation.signs 3 0x9041915292b6))).map Grid.toRows)
private def box11982_11_gram23_run32 : Option (Grid 12) := box11982_11_gram23_run32Rows.map Grid.ofRows
private theorem box11982_11_gram23_run32_eq : (box11982_11_gram23_run0.bind (run row11982Orientation.signs 3 0x9041915292b6)) = box11982_11_gram23_run32 := by decide +kernel

private theorem box11982_11_gram23_run : box11982_11_gram22_left.bind (run row11982Orientation.signs 35 0x9041915292b696509041915240314321421092b6403143219650421090414031432143504210915240a192b6b27642a59085a075a154a2536052763265324051325021505130) = box11982_11_gram23_run32 :=
  run_from_eq row11982Orientation.signs 32 3 0x9041915292b696509041915240314321421092b6403143219650421090414031432143504210915240a192b6b27642a59085a075a154a2536052763265324051325021505130 box11982_11_gram23_run0_eq (box11982_11_gram23_run32_eq)

private def box11982_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram23_run32 0 0 3 5 (-148248063094343) false).map Grid.toRows)
private def box11982_11_gram23_left : Option (Grid 12) := box11982_11_gram23_leftRows.map Grid.ofRows
private theorem box11982_11_gram23_left_eq : splitChild? row11982Orientation.signs box11982_11_gram23_run32 0 0 3 5 (-148248063094343) false = box11982_11_gram23_left := by decide +kernel

private def box11982_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram23_run32 0 0 3 5 (-148248063094343) true).map Grid.toRows)
private def box11982_11_gram23_right : Option (Grid 12) := box11982_11_gram23_rightRows.map Grid.ofRows
private theorem box11982_11_gram23_right_eq : splitChild? row11982Orientation.signs box11982_11_gram23_run32 0 0 3 5 (-148248063094343) true = box11982_11_gram23_right := by decide +kernel

private def box11982_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram23_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_11_gram24_run0 : Option (Grid 12) := box11982_11_gram24_run0Rows.map Grid.ofRows
private theorem box11982_11_gram24_run0_eq : (box11982_11_gram23_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_11_gram24_run0 := by decide +kernel

private theorem box11982_11_gram24_run : box11982_11_gram23_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_11_gram24_run0 :=
  box11982_11_gram24_run0_eq

def box11982_11_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_11_gram24_checked : box11982_11_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram24_run (by decide +kernel)

private def box11982_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram23_right.bind (run row11982Orientation.signs 25 0x21979286728591a4a1837183a98097808250215081309687827690769785a875a375a0755183708382738073875370539650))).map Grid.toRows)
private def box11982_11_gram25_run0 : Option (Grid 12) := box11982_11_gram25_run0Rows.map Grid.ofRows
private theorem box11982_11_gram25_run0_eq : (box11982_11_gram23_right.bind (run row11982Orientation.signs 25 0x21979286728591a4a1837183a98097808250215081309687827690769785a875a375a0755183708382738073875370539650)) = box11982_11_gram25_run0 := by decide +kernel

private theorem box11982_11_gram25_run : box11982_11_gram23_right.bind (run row11982Orientation.signs 25 0x21979286728591a4a1837183a98097808250215081309687827690769785a875a375a0755183708382738073875370539650) = box11982_11_gram25_run0 :=
  box11982_11_gram25_run0_eq

def box11982_11_gram25 : Tree 12 := .close 25 0x21979286728591a4a1837183a98097808250215081309687827690769785a875a375a0755183708382738073875370539650
private theorem box11982_11_gram25_checked : box11982_11_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram25_run (by decide +kernel)

def box11982_11_gram23 : Tree 12 := .split 35 0x9041915292b696509041915240314321421092b6403143219650421090414031432143504210915240a192b6b27642a59085a075a154a2536052763265324051325021505130 3 5 (-148248063094343) box11982_11_gram24 box11982_11_gram25
private theorem box11982_11_gram23_checked : box11982_11_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram23_run box11982_11_gram23_left_eq box11982_11_gram23_right_eq box11982_11_gram24_checked box11982_11_gram25_checked

private def box11982_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram22_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_11_gram26_run0 : Option (Grid 12) := box11982_11_gram26_run0Rows.map Grid.ofRows
private theorem box11982_11_gram26_run0_eq : (box11982_11_gram22_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_11_gram26_run0 := by decide +kernel

private theorem box11982_11_gram26_run : box11982_11_gram22_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_11_gram26_run0 :=
  box11982_11_gram26_run0_eq

def box11982_11_gram26 : Tree 12 := .close 1 0x5130
private theorem box11982_11_gram26_checked : box11982_11_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram26_run (by decide +kernel)

def box11982_11_gram22 : Tree 12 := .split 13 0x91a451a4a18360728170a875a3757083657380738753a0537053 0 5 (84224000337189) box11982_11_gram23 box11982_11_gram26
private theorem box11982_11_gram22_checked : box11982_11_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram22_run box11982_11_gram22_left_eq box11982_11_gram22_right_eq box11982_11_gram23_checked box11982_11_gram26_checked

def box11982_11_gram20 : Tree 12 := .split 0 0x0 3 5 (-162953928602684) box11982_11_gram21 box11982_11_gram22
private theorem box11982_11_gram20_checked : box11982_11_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram20_run box11982_11_gram20_left_eq box11982_11_gram20_right_eq box11982_11_gram21_checked box11982_11_gram22_checked

def box11982_11_gram2 : Tree 12 := .split 0 0x0 0 5 (64647990359825) box11982_11_gram3 box11982_11_gram20
private theorem box11982_11_gram2_checked : box11982_11_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram2_run box11982_11_gram2_left_eq box11982_11_gram2_right_eq box11982_11_gram3_checked box11982_11_gram20_checked

private def box11982_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968793758753))).map Grid.toRows)
private def box11982_11_gram27_run0 : Option (Grid 12) := box11982_11_gram27_run0Rows.map Grid.ofRows
private theorem box11982_11_gram27_run0_eq : (box11982_11_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968793758753)) = box11982_11_gram27_run0 := by decide +kernel

private theorem box11982_11_gram27_run : box11982_11_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968793758753) = box11982_11_gram27_run0 :=
  box11982_11_gram27_run0_eq

private def box11982_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram27_run0 0 0 0 5 (64647990359825) false).map Grid.toRows)
private def box11982_11_gram27_left : Option (Grid 12) := box11982_11_gram27_leftRows.map Grid.ofRows
private theorem box11982_11_gram27_left_eq : splitChild? row11982Orientation.signs box11982_11_gram27_run0 0 0 0 5 (64647990359825) false = box11982_11_gram27_left := by decide +kernel

private def box11982_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram27_run0 0 0 0 5 (64647990359825) true).map Grid.toRows)
private def box11982_11_gram27_right : Option (Grid 12) := box11982_11_gram27_rightRows.map Grid.ofRows
private theorem box11982_11_gram27_right_eq : splitChild? row11982Orientation.signs box11982_11_gram27_run0 0 0 0 5 (64647990359825) true = box11982_11_gram27_right := by decide +kernel

private theorem box11982_11_gram28_run : box11982_11_gram27_left.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram27_left :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram27_left

private def box11982_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram27_left 0 0 3 5 (-96202739368148) false).map Grid.toRows)
private def box11982_11_gram28_left : Option (Grid 12) := box11982_11_gram28_leftRows.map Grid.ofRows
private theorem box11982_11_gram28_left_eq : splitChild? row11982Orientation.signs box11982_11_gram27_left 0 0 3 5 (-96202739368148) false = box11982_11_gram28_left := by decide +kernel

private def box11982_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram27_left 0 0 3 5 (-96202739368148) true).map Grid.toRows)
private def box11982_11_gram28_right : Option (Grid 12) := box11982_11_gram28_rightRows.map Grid.ofRows
private theorem box11982_11_gram28_right_eq : splitChild? row11982Orientation.signs box11982_11_gram27_left 0 0 3 5 (-96202739368148) true = box11982_11_gram28_right := by decide +kernel

private def box11982_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram28_left.bind (run row11982Orientation.signs 6 0x5183a9539385a875a3758753))).map Grid.toRows)
private def box11982_11_gram29_run0 : Option (Grid 12) := box11982_11_gram29_run0Rows.map Grid.ofRows
private theorem box11982_11_gram29_run0_eq : (box11982_11_gram28_left.bind (run row11982Orientation.signs 6 0x5183a9539385a875a3758753)) = box11982_11_gram29_run0 := by decide +kernel

private theorem box11982_11_gram29_run : box11982_11_gram28_left.bind (run row11982Orientation.signs 6 0x5183a9539385a875a3758753) = box11982_11_gram29_run0 :=
  box11982_11_gram29_run0_eq

private def box11982_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram29_run0 0 0 0 5 (45071980382461) false).map Grid.toRows)
private def box11982_11_gram29_left : Option (Grid 12) := box11982_11_gram29_leftRows.map Grid.ofRows
private theorem box11982_11_gram29_left_eq : splitChild? row11982Orientation.signs box11982_11_gram29_run0 0 0 0 5 (45071980382461) false = box11982_11_gram29_left := by decide +kernel

private def box11982_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram29_run0 0 0 0 5 (45071980382461) true).map Grid.toRows)
private def box11982_11_gram29_right : Option (Grid 12) := box11982_11_gram29_rightRows.map Grid.ofRows
private theorem box11982_11_gram29_right_eq : splitChild? row11982Orientation.signs box11982_11_gram29_run0 0 0 0 5 (45071980382461) true = box11982_11_gram29_right := by decide +kernel

private def box11982_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram29_left.bind (run row11982Orientation.signs 22 0xa192a9729152a132a291a9519751a2519251a9412130321091a4a194a1839152815021505130518381755120))).map Grid.toRows)
private def box11982_11_gram30_run0 : Option (Grid 12) := box11982_11_gram30_run0Rows.map Grid.ofRows
private theorem box11982_11_gram30_run0_eq : (box11982_11_gram29_left.bind (run row11982Orientation.signs 22 0xa192a9729152a132a291a9519751a2519251a9412130321091a4a194a1839152815021505130518381755120)) = box11982_11_gram30_run0 := by decide +kernel

private theorem box11982_11_gram30_run : box11982_11_gram29_left.bind (run row11982Orientation.signs 22 0xa192a9729152a132a291a9519751a2519251a9412130321091a4a194a1839152815021505130518381755120) = box11982_11_gram30_run0 :=
  box11982_11_gram30_run0_eq

def box11982_11_gram30 : Tree 12 := .close 22 0xa192a9729152a132a291a9519751a2519251a9412130321091a4a194a1839152815021505130518381755120
private theorem box11982_11_gram30_checked : box11982_11_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram30_run (by decide +kernel)

private def box11982_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram29_right.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_11_gram31_run0 : Option (Grid 12) := box11982_11_gram31_run0Rows.map Grid.ofRows
private theorem box11982_11_gram31_run0_eq : (box11982_11_gram29_right.bind (run row11982Orientation.signs 1 0x9085)) = box11982_11_gram31_run0 := by decide +kernel

private theorem box11982_11_gram31_run : box11982_11_gram29_right.bind (run row11982Orientation.signs 1 0x9085) = box11982_11_gram31_run0 :=
  box11982_11_gram31_run0_eq

private def box11982_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram31_run0 0 0 3 5 (-114872468477075) false).map Grid.toRows)
private def box11982_11_gram31_left : Option (Grid 12) := box11982_11_gram31_leftRows.map Grid.ofRows
private theorem box11982_11_gram31_left_eq : splitChild? row11982Orientation.signs box11982_11_gram31_run0 0 0 3 5 (-114872468477075) false = box11982_11_gram31_left := by decide +kernel

private def box11982_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram31_run0 0 0 3 5 (-114872468477075) true).map Grid.toRows)
private def box11982_11_gram31_right : Option (Grid 12) := box11982_11_gram31_rightRows.map Grid.ofRows
private theorem box11982_11_gram31_right_eq : splitChild? row11982Orientation.signs box11982_11_gram31_run0 0 0 3 5 (-114872468477075) true = box11982_11_gram31_right := by decide +kernel

private def box11982_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram31_left.bind (run row11982Orientation.signs 30 0x109591a45193a9535192937290529051923190319721219792869076728591a4a18351838273a953917281709687978682767085a875a37587535130))).map Grid.toRows)
private def box11982_11_gram32_run0 : Option (Grid 12) := box11982_11_gram32_run0Rows.map Grid.ofRows
private theorem box11982_11_gram32_run0_eq : (box11982_11_gram31_left.bind (run row11982Orientation.signs 30 0x109591a45193a9535192937290529051923190319721219792869076728591a4a18351838273a953917281709687978682767085a875a37587535130)) = box11982_11_gram32_run0 := by decide +kernel

private theorem box11982_11_gram32_run : box11982_11_gram31_left.bind (run row11982Orientation.signs 30 0x109591a45193a9535192937290529051923190319721219792869076728591a4a18351838273a953917281709687978682767085a875a37587535130) = box11982_11_gram32_run0 :=
  box11982_11_gram32_run0_eq

def box11982_11_gram32 : Tree 12 := .close 30 0x109591a45193a9535192937290529051923190319721219792869076728591a4a18351838273a953917281709687978682767085a875a37587535130
private theorem box11982_11_gram32_checked : box11982_11_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram32_run (by decide +kernel)

private def box11982_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram31_right.bind (run row11982Orientation.signs 4 0xb087b89696878753))).map Grid.toRows)
private def box11982_11_gram33_run0 : Option (Grid 12) := box11982_11_gram33_run0Rows.map Grid.ofRows
private theorem box11982_11_gram33_run0_eq : (box11982_11_gram31_right.bind (run row11982Orientation.signs 4 0xb087b89696878753)) = box11982_11_gram33_run0 := by decide +kernel

private theorem box11982_11_gram33_run : box11982_11_gram31_right.bind (run row11982Orientation.signs 4 0xb087b89696878753) = box11982_11_gram33_run0 :=
  box11982_11_gram33_run0_eq

def box11982_11_gram33 : Tree 12 := .close 4 0xb087b89696878753
private theorem box11982_11_gram33_checked : box11982_11_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram33_run (by decide +kernel)

def box11982_11_gram31 : Tree 12 := .split 1 0x9085 3 5 (-114872468477075) box11982_11_gram32 box11982_11_gram33
private theorem box11982_11_gram31_checked : box11982_11_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram31_run box11982_11_gram31_left_eq box11982_11_gram31_right_eq box11982_11_gram32_checked box11982_11_gram33_checked

def box11982_11_gram29 : Tree 12 := .split 6 0x5183a9539385a875a3758753 0 5 (45071980382461) box11982_11_gram30 box11982_11_gram31
private theorem box11982_11_gram29_checked : box11982_11_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram29_run box11982_11_gram29_left_eq box11982_11_gram29_right_eq box11982_11_gram30_checked box11982_11_gram31_checked

private def box11982_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram28_right.bind (run row11982Orientation.signs 8 0x73866395768593759365658365738753))).map Grid.toRows)
private def box11982_11_gram34_run0 : Option (Grid 12) := box11982_11_gram34_run0Rows.map Grid.ofRows
private theorem box11982_11_gram34_run0_eq : (box11982_11_gram28_right.bind (run row11982Orientation.signs 8 0x73866395768593759365658365738753)) = box11982_11_gram34_run0 := by decide +kernel

private theorem box11982_11_gram34_run : box11982_11_gram28_right.bind (run row11982Orientation.signs 8 0x73866395768593759365658365738753) = box11982_11_gram34_run0 :=
  box11982_11_gram34_run0_eq

def box11982_11_gram34 : Tree 12 := .close 8 0x73866395768593759365658365738753
private theorem box11982_11_gram34_checked : box11982_11_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram34_run (by decide +kernel)

def box11982_11_gram28 : Tree 12 := .split 0 0x0 3 5 (-96202739368148) box11982_11_gram29 box11982_11_gram34
private theorem box11982_11_gram28_checked : box11982_11_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram28_run box11982_11_gram28_left_eq box11982_11_gram28_right_eq box11982_11_gram29_checked box11982_11_gram34_checked

private theorem box11982_11_gram35_run : box11982_11_gram27_right.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram27_right :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram27_right

private def box11982_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram27_right 0 0 3 5 (-96202739368148) false).map Grid.toRows)
private def box11982_11_gram35_left : Option (Grid 12) := box11982_11_gram35_leftRows.map Grid.ofRows
private theorem box11982_11_gram35_left_eq : splitChild? row11982Orientation.signs box11982_11_gram27_right 0 0 3 5 (-96202739368148) false = box11982_11_gram35_left := by decide +kernel

private def box11982_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram27_right 0 0 3 5 (-96202739368148) true).map Grid.toRows)
private def box11982_11_gram35_right : Option (Grid 12) := box11982_11_gram35_rightRows.map Grid.ofRows
private theorem box11982_11_gram35_right_eq : splitChild? row11982Orientation.signs box11982_11_gram27_right 0 0 3 5 (-96202739368148) true = box11982_11_gram35_right := by decide +kernel

private theorem box11982_11_gram36_run : box11982_11_gram35_left.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram35_left :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram35_left

private def box11982_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram35_left 0 0 0 5 (84224000337189) false).map Grid.toRows)
private def box11982_11_gram36_left : Option (Grid 12) := box11982_11_gram36_leftRows.map Grid.ofRows
private theorem box11982_11_gram36_left_eq : splitChild? row11982Orientation.signs box11982_11_gram35_left 0 0 0 5 (84224000337189) false = box11982_11_gram36_left := by decide +kernel

private def box11982_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram35_left 0 0 0 5 (84224000337189) true).map Grid.toRows)
private def box11982_11_gram36_right : Option (Grid 12) := box11982_11_gram36_rightRows.map Grid.ofRows
private theorem box11982_11_gram36_right_eq : splitChild? row11982Orientation.signs box11982_11_gram35_left 0 0 0 5 (84224000337189) true = box11982_11_gram36_right := by decide +kernel

private theorem box11982_11_gram37_run : box11982_11_gram36_left.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram36_left :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram36_left

private def box11982_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram36_left 0 0 3 5 (-114872468477075) false).map Grid.toRows)
private def box11982_11_gram37_left : Option (Grid 12) := box11982_11_gram37_leftRows.map Grid.ofRows
private theorem box11982_11_gram37_left_eq : splitChild? row11982Orientation.signs box11982_11_gram36_left 0 0 3 5 (-114872468477075) false = box11982_11_gram37_left := by decide +kernel

private def box11982_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram36_left 0 0 3 5 (-114872468477075) true).map Grid.toRows)
private def box11982_11_gram37_right : Option (Grid 12) := box11982_11_gram37_rightRows.map Grid.ofRows
private theorem box11982_11_gram37_right_eq : splitChild? row11982Orientation.signs box11982_11_gram36_left 0 0 3 5 (-114872468477075) true = box11982_11_gram37_right := by decide +kernel

private def box11982_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram37_left.bind (run row11982Orientation.signs 22 0x93212130321021979286728591a4a183a95391728170825096879786928682769385a875a375827387537053))).map Grid.toRows)
private def box11982_11_gram38_run0 : Option (Grid 12) := box11982_11_gram38_run0Rows.map Grid.ofRows
private theorem box11982_11_gram38_run0_eq : (box11982_11_gram37_left.bind (run row11982Orientation.signs 22 0x93212130321021979286728591a4a183a95391728170825096879786928682769385a875a375827387537053)) = box11982_11_gram38_run0 := by decide +kernel

private theorem box11982_11_gram38_run : box11982_11_gram37_left.bind (run row11982Orientation.signs 22 0x93212130321021979286728591a4a183a95391728170825096879786928682769385a875a375827387537053) = box11982_11_gram38_run0 :=
  box11982_11_gram38_run0_eq

def box11982_11_gram38 : Tree 12 := .close 22 0x93212130321021979286728591a4a183a95391728170825096879786928682769385a875a375827387537053
private theorem box11982_11_gram38_checked : box11982_11_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram38_run (by decide +kernel)

private def box11982_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram37_right.bind (run row11982Orientation.signs 4 0xb087b89696878753))).map Grid.toRows)
private def box11982_11_gram39_run0 : Option (Grid 12) := box11982_11_gram39_run0Rows.map Grid.ofRows
private theorem box11982_11_gram39_run0_eq : (box11982_11_gram37_right.bind (run row11982Orientation.signs 4 0xb087b89696878753)) = box11982_11_gram39_run0 := by decide +kernel

private theorem box11982_11_gram39_run : box11982_11_gram37_right.bind (run row11982Orientation.signs 4 0xb087b89696878753) = box11982_11_gram39_run0 :=
  box11982_11_gram39_run0_eq

def box11982_11_gram39 : Tree 12 := .close 4 0xb087b89696878753
private theorem box11982_11_gram39_checked : box11982_11_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram39_run (by decide +kernel)

def box11982_11_gram37 : Tree 12 := .split 0 0x0 3 5 (-114872468477075) box11982_11_gram38 box11982_11_gram39
private theorem box11982_11_gram37_checked : box11982_11_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram37_run box11982_11_gram37_left_eq box11982_11_gram37_right_eq box11982_11_gram38_checked box11982_11_gram39_checked

private theorem box11982_11_gram40_run : box11982_11_gram36_right.bind (run row11982Orientation.signs 0 0x0) = box11982_11_gram36_right :=
  run_from_zero row11982Orientation.signs 0 box11982_11_gram36_right

private def box11982_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram36_right 0 0 3 5 (-114872468477075) false).map Grid.toRows)
private def box11982_11_gram40_left : Option (Grid 12) := box11982_11_gram40_leftRows.map Grid.ofRows
private theorem box11982_11_gram40_left_eq : splitChild? row11982Orientation.signs box11982_11_gram36_right 0 0 3 5 (-114872468477075) false = box11982_11_gram40_left := by decide +kernel

private def box11982_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_11_gram36_right 0 0 3 5 (-114872468477075) true).map Grid.toRows)
private def box11982_11_gram40_right : Option (Grid 12) := box11982_11_gram40_rightRows.map Grid.ofRows
private theorem box11982_11_gram40_right_eq : splitChild? row11982Orientation.signs box11982_11_gram36_right 0 0 3 5 (-114872468477075) true = box11982_11_gram40_right := by decide +kernel

private def box11982_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram40_left.bind (run row11982Orientation.signs 17 0x21979286728591a4a18371838273a953978682769385a875a3758175875321505130))).map Grid.toRows)
private def box11982_11_gram41_run0 : Option (Grid 12) := box11982_11_gram41_run0Rows.map Grid.ofRows
private theorem box11982_11_gram41_run0_eq : (box11982_11_gram40_left.bind (run row11982Orientation.signs 17 0x21979286728591a4a18371838273a953978682769385a875a3758175875321505130)) = box11982_11_gram41_run0 := by decide +kernel

private theorem box11982_11_gram41_run : box11982_11_gram40_left.bind (run row11982Orientation.signs 17 0x21979286728591a4a18371838273a953978682769385a875a3758175875321505130) = box11982_11_gram41_run0 :=
  box11982_11_gram41_run0_eq

def box11982_11_gram41 : Tree 12 := .close 17 0x21979286728591a4a18371838273a953978682769385a875a3758175875321505130
private theorem box11982_11_gram41_checked : box11982_11_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box11982_11_gram41_run (by decide +kernel)

private def box11982_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a953917281709786a875a37593759365657387537053))).map Grid.toRows)
private def box11982_11_gram42_run0 : Option (Grid 12) := box11982_11_gram42_run0Rows.map Grid.ofRows
private theorem box11982_11_gram42_run0_eq : (box11982_11_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a953917281709786a875a37593759365657387537053)) = box11982_11_gram42_run0 := by decide +kernel

private theorem box11982_11_gram42_run : box11982_11_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a953917281709786a875a37593759365657387537053) = box11982_11_gram42_run0 :=
  box11982_11_gram42_run0_eq

def box11982_11_gram42 : Tree 12 := .close 13 0xa194a183a953917281709786a875a37593759365657387537053
private theorem box11982_11_gram42_checked : box11982_11_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram42_run (by decide +kernel)

def box11982_11_gram40 : Tree 12 := .split 0 0x0 3 5 (-114872468477075) box11982_11_gram41 box11982_11_gram42
private theorem box11982_11_gram40_checked : box11982_11_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram40_run box11982_11_gram40_left_eq box11982_11_gram40_right_eq box11982_11_gram41_checked box11982_11_gram42_checked

def box11982_11_gram36 : Tree 12 := .split 0 0x0 0 5 (84224000337189) box11982_11_gram37 box11982_11_gram40
private theorem box11982_11_gram36_checked : box11982_11_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram36_run box11982_11_gram36_left_eq box11982_11_gram36_right_eq box11982_11_gram37_checked box11982_11_gram40_checked

private def box11982_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram35_right.bind (run row11982Orientation.signs 8 0x73866395768593759365658365738753))).map Grid.toRows)
private def box11982_11_gram43_run0 : Option (Grid 12) := box11982_11_gram43_run0Rows.map Grid.ofRows
private theorem box11982_11_gram43_run0_eq : (box11982_11_gram35_right.bind (run row11982Orientation.signs 8 0x73866395768593759365658365738753)) = box11982_11_gram43_run0 := by decide +kernel

private theorem box11982_11_gram43_run : box11982_11_gram35_right.bind (run row11982Orientation.signs 8 0x73866395768593759365658365738753) = box11982_11_gram43_run0 :=
  box11982_11_gram43_run0_eq

def box11982_11_gram43 : Tree 12 := .close 8 0x73866395768593759365658365738753
private theorem box11982_11_gram43_checked : box11982_11_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram43_run (by decide +kernel)

def box11982_11_gram35 : Tree 12 := .split 0 0x0 3 5 (-96202739368148) box11982_11_gram36 box11982_11_gram43
private theorem box11982_11_gram35_checked : box11982_11_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram35_run box11982_11_gram35_left_eq box11982_11_gram35_right_eq box11982_11_gram36_checked box11982_11_gram43_checked

def box11982_11_gram27 : Tree 12 := .split 4 0x92b6968793758753 0 5 (64647990359825) box11982_11_gram28 box11982_11_gram35
private theorem box11982_11_gram27_checked : box11982_11_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_11_gram27_run box11982_11_gram27_left_eq box11982_11_gram27_right_eq box11982_11_gram28_checked box11982_11_gram35_checked

def box11982_11_gram1 : Tree 12 := .split 0 0x0 3 5 (-133542197586001) box11982_11_gram2 box11982_11_gram27
private theorem box11982_11_gram1_checked : box11982_11_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_11_gram1_run box11982_11_gram1_left_eq box11982_11_gram1_right_eq box11982_11_gram2_checked box11982_11_gram27_checked

private def box11982_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram0_right.bind (run row11982Orientation.signs 32 0x6198619791a4a18371839780968091708170617097107095a9759031978093809170908670959172905250329780968792b65376907696b597859085a8759375907570626052658087505320))).map Grid.toRows)
private def box11982_11_gram44_run0 : Option (Grid 12) := box11982_11_gram44_run0Rows.map Grid.ofRows
private theorem box11982_11_gram44_run0_eq : (box11982_11_gram0_right.bind (run row11982Orientation.signs 32 0x6198619791a4a18371839780968091708170617097107095a9759031978093809170908670959172905250329780968792b65376907696b597859085a8759375907570626052658087505320)) = box11982_11_gram44_run0 := by decide +kernel

private def box11982_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_11_gram44_run0.bind (run row11982Orientation.signs 6 0x6198619791a4a18371839780))).map Grid.toRows)
private def box11982_11_gram44_run32 : Option (Grid 12) := box11982_11_gram44_run32Rows.map Grid.ofRows
private theorem box11982_11_gram44_run32_eq : (box11982_11_gram44_run0.bind (run row11982Orientation.signs 6 0x6198619791a4a18371839780)) = box11982_11_gram44_run32 := by decide +kernel

private theorem box11982_11_gram44_run : box11982_11_gram0_right.bind (run row11982Orientation.signs 38 0x6198619791a4a18371839780968091708170617097107095a9759031978093809170908670959172905250329780968792b65376907696b597859085a8759375907570626052658087505320) = box11982_11_gram44_run32 :=
  run_from_eq row11982Orientation.signs 32 6 0x6198619791a4a18371839780968091708170617097107095a9759031978093809170908670959172905250329780968792b65376907696b597859085a8759375907570626052658087505320 box11982_11_gram44_run0_eq (box11982_11_gram44_run32_eq)

def box11982_11_gram44 : Tree 12 := .close 38 0x6198619791a4a18371839780968091708170617097107095a9759031978093809170908670959172905250329780968792b65376907696b597859085a8759375907570626052658087505320
private theorem box11982_11_gram44_checked : box11982_11_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_11_gram44_run (by decide +kernel)

def box11982_11_gram0 : Tree 12 := .split 23 0x703260325032213053b7b376b276327692b5b2637063b372607276323276b2637063b37276328763b26332706130 0 5 (103800010314553) box11982_11_gram1 box11982_11_gram44
private theorem box11982_11_gram0_checked : box11982_11_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_11_start = true :=
  Tree.checkToFrom_split_eq box11982_11_gram0_run box11982_11_gram0_left_eq box11982_11_gram0_right_eq box11982_11_gram1_checked box11982_11_gram44_checked

def box11982_11 : CoherenceTree 12 := .box box11982_11_gram0

theorem box11982_11_checked : box11982_11.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11982_11_gram0)
    box11982_11_start_eq box11982_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
