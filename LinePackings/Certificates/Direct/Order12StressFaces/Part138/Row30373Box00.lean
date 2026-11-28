module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30373_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30373_0_start : Option (Grid 12) := box30373_0_startRows.map Grid.ofRows
private theorem box30373_0_start_eq : (some (angleStart row30373Pattern row30373Cuts (203787883138514, 204157319045446))) = box30373_0_start := by decide +kernel

private def box30373_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_start.bind (run row30373Orientation.signs 3 0x95739273a072))).map Grid.toRows)
private def box30373_0_gram0_run0 : Option (Grid 12) := box30373_0_gram0_run0Rows.map Grid.ofRows
private theorem box30373_0_gram0_run0_eq : (box30373_0_start.bind (run row30373Orientation.signs 3 0x95739273a072)) = box30373_0_gram0_run0 := by decide +kernel

private theorem box30373_0_gram0_run : box30373_0_start.bind (run row30373Orientation.signs 3 0x95739273a072) = box30373_0_gram0_run0 :=
  box30373_0_gram0_run0_eq

private def box30373_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram0_run0 0 0 0 5 (105169751532480) false).map Grid.toRows)
private def box30373_0_gram0_left : Option (Grid 12) := box30373_0_gram0_leftRows.map Grid.ofRows
private theorem box30373_0_gram0_left_eq : splitChild? row30373Orientation.signs box30373_0_gram0_run0 0 0 0 5 (105169751532480) false = box30373_0_gram0_left := by decide +kernel

private def box30373_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram0_run0 0 0 0 5 (105169751532480) true).map Grid.toRows)
private def box30373_0_gram0_right : Option (Grid 12) := box30373_0_gram0_rightRows.map Grid.ofRows
private theorem box30373_0_gram0_right_eq : splitChild? row30373Orientation.signs box30373_0_gram0_run0 0 0 0 5 (105169751532480) true = box30373_0_gram0_right := by decide +kernel

private def box30373_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram0_left.bind (run row30373Orientation.signs 1 0x7085))).map Grid.toRows)
private def box30373_0_gram1_run0 : Option (Grid 12) := box30373_0_gram1_run0Rows.map Grid.ofRows
private theorem box30373_0_gram1_run0_eq : (box30373_0_gram0_left.bind (run row30373Orientation.signs 1 0x7085)) = box30373_0_gram1_run0 := by decide +kernel

private theorem box30373_0_gram1_run : box30373_0_gram0_left.bind (run row30373Orientation.signs 1 0x7085) = box30373_0_gram1_run0 :=
  box30373_0_gram1_run0_eq

private def box30373_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram1_run0 0 0 0 9 (114731591485932) false).map Grid.toRows)
private def box30373_0_gram1_left : Option (Grid 12) := box30373_0_gram1_leftRows.map Grid.ofRows
private theorem box30373_0_gram1_left_eq : splitChild? row30373Orientation.signs box30373_0_gram1_run0 0 0 0 9 (114731591485932) false = box30373_0_gram1_left := by decide +kernel

private def box30373_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram1_run0 0 0 0 9 (114731591485932) true).map Grid.toRows)
private def box30373_0_gram1_right : Option (Grid 12) := box30373_0_gram1_rightRows.map Grid.ofRows
private theorem box30373_0_gram1_right_eq : splitChild? row30373Orientation.signs box30373_0_gram1_run0 0 0 0 9 (114731591485932) true = box30373_0_gram1_right := by decide +kernel

private def box30373_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram1_left.bind (run row30373Orientation.signs 3 0x923032707093))).map Grid.toRows)
private def box30373_0_gram2_run0 : Option (Grid 12) := box30373_0_gram2_run0Rows.map Grid.ofRows
private theorem box30373_0_gram2_run0_eq : (box30373_0_gram1_left.bind (run row30373Orientation.signs 3 0x923032707093)) = box30373_0_gram2_run0 := by decide +kernel

private theorem box30373_0_gram2_run : box30373_0_gram1_left.bind (run row30373Orientation.signs 3 0x923032707093) = box30373_0_gram2_run0 :=
  box30373_0_gram2_run0_eq

private def box30373_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram2_run0 0 0 0 5 (59389814803195) false).map Grid.toRows)
private def box30373_0_gram2_left : Option (Grid 12) := box30373_0_gram2_leftRows.map Grid.ofRows
private theorem box30373_0_gram2_left_eq : splitChild? row30373Orientation.signs box30373_0_gram2_run0 0 0 0 5 (59389814803195) false = box30373_0_gram2_left := by decide +kernel

private def box30373_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram2_run0 0 0 0 5 (59389814803195) true).map Grid.toRows)
private def box30373_0_gram2_right : Option (Grid 12) := box30373_0_gram2_rightRows.map Grid.ofRows
private theorem box30373_0_gram2_right_eq : splitChild? row30373Orientation.signs box30373_0_gram2_run0 0 0 0 5 (59389814803195) true = box30373_0_gram2_right := by decide +kernel

private def box30373_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram2_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_0_gram3_run0 : Option (Grid 12) := box30373_0_gram3_run0Rows.map Grid.ofRows
private theorem box30373_0_gram3_run0_eq : (box30373_0_gram2_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_0_gram3_run0 := by decide +kernel

private theorem box30373_0_gram3_run : box30373_0_gram2_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_0_gram3_run0 :=
  box30373_0_gram3_run0_eq

def box30373_0_gram3 : Tree 12 := .close 2 0x72307053
private theorem box30373_0_gram3_checked : box30373_0_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30373_0_gram3_run (by decide +kernel)

private def box30373_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram2_right.bind (run row30373Orientation.signs 32 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6a1947492a972a372ba62425140515490ba80b58040a890b7a2b6ba72a072ba62b06284a1a081a2b660b5a19465b2ba72a9729172b0629532b58092b7a2b660b565b2b062ba80b5807180b297b0978073a0726072b06270329230b29772858253607232509230321092b7b2973187728582533280718031208210807370532150))).map Grid.toRows)
private def box30373_0_gram4_run0 : Option (Grid 12) := box30373_0_gram4_run0Rows.map Grid.ofRows
private theorem box30373_0_gram4_run0_eq : (box30373_0_gram2_right.bind (run row30373Orientation.signs 32 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6a1947492a972a372ba62425140515490ba80b58040a890b7a2b6ba72a072ba62b06284a1a081a2b660b5a19465b2ba72a9729172b0629532b58092b7a2b660b565b2b062ba80b5807180b297b0978073a0726072b06270329230b29772858253607232509230321092b7b2973187728582533280718031208210807370532150)) = box30373_0_gram4_run0 := by decide +kernel

private def box30373_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram4_run0.bind (run row30373Orientation.signs 32 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6a1947492a972a372ba62425140515490ba80b58040a890b7a2b6ba72a072ba62b06284a1a081a2b660b5a19465b2ba72a9729172b0629532b58092b7a2b660b5))).map Grid.toRows)
private def box30373_0_gram4_run32 : Option (Grid 12) := box30373_0_gram4_run32Rows.map Grid.ofRows
private theorem box30373_0_gram4_run32_eq : (box30373_0_gram4_run0.bind (run row30373Orientation.signs 32 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6a1947492a972a372ba62425140515490ba80b58040a890b7a2b6ba72a072ba62b06284a1a081a2b660b5a19465b2ba72a9729172b0629532b58092b7a2b660b5)) = box30373_0_gram4_run32 := by decide +kernel

private def box30373_0_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram4_run32.bind (run row30373Orientation.signs 16 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6))).map Grid.toRows)
private def box30373_0_gram4_run64 : Option (Grid 12) := box30373_0_gram4_run64Rows.map Grid.ofRows
private theorem box30373_0_gram4_run64_eq : (box30373_0_gram4_run32.bind (run row30373Orientation.signs 16 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6)) = box30373_0_gram4_run64 := by decide +kernel

private theorem box30373_0_gram4_run : box30373_0_gram2_right.bind (run row30373Orientation.signs 80 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6a1947492a972a372ba62425140515490ba80b58040a890b7a2b6ba72a072ba62b06284a1a081a2b660b5a19465b2ba72a9729172b0629532b58092b7a2b660b565b2b062ba80b5807180b297b0978073a0726072b06270329230b29772858253607232509230321092b7b2973187728582533280718031208210807370532150) = box30373_0_gram4_run64 :=
  run_from_eq row30373Orientation.signs 32 48 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6a1947492a972a372ba62425140515490ba80b58040a890b7a2b6ba72a072ba62b06284a1a081a2b660b5a19465b2ba72a9729172b0629532b58092b7a2b660b565b2b062ba80b5807180b297b0978073a0726072b06270329230b29772858253607232509230321092b7b2973187728582533280718031208210807370532150 box30373_0_gram4_run0_eq (run_from_eq row30373Orientation.signs 32 16 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6a1947492a972a372ba62425140515490ba80b58040a890b7a2b6ba72a072ba62b06284a1a081a2b660b5a19465b2ba72a9729172b0629532b58092b7a2b660b5 box30373_0_gram4_run32_eq (box30373_0_gram4_run64_eq))

def box30373_0_gram4 : Tree 12 := .close 80 0x974397a274a243a274924392a372a94242515490321031a895b742a721a7a2b6a1947492a972a372ba62425140515490ba80b58040a890b7a2b6ba72a072ba62b06284a1a081a2b660b5a19465b2ba72a9729172b0629532b58092b7a2b660b565b2b062ba80b5807180b297b0978073a0726072b06270329230b29772858253607232509230321092b7b2973187728582533280718031208210807370532150
private theorem box30373_0_gram4_checked : box30373_0_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30373_0_gram4_run (by decide +kernel)

def box30373_0_gram2 : Tree 12 := .split 3 0x923032707093 0 5 (59389814803195) box30373_0_gram3 box30373_0_gram4
private theorem box30373_0_gram2_checked : box30373_0_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30373_0_gram2_run box30373_0_gram2_left_eq box30373_0_gram2_right_eq box30373_0_gram3_checked box30373_0_gram4_checked

private theorem box30373_0_gram5_run : box30373_0_gram1_right.bind (run row30373Orientation.signs 0 0x0) = box30373_0_gram1_right :=
  run_from_zero row30373Orientation.signs 0 box30373_0_gram1_right

private def box30373_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram1_right 0 0 0 5 (59389814803195) false).map Grid.toRows)
private def box30373_0_gram5_left : Option (Grid 12) := box30373_0_gram5_leftRows.map Grid.ofRows
private theorem box30373_0_gram5_left_eq : splitChild? row30373Orientation.signs box30373_0_gram1_right 0 0 0 5 (59389814803195) false = box30373_0_gram5_left := by decide +kernel

private def box30373_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram1_right 0 0 0 5 (59389814803195) true).map Grid.toRows)
private def box30373_0_gram5_right : Option (Grid 12) := box30373_0_gram5_rightRows.map Grid.ofRows
private theorem box30373_0_gram5_right_eq : splitChild? row30373Orientation.signs box30373_0_gram1_right 0 0 0 5 (59389814803195) true = box30373_0_gram5_right := by decide +kernel

private def box30373_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram5_left.bind (run row30373Orientation.signs 4 0x7230705350212150))).map Grid.toRows)
private def box30373_0_gram6_run0 : Option (Grid 12) := box30373_0_gram6_run0Rows.map Grid.ofRows
private theorem box30373_0_gram6_run0_eq : (box30373_0_gram5_left.bind (run row30373Orientation.signs 4 0x7230705350212150)) = box30373_0_gram6_run0 := by decide +kernel

private theorem box30373_0_gram6_run : box30373_0_gram5_left.bind (run row30373Orientation.signs 4 0x7230705350212150) = box30373_0_gram6_run0 :=
  box30373_0_gram6_run0_eq

def box30373_0_gram6 : Tree 12 := .close 4 0x7230705350212150
private theorem box30373_0_gram6_checked : box30373_0_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box30373_0_gram6_run (by decide +kernel)

private def box30373_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram5_right.bind (run row30373Orientation.signs 11 0x31523250913032103187718080737053821070852150))).map Grid.toRows)
private def box30373_0_gram7_run0 : Option (Grid 12) := box30373_0_gram7_run0Rows.map Grid.ofRows
private theorem box30373_0_gram7_run0_eq : (box30373_0_gram5_right.bind (run row30373Orientation.signs 11 0x31523250913032103187718080737053821070852150)) = box30373_0_gram7_run0 := by decide +kernel

private theorem box30373_0_gram7_run : box30373_0_gram5_right.bind (run row30373Orientation.signs 11 0x31523250913032103187718080737053821070852150) = box30373_0_gram7_run0 :=
  box30373_0_gram7_run0_eq

private def box30373_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram7_run0 0 0 0 9 (159444455265689) false).map Grid.toRows)
private def box30373_0_gram7_left : Option (Grid 12) := box30373_0_gram7_leftRows.map Grid.ofRows
private theorem box30373_0_gram7_left_eq : splitChild? row30373Orientation.signs box30373_0_gram7_run0 0 0 0 9 (159444455265689) false = box30373_0_gram7_left := by decide +kernel

private def box30373_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram7_run0 0 0 0 9 (159444455265689) true).map Grid.toRows)
private def box30373_0_gram7_right : Option (Grid 12) := box30373_0_gram7_rightRows.map Grid.ofRows
private theorem box30373_0_gram7_right_eq : splitChild? row30373Orientation.signs box30373_0_gram7_run0 0 0 0 9 (159444455265689) true = box30373_0_gram7_right := by decide +kernel

private def box30373_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram7_left.bind (run row30373Orientation.signs 8 0x9810b1809180b097b093985395309230))).map Grid.toRows)
private def box30373_0_gram8_run0 : Option (Grid 12) := box30373_0_gram8_run0Rows.map Grid.ofRows
private theorem box30373_0_gram8_run0_eq : (box30373_0_gram7_left.bind (run row30373Orientation.signs 8 0x9810b1809180b097b093985395309230)) = box30373_0_gram8_run0 := by decide +kernel

private theorem box30373_0_gram8_run : box30373_0_gram7_left.bind (run row30373Orientation.signs 8 0x9810b1809180b097b093985395309230) = box30373_0_gram8_run0 :=
  box30373_0_gram8_run0_eq

private def box30373_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram8_run0 0 0 0 5 (82279783167837) false).map Grid.toRows)
private def box30373_0_gram8_left : Option (Grid 12) := box30373_0_gram8_leftRows.map Grid.ofRows
private theorem box30373_0_gram8_left_eq : splitChild? row30373Orientation.signs box30373_0_gram8_run0 0 0 0 5 (82279783167837) false = box30373_0_gram8_left := by decide +kernel

private def box30373_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram8_run0 0 0 0 5 (82279783167837) true).map Grid.toRows)
private def box30373_0_gram8_right : Option (Grid 12) := box30373_0_gram8_rightRows.map Grid.ofRows
private theorem box30373_0_gram8_right_eq : splitChild? row30373Orientation.signs box30373_0_gram8_run0 0 0 0 5 (82279783167837) true = box30373_0_gram8_right := by decide +kernel

private def box30373_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram8_left.bind (run row30373Orientation.signs 5 0x72307285825370533250))).map Grid.toRows)
private def box30373_0_gram9_run0 : Option (Grid 12) := box30373_0_gram9_run0Rows.map Grid.ofRows
private theorem box30373_0_gram9_run0_eq : (box30373_0_gram8_left.bind (run row30373Orientation.signs 5 0x72307285825370533250)) = box30373_0_gram9_run0 := by decide +kernel

private theorem box30373_0_gram9_run : box30373_0_gram8_left.bind (run row30373Orientation.signs 5 0x72307285825370533250) = box30373_0_gram9_run0 :=
  box30373_0_gram9_run0_eq

def box30373_0_gram9 : Tree 12 := .close 5 0x72307285825370533250
private theorem box30373_0_gram9_checked : box30373_0_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box30373_0_gram9_run (by decide +kernel)

private def box30373_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram8_right.bind (run row30373Orientation.signs 32 0xa972a9429732425154209210321092b742a7b297a2b6728597839853925382539053749295324091ba81425195415490b180815091302130312095109210321092b7b297b197b097a194978380739853925371537053403191503150215095309510))).map Grid.toRows)
private def box30373_0_gram10_run0 : Option (Grid 12) := box30373_0_gram10_run0Rows.map Grid.ofRows
private theorem box30373_0_gram10_run0_eq : (box30373_0_gram8_right.bind (run row30373Orientation.signs 32 0xa972a9429732425154209210321092b742a7b297a2b6728597839853925382539053749295324091ba81425195415490b180815091302130312095109210321092b7b297b197b097a194978380739853925371537053403191503150215095309510)) = box30373_0_gram10_run0 := by decide +kernel

private def box30373_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram10_run0.bind (run row30373Orientation.signs 17 0xa972a9429732425154209210321092b742a7b297a2b6728597839853925382539053))).map Grid.toRows)
private def box30373_0_gram10_run32 : Option (Grid 12) := box30373_0_gram10_run32Rows.map Grid.ofRows
private theorem box30373_0_gram10_run32_eq : (box30373_0_gram10_run0.bind (run row30373Orientation.signs 17 0xa972a9429732425154209210321092b742a7b297a2b6728597839853925382539053)) = box30373_0_gram10_run32 := by decide +kernel

private theorem box30373_0_gram10_run : box30373_0_gram8_right.bind (run row30373Orientation.signs 49 0xa972a9429732425154209210321092b742a7b297a2b6728597839853925382539053749295324091ba81425195415490b180815091302130312095109210321092b7b297b197b097a194978380739853925371537053403191503150215095309510) = box30373_0_gram10_run32 :=
  run_from_eq row30373Orientation.signs 32 17 0xa972a9429732425154209210321092b742a7b297a2b6728597839853925382539053749295324091ba81425195415490b180815091302130312095109210321092b7b297b197b097a194978380739853925371537053403191503150215095309510 box30373_0_gram10_run0_eq (box30373_0_gram10_run32_eq)

def box30373_0_gram10 : Tree 12 := .close 49 0xa972a9429732425154209210321092b742a7b297a2b6728597839853925382539053749295324091ba81425195415490b180815091302130312095109210321092b7b297b197b097a194978380739853925371537053403191503150215095309510
private theorem box30373_0_gram10_checked : box30373_0_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box30373_0_gram10_run (by decide +kernel)

def box30373_0_gram8 : Tree 12 := .split 8 0x9810b1809180b097b093985395309230 0 5 (82279783167837) box30373_0_gram9 box30373_0_gram10
private theorem box30373_0_gram8_checked : box30373_0_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box30373_0_gram8_run box30373_0_gram8_left_eq box30373_0_gram8_right_eq box30373_0_gram9_checked box30373_0_gram10_checked

private def box30373_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram7_right.bind (run row30373Orientation.signs 7 0x5031319031505093905395309510))).map Grid.toRows)
private def box30373_0_gram11_run0 : Option (Grid 12) := box30373_0_gram11_run0Rows.map Grid.ofRows
private theorem box30373_0_gram11_run0_eq : (box30373_0_gram7_right.bind (run row30373Orientation.signs 7 0x5031319031505093905395309510)) = box30373_0_gram11_run0 := by decide +kernel

private theorem box30373_0_gram11_run : box30373_0_gram7_right.bind (run row30373Orientation.signs 7 0x5031319031505093905395309510) = box30373_0_gram11_run0 :=
  box30373_0_gram11_run0_eq

def box30373_0_gram11 : Tree 12 := .close 7 0x5031319031505093905395309510
private theorem box30373_0_gram11_checked : box30373_0_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box30373_0_gram11_run (by decide +kernel)

def box30373_0_gram7 : Tree 12 := .split 11 0x31523250913032103187718080737053821070852150 0 9 (159444455265689) box30373_0_gram8 box30373_0_gram11
private theorem box30373_0_gram7_checked : box30373_0_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box30373_0_gram7_run box30373_0_gram7_left_eq box30373_0_gram7_right_eq box30373_0_gram8_checked box30373_0_gram11_checked

def box30373_0_gram5 : Tree 12 := .split 0 0x0 0 5 (59389814803195) box30373_0_gram6 box30373_0_gram7
private theorem box30373_0_gram5_checked : box30373_0_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_0_gram5_run box30373_0_gram5_left_eq box30373_0_gram5_right_eq box30373_0_gram6_checked box30373_0_gram7_checked

def box30373_0_gram1 : Tree 12 := .split 1 0x7085 0 9 (114731591485932) box30373_0_gram2 box30373_0_gram5
private theorem box30373_0_gram1_checked : box30373_0_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_0_gram1_run box30373_0_gram1_left_eq box30373_0_gram1_right_eq box30373_0_gram2_checked box30373_0_gram5_checked

private def box30373_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram0_right.bind (run row30373Orientation.signs 5 0x92303270905370536052))).map Grid.toRows)
private def box30373_0_gram12_run0 : Option (Grid 12) := box30373_0_gram12_run0Rows.map Grid.ofRows
private theorem box30373_0_gram12_run0_eq : (box30373_0_gram0_right.bind (run row30373Orientation.signs 5 0x92303270905370536052)) = box30373_0_gram12_run0 := by decide +kernel

private theorem box30373_0_gram12_run : box30373_0_gram0_right.bind (run row30373Orientation.signs 5 0x92303270905370536052) = box30373_0_gram12_run0 :=
  box30373_0_gram12_run0_eq

private def box30373_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram12_run0 0 0 0 9 (140843089745365) false).map Grid.toRows)
private def box30373_0_gram12_left : Option (Grid 12) := box30373_0_gram12_leftRows.map Grid.ofRows
private theorem box30373_0_gram12_left_eq : splitChild? row30373Orientation.signs box30373_0_gram12_run0 0 0 0 9 (140843089745365) false = box30373_0_gram12_left := by decide +kernel

private def box30373_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram12_run0 0 0 0 9 (140843089745365) true).map Grid.toRows)
private def box30373_0_gram12_right : Option (Grid 12) := box30373_0_gram12_rightRows.map Grid.ofRows
private theorem box30373_0_gram12_right_eq : splitChild? row30373Orientation.signs box30373_0_gram12_run0 0 0 0 9 (140843089745365) true = box30373_0_gram12_right := by decide +kernel

private def box30373_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram12_left.bind (run row30373Orientation.signs 19 0xa0818073b072a0729152b052b580987032702150953092b7b297b097b0937093509392709230))).map Grid.toRows)
private def box30373_0_gram13_run0 : Option (Grid 12) := box30373_0_gram13_run0Rows.map Grid.ofRows
private theorem box30373_0_gram13_run0_eq : (box30373_0_gram12_left.bind (run row30373Orientation.signs 19 0xa0818073b072a0729152b052b580987032702150953092b7b297b097b0937093509392709230)) = box30373_0_gram13_run0 := by decide +kernel

private theorem box30373_0_gram13_run : box30373_0_gram12_left.bind (run row30373Orientation.signs 19 0xa0818073b072a0729152b052b580987032702150953092b7b297b097b0937093509392709230) = box30373_0_gram13_run0 :=
  box30373_0_gram13_run0_eq

private def box30373_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram13_run0 0 0 0 9 (109402400520048) false).map Grid.toRows)
private def box30373_0_gram13_left : Option (Grid 12) := box30373_0_gram13_leftRows.map Grid.ofRows
private theorem box30373_0_gram13_left_eq : splitChild? row30373Orientation.signs box30373_0_gram13_run0 0 0 0 9 (109402400520048) false = box30373_0_gram13_left := by decide +kernel

private def box30373_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram13_run0 0 0 0 9 (109402400520048) true).map Grid.toRows)
private def box30373_0_gram13_right : Option (Grid 12) := box30373_0_gram13_rightRows.map Grid.ofRows
private theorem box30373_0_gram13_right_eq : splitChild? row30373Orientation.signs box30373_0_gram13_run0 0 0 0 9 (109402400520048) true = box30373_0_gram13_right := by decide +kernel

private def box30373_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram13_left.bind (run row30373Orientation.signs 2 0x90529530))).map Grid.toRows)
private def box30373_0_gram14_run0 : Option (Grid 12) := box30373_0_gram14_run0Rows.map Grid.ofRows
private theorem box30373_0_gram14_run0_eq : (box30373_0_gram13_left.bind (run row30373Orientation.signs 2 0x90529530)) = box30373_0_gram14_run0 := by decide +kernel

private theorem box30373_0_gram14_run : box30373_0_gram13_left.bind (run row30373Orientation.signs 2 0x90529530) = box30373_0_gram14_run0 :=
  box30373_0_gram14_run0_eq

def box30373_0_gram14 : Tree 12 := .close 2 0x90529530
private theorem box30373_0_gram14_checked : box30373_0_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_0_gram14_run (by decide +kernel)

private def box30373_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram13_right.bind (run row30373Orientation.signs 32 0x715371a231a2a3723152a18071802150a2b67285a1948093509398538253a972a0723290ba8095109210a2b6b072a072a081ba809520912092b7b297a2b67285a194809398538253a0813290ba809120951092108210a19480939150))).map Grid.toRows)
private def box30373_0_gram15_run0 : Option (Grid 12) := box30373_0_gram15_run0Rows.map Grid.ofRows
private theorem box30373_0_gram15_run0_eq : (box30373_0_gram13_right.bind (run row30373Orientation.signs 32 0x715371a231a2a3723152a18071802150a2b67285a1948093509398538253a972a0723290ba8095109210a2b6b072a072a081ba809520912092b7b297a2b67285a194809398538253a0813290ba809120951092108210a19480939150)) = box30373_0_gram15_run0 := by decide +kernel

private def box30373_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram15_run0.bind (run row30373Orientation.signs 14 0x715371a231a2a3723152a18071802150a2b67285a194809350939853))).map Grid.toRows)
private def box30373_0_gram15_run32 : Option (Grid 12) := box30373_0_gram15_run32Rows.map Grid.ofRows
private theorem box30373_0_gram15_run32_eq : (box30373_0_gram15_run0.bind (run row30373Orientation.signs 14 0x715371a231a2a3723152a18071802150a2b67285a194809350939853)) = box30373_0_gram15_run32 := by decide +kernel

private theorem box30373_0_gram15_run : box30373_0_gram13_right.bind (run row30373Orientation.signs 46 0x715371a231a2a3723152a18071802150a2b67285a1948093509398538253a972a0723290ba8095109210a2b6b072a072a081ba809520912092b7b297a2b67285a194809398538253a0813290ba809120951092108210a19480939150) = box30373_0_gram15_run32 :=
  run_from_eq row30373Orientation.signs 32 14 0x715371a231a2a3723152a18071802150a2b67285a1948093509398538253a972a0723290ba8095109210a2b6b072a072a081ba809520912092b7b297a2b67285a194809398538253a0813290ba809120951092108210a19480939150 box30373_0_gram15_run0_eq (box30373_0_gram15_run32_eq)

def box30373_0_gram15 : Tree 12 := .close 46 0x715371a231a2a3723152a18071802150a2b67285a1948093509398538253a972a0723290ba8095109210a2b6b072a072a081ba809520912092b7b297a2b67285a194809398538253a0813290ba809120951092108210a19480939150
private theorem box30373_0_gram15_checked : box30373_0_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box30373_0_gram15_run (by decide +kernel)

def box30373_0_gram13 : Tree 12 := .split 19 0xa0818073b072a0729152b052b580987032702150953092b7b297b097b0937093509392709230 0 9 (109402400520048) box30373_0_gram14 box30373_0_gram15
private theorem box30373_0_gram13_checked : box30373_0_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box30373_0_gram13_run box30373_0_gram13_left_eq box30373_0_gram13_right_eq box30373_0_gram14_checked box30373_0_gram15_checked

private theorem box30373_0_gram16_run : box30373_0_gram12_right.bind (run row30373Orientation.signs 0 0x0) = box30373_0_gram12_right :=
  run_from_zero row30373Orientation.signs 0 box30373_0_gram12_right

private def box30373_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram12_right 0 0 0 5 (147567321363236) false).map Grid.toRows)
private def box30373_0_gram16_left : Option (Grid 12) := box30373_0_gram16_leftRows.map Grid.ofRows
private theorem box30373_0_gram16_left_eq : splitChild? row30373Orientation.signs box30373_0_gram12_right 0 0 0 5 (147567321363236) false = box30373_0_gram16_left := by decide +kernel

private def box30373_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram12_right 0 0 0 5 (147567321363236) true).map Grid.toRows)
private def box30373_0_gram16_right : Option (Grid 12) := box30373_0_gram16_rightRows.map Grid.ofRows
private theorem box30373_0_gram16_right_eq : splitChild? row30373Orientation.signs box30373_0_gram12_right 0 0 0 5 (147567321363236) true = box30373_0_gram16_right := by decide +kernel

private def box30373_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram16_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_0_gram17_run0 : Option (Grid 12) := box30373_0_gram17_run0Rows.map Grid.ofRows
private theorem box30373_0_gram17_run0_eq : (box30373_0_gram16_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_0_gram17_run0 := by decide +kernel

private theorem box30373_0_gram17_run : box30373_0_gram16_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_0_gram17_run0 :=
  box30373_0_gram17_run0_eq

private def box30373_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram17_run0 0 0 0 9 (172500204395405) false).map Grid.toRows)
private def box30373_0_gram17_left : Option (Grid 12) := box30373_0_gram17_leftRows.map Grid.ofRows
private theorem box30373_0_gram17_left_eq : splitChild? row30373Orientation.signs box30373_0_gram17_run0 0 0 0 9 (172500204395405) false = box30373_0_gram17_left := by decide +kernel

private def box30373_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram17_run0 0 0 0 9 (172500204395405) true).map Grid.toRows)
private def box30373_0_gram17_right : Option (Grid 12) := box30373_0_gram17_rightRows.map Grid.ofRows
private theorem box30373_0_gram17_right_eq : splitChild? row30373Orientation.signs box30373_0_gram17_run0 0 0 0 9 (172500204395405) true = box30373_0_gram17_right := by decide +kernel

private def box30373_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram17_left.bind (run row30373Orientation.signs 6 0x913031809270821080939870))).map Grid.toRows)
private def box30373_0_gram18_run0 : Option (Grid 12) := box30373_0_gram18_run0Rows.map Grid.ofRows
private theorem box30373_0_gram18_run0_eq : (box30373_0_gram17_left.bind (run row30373Orientation.signs 6 0x913031809270821080939870)) = box30373_0_gram18_run0 := by decide +kernel

private theorem box30373_0_gram18_run : box30373_0_gram17_left.bind (run row30373Orientation.signs 6 0x913031809270821080939870) = box30373_0_gram18_run0 :=
  box30373_0_gram18_run0_eq

private def box30373_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram18_run0 0 0 0 5 (126368536447858) false).map Grid.toRows)
private def box30373_0_gram18_left : Option (Grid 12) := box30373_0_gram18_leftRows.map Grid.ofRows
private theorem box30373_0_gram18_left_eq : splitChild? row30373Orientation.signs box30373_0_gram18_run0 0 0 0 5 (126368536447858) false = box30373_0_gram18_left := by decide +kernel

private def box30373_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram18_run0 0 0 0 5 (126368536447858) true).map Grid.toRows)
private def box30373_0_gram18_right : Option (Grid 12) := box30373_0_gram18_rightRows.map Grid.ofRows
private theorem box30373_0_gram18_right_eq : splitChild? row30373Orientation.signs box30373_0_gram18_run0 0 0 0 5 (126368536447858) true = box30373_0_gram18_right := by decide +kernel

private def box30373_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram18_left.bind (run row30373Orientation.signs 32 0x86b186a1a861a180612061a861a721a7b197a2b660b5a194978398538153715386b276b265b2a972a0723190ba80b780b580b18071808150315095309510921092b7b597b297b097a2b672858093978398538253905370533152a081ba8032509510921092b7b297b097a08732857085a194809397839853925082509150215095309510))).map Grid.toRows)
private def box30373_0_gram19_run0 : Option (Grid 12) := box30373_0_gram19_run0Rows.map Grid.ofRows
private theorem box30373_0_gram19_run0_eq : (box30373_0_gram18_left.bind (run row30373Orientation.signs 32 0x86b186a1a861a180612061a861a721a7b197a2b660b5a194978398538153715386b276b265b2a972a0723190ba80b780b580b18071808150315095309510921092b7b597b297b097a2b672858093978398538253905370533152a081ba8032509510921092b7b297b097a08732857085a194809397839853925082509150215095309510)) = box30373_0_gram19_run0 := by decide +kernel

private def box30373_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram19_run0.bind (run row30373Orientation.signs 32 0x86b186a1a861a180612061a861a721a7b197a2b660b5a194978398538153715386b276b265b2a972a0723190ba80b780b580b18071808150315095309510921092b7b597))).map Grid.toRows)
private def box30373_0_gram19_run32 : Option (Grid 12) := box30373_0_gram19_run32Rows.map Grid.ofRows
private theorem box30373_0_gram19_run32_eq : (box30373_0_gram19_run0.bind (run row30373Orientation.signs 32 0x86b186a1a861a180612061a861a721a7b197a2b660b5a194978398538153715386b276b265b2a972a0723190ba80b780b580b18071808150315095309510921092b7b597)) = box30373_0_gram19_run32 := by decide +kernel

private def box30373_0_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram19_run32.bind (run row30373Orientation.signs 2 0x86b186a1))).map Grid.toRows)
private def box30373_0_gram19_run64 : Option (Grid 12) := box30373_0_gram19_run64Rows.map Grid.ofRows
private theorem box30373_0_gram19_run64_eq : (box30373_0_gram19_run32.bind (run row30373Orientation.signs 2 0x86b186a1)) = box30373_0_gram19_run64 := by decide +kernel

private theorem box30373_0_gram19_run : box30373_0_gram18_left.bind (run row30373Orientation.signs 66 0x86b186a1a861a180612061a861a721a7b197a2b660b5a194978398538153715386b276b265b2a972a0723190ba80b780b580b18071808150315095309510921092b7b597b297b097a2b672858093978398538253905370533152a081ba8032509510921092b7b297b097a08732857085a194809397839853925082509150215095309510) = box30373_0_gram19_run64 :=
  run_from_eq row30373Orientation.signs 32 34 0x86b186a1a861a180612061a861a721a7b197a2b660b5a194978398538153715386b276b265b2a972a0723190ba80b780b580b18071808150315095309510921092b7b597b297b097a2b672858093978398538253905370533152a081ba8032509510921092b7b297b097a08732857085a194809397839853925082509150215095309510 box30373_0_gram19_run0_eq (run_from_eq row30373Orientation.signs 32 2 0x86b186a1a861a180612061a861a721a7b197a2b660b5a194978398538153715386b276b265b2a972a0723190ba80b780b580b18071808150315095309510921092b7b597 box30373_0_gram19_run32_eq (box30373_0_gram19_run64_eq))

def box30373_0_gram19 : Tree 12 := .close 66 0x86b186a1a861a180612061a861a721a7b197a2b660b5a194978398538153715386b276b265b2a972a0723190ba80b780b580b18071808150315095309510921092b7b597b297b097a2b672858093978398538253905370533152a081ba8032509510921092b7b297b097a08732857085a194809397839853925082509150215095309510
private theorem box30373_0_gram19_checked : box30373_0_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box30373_0_gram19_run (by decide +kernel)

private def box30373_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram18_right.bind (run row30373Orientation.signs 28 0x21a7219591a4a194a182a972a2b6ba8092b7b2977285b072a08171808250712092108210b297b097a1947093978398537053915021509510))).map Grid.toRows)
private def box30373_0_gram20_run0 : Option (Grid 12) := box30373_0_gram20_run0Rows.map Grid.ofRows
private theorem box30373_0_gram20_run0_eq : (box30373_0_gram18_right.bind (run row30373Orientation.signs 28 0x21a7219591a4a194a182a972a2b6ba8092b7b2977285b072a08171808250712092108210b297b097a1947093978398537053915021509510)) = box30373_0_gram20_run0 := by decide +kernel

private theorem box30373_0_gram20_run : box30373_0_gram18_right.bind (run row30373Orientation.signs 28 0x21a7219591a4a194a182a972a2b6ba8092b7b2977285b072a08171808250712092108210b297b097a1947093978398537053915021509510) = box30373_0_gram20_run0 :=
  box30373_0_gram20_run0_eq

def box30373_0_gram20 : Tree 12 := .close 28 0x21a7219591a4a194a182a972a2b6ba8092b7b2977285b072a08171808250712092108210b297b097a1947093978398537053915021509510
private theorem box30373_0_gram20_checked : box30373_0_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box30373_0_gram20_run (by decide +kernel)

def box30373_0_gram18 : Tree 12 := .split 6 0x913031809270821080939870 0 5 (126368536447858) box30373_0_gram19 box30373_0_gram20
private theorem box30373_0_gram18_checked : box30373_0_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box30373_0_gram18_run box30373_0_gram18_left_eq box30373_0_gram18_right_eq box30373_0_gram19_checked box30373_0_gram20_checked

private def box30373_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram17_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_0_gram21_run0 : Option (Grid 12) := box30373_0_gram21_run0Rows.map Grid.ofRows
private theorem box30373_0_gram21_run0_eq : (box30373_0_gram17_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_0_gram21_run0 := by decide +kernel

private theorem box30373_0_gram21_run : box30373_0_gram17_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_0_gram21_run0 :=
  box30373_0_gram21_run0_eq

private def box30373_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram21_run0 0 0 0 5 (126368536447858) false).map Grid.toRows)
private def box30373_0_gram21_left : Option (Grid 12) := box30373_0_gram21_leftRows.map Grid.ofRows
private theorem box30373_0_gram21_left_eq : splitChild? row30373Orientation.signs box30373_0_gram21_run0 0 0 0 5 (126368536447858) false = box30373_0_gram21_left := by decide +kernel

private def box30373_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram21_run0 0 0 0 5 (126368536447858) true).map Grid.toRows)
private def box30373_0_gram21_right : Option (Grid 12) := box30373_0_gram21_rightRows.map Grid.ofRows
private theorem box30373_0_gram21_right_eq : splitChild? row30373Orientation.signs box30373_0_gram21_run0 0 0 0 5 (126368536447858) true = box30373_0_gram21_right := by decide +kernel

private def box30373_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram21_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510))).map Grid.toRows)
private def box30373_0_gram22_run0 : Option (Grid 12) := box30373_0_gram22_run0Rows.map Grid.ofRows
private theorem box30373_0_gram22_run0_eq : (box30373_0_gram21_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510)) = box30373_0_gram22_run0 := by decide +kernel

private theorem box30373_0_gram22_run : box30373_0_gram21_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510) = box30373_0_gram22_run0 :=
  box30373_0_gram22_run0_eq

def box30373_0_gram22 : Tree 12 := .close 6 0x905191509152925095309510
private theorem box30373_0_gram22_checked : box30373_0_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_0_gram22_run (by decide +kernel)

private def box30373_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram21_right.bind (run row30373Orientation.signs 15 0x9172978398533120951092b7b29795839172987092703270712070532150))).map Grid.toRows)
private def box30373_0_gram23_run0 : Option (Grid 12) := box30373_0_gram23_run0Rows.map Grid.ofRows
private theorem box30373_0_gram23_run0_eq : (box30373_0_gram21_right.bind (run row30373Orientation.signs 15 0x9172978398533120951092b7b29795839172987092703270712070532150)) = box30373_0_gram23_run0 := by decide +kernel

private theorem box30373_0_gram23_run : box30373_0_gram21_right.bind (run row30373Orientation.signs 15 0x9172978398533120951092b7b29795839172987092703270712070532150) = box30373_0_gram23_run0 :=
  box30373_0_gram23_run0_eq

private def box30373_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram23_run0 0 0 0 9 (188328761720425) false).map Grid.toRows)
private def box30373_0_gram23_left : Option (Grid 12) := box30373_0_gram23_leftRows.map Grid.ofRows
private theorem box30373_0_gram23_left_eq : splitChild? row30373Orientation.signs box30373_0_gram23_run0 0 0 0 9 (188328761720425) false = box30373_0_gram23_left := by decide +kernel

private def box30373_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_0_gram23_run0 0 0 0 9 (188328761720425) true).map Grid.toRows)
private def box30373_0_gram23_right : Option (Grid 12) := box30373_0_gram23_rightRows.map Grid.ofRows
private theorem box30373_0_gram23_right_eq : splitChild? row30373Orientation.signs box30373_0_gram23_run0 0 0 0 9 (188328761720425) true = box30373_0_gram23_right := by decide +kernel

private def box30373_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram23_left.bind (run row30373Orientation.signs 32 0xba62a281ba80b097a2b6a194a972a072ba80b780a970b297b097a2b67285a081ba80b780827092108210b297b097a097a1948093709397839853927091509510))).map Grid.toRows)
private def box30373_0_gram24_run0 : Option (Grid 12) := box30373_0_gram24_run0Rows.map Grid.ofRows
private theorem box30373_0_gram24_run0_eq : (box30373_0_gram23_left.bind (run row30373Orientation.signs 32 0xba62a281ba80b097a2b6a194a972a072ba80b780a970b297b097a2b67285a081ba80b780827092108210b297b097a097a1948093709397839853927091509510)) = box30373_0_gram24_run0 := by decide +kernel

private theorem box30373_0_gram24_run : box30373_0_gram23_left.bind (run row30373Orientation.signs 32 0xba62a281ba80b097a2b6a194a972a072ba80b780a970b297b097a2b67285a081ba80b780827092108210b297b097a097a1948093709397839853927091509510) = box30373_0_gram24_run0 :=
  box30373_0_gram24_run0_eq

def box30373_0_gram24 : Tree 12 := .close 32 0xba62a281ba80b097a2b6a194a972a072ba80b780a970b297b097a2b67285a081ba80b780827092108210b297b097a097a1948093709397839853927091509510
private theorem box30373_0_gram24_checked : box30373_0_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box30373_0_gram24_run (by decide +kernel)

private def box30373_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram23_right.bind (run row30373Orientation.signs 32 0x21a8a2b6b2a6a194a972ba6282a1a281a941ba80a180b297a2b6a194a972a072ba80b097a2b6a072ba80b78092108210b297b097a097a2b68093709397839853ba80b780915095109210b297b097a09780937093978398539153319092709510))).map Grid.toRows)
private def box30373_0_gram25_run0 : Option (Grid 12) := box30373_0_gram25_run0Rows.map Grid.ofRows
private theorem box30373_0_gram25_run0_eq : (box30373_0_gram23_right.bind (run row30373Orientation.signs 32 0x21a8a2b6b2a6a194a972ba6282a1a281a941ba80a180b297a2b6a194a972a072ba80b097a2b6a072ba80b78092108210b297b097a097a2b68093709397839853ba80b780915095109210b297b097a09780937093978398539153319092709510)) = box30373_0_gram25_run0 := by decide +kernel

private def box30373_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram25_run0.bind (run row30373Orientation.signs 16 0x21a8a2b6b2a6a194a972ba6282a1a281a941ba80a180b297a2b6a194a972a072))).map Grid.toRows)
private def box30373_0_gram25_run32 : Option (Grid 12) := box30373_0_gram25_run32Rows.map Grid.ofRows
private theorem box30373_0_gram25_run32_eq : (box30373_0_gram25_run0.bind (run row30373Orientation.signs 16 0x21a8a2b6b2a6a194a972ba6282a1a281a941ba80a180b297a2b6a194a972a072)) = box30373_0_gram25_run32 := by decide +kernel

private theorem box30373_0_gram25_run : box30373_0_gram23_right.bind (run row30373Orientation.signs 48 0x21a8a2b6b2a6a194a972ba6282a1a281a941ba80a180b297a2b6a194a972a072ba80b097a2b6a072ba80b78092108210b297b097a097a2b68093709397839853ba80b780915095109210b297b097a09780937093978398539153319092709510) = box30373_0_gram25_run32 :=
  run_from_eq row30373Orientation.signs 32 16 0x21a8a2b6b2a6a194a972ba6282a1a281a941ba80a180b297a2b6a194a972a072ba80b097a2b6a072ba80b78092108210b297b097a097a2b68093709397839853ba80b780915095109210b297b097a09780937093978398539153319092709510 box30373_0_gram25_run0_eq (box30373_0_gram25_run32_eq)

def box30373_0_gram25 : Tree 12 := .close 48 0x21a8a2b6b2a6a194a972ba6282a1a281a941ba80a180b297a2b6a194a972a072ba80b097a2b6a072ba80b78092108210b297b097a097a2b68093709397839853ba80b780915095109210b297b097a09780937093978398539153319092709510
private theorem box30373_0_gram25_checked : box30373_0_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box30373_0_gram25_run (by decide +kernel)

def box30373_0_gram23 : Tree 12 := .split 15 0x9172978398533120951092b7b29795839172987092703270712070532150 0 9 (188328761720425) box30373_0_gram24 box30373_0_gram25
private theorem box30373_0_gram23_checked : box30373_0_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box30373_0_gram23_run box30373_0_gram23_left_eq box30373_0_gram23_right_eq box30373_0_gram24_checked box30373_0_gram25_checked

def box30373_0_gram21 : Tree 12 := .split 1 0x9130 0 5 (126368536447858) box30373_0_gram22 box30373_0_gram23
private theorem box30373_0_gram21_checked : box30373_0_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box30373_0_gram21_run box30373_0_gram21_left_eq box30373_0_gram21_right_eq box30373_0_gram22_checked box30373_0_gram23_checked

def box30373_0_gram17 : Tree 12 := .split 1 0x2150 0 9 (172500204395405) box30373_0_gram18 box30373_0_gram21
private theorem box30373_0_gram17_checked : box30373_0_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box30373_0_gram17_run box30373_0_gram17_left_eq box30373_0_gram17_right_eq box30373_0_gram18_checked box30373_0_gram21_checked

private def box30373_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_0_gram16_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_0_gram26_run0 : Option (Grid 12) := box30373_0_gram26_run0Rows.map Grid.ofRows
private theorem box30373_0_gram26_run0_eq : (box30373_0_gram16_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_0_gram26_run0 := by decide +kernel

private theorem box30373_0_gram26_run : box30373_0_gram16_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_0_gram26_run0 :=
  box30373_0_gram26_run0_eq

def box30373_0_gram26 : Tree 12 := .close 1 0x5130
private theorem box30373_0_gram26_checked : box30373_0_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box30373_0_gram26_run (by decide +kernel)

def box30373_0_gram16 : Tree 12 := .split 0 0x0 0 5 (147567321363236) box30373_0_gram17 box30373_0_gram26
private theorem box30373_0_gram16_checked : box30373_0_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box30373_0_gram16_run box30373_0_gram16_left_eq box30373_0_gram16_right_eq box30373_0_gram17_checked box30373_0_gram26_checked

def box30373_0_gram12 : Tree 12 := .split 5 0x92303270905370536052 0 9 (140843089745365) box30373_0_gram13 box30373_0_gram16
private theorem box30373_0_gram12_checked : box30373_0_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_0_gram12_run box30373_0_gram12_left_eq box30373_0_gram12_right_eq box30373_0_gram13_checked box30373_0_gram16_checked

def box30373_0_gram0 : Tree 12 := .split 3 0x95739273a072 0 5 (105169751532480) box30373_0_gram1 box30373_0_gram12
private theorem box30373_0_gram0_checked : box30373_0_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_0_start = true :=
  Tree.checkToFrom_split_eq box30373_0_gram0_run box30373_0_gram0_left_eq box30373_0_gram0_right_eq box30373_0_gram1_checked box30373_0_gram12_checked

def box30373_0 : CoherenceTree 12 := .box box30373_0_gram0

theorem box30373_0_checked : box30373_0.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30373_0_gram0)
    box30373_0_start_eq box30373_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
