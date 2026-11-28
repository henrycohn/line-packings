module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11135_15_start : Option (Grid 12) := box11135_15_startRows.map Grid.ofRows
private theorem box11135_15_start_eq : (some (angleStart row11135Pattern row11135Cuts (209329421742506, 209698857649439))) = box11135_15_start := by decide +kernel

private def box11135_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_start.bind (run row11135Orientation.signs 4 0xb26565b2b2657261))).map Grid.toRows)
private def box11135_15_gram0_run0 : Option (Grid 12) := box11135_15_gram0_run0Rows.map Grid.ofRows
private theorem box11135_15_gram0_run0_eq : (box11135_15_start.bind (run row11135Orientation.signs 4 0xb26565b2b2657261)) = box11135_15_gram0_run0 := by decide +kernel

private theorem box11135_15_gram0_run : box11135_15_start.bind (run row11135Orientation.signs 4 0xb26565b2b2657261) = box11135_15_gram0_run0 :=
  box11135_15_gram0_run0_eq

private def box11135_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram0_run0 0 0 3 6 (113486269022425) false).map Grid.toRows)
private def box11135_15_gram0_left : Option (Grid 12) := box11135_15_gram0_leftRows.map Grid.ofRows
private theorem box11135_15_gram0_left_eq : splitChild? row11135Orientation.signs box11135_15_gram0_run0 0 0 3 6 (113486269022425) false = box11135_15_gram0_left := by decide +kernel

private def box11135_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram0_run0 0 0 3 6 (113486269022425) true).map Grid.toRows)
private def box11135_15_gram0_right : Option (Grid 12) := box11135_15_gram0_rightRows.map Grid.ofRows
private theorem box11135_15_gram0_right_eq : splitChild? row11135Orientation.signs box11135_15_gram0_run0 0 0 3 6 (113486269022425) true = box11135_15_gram0_right := by decide +kernel

private def box11135_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram0_left.bind (run row11135Orientation.signs 2 0xb376a673))).map Grid.toRows)
private def box11135_15_gram1_run0 : Option (Grid 12) := box11135_15_gram1_run0Rows.map Grid.ofRows
private theorem box11135_15_gram1_run0_eq : (box11135_15_gram0_left.bind (run row11135Orientation.signs 2 0xb376a673)) = box11135_15_gram1_run0 := by decide +kernel

private theorem box11135_15_gram1_run : box11135_15_gram0_left.bind (run row11135Orientation.signs 2 0xb376a673) = box11135_15_gram1_run0 :=
  box11135_15_gram1_run0_eq

private def box11135_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram1_run0 0 0 3 4 (105118430348348) false).map Grid.toRows)
private def box11135_15_gram1_left : Option (Grid 12) := box11135_15_gram1_leftRows.map Grid.ofRows
private theorem box11135_15_gram1_left_eq : splitChild? row11135Orientation.signs box11135_15_gram1_run0 0 0 3 4 (105118430348348) false = box11135_15_gram1_left := by decide +kernel

private def box11135_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram1_run0 0 0 3 4 (105118430348348) true).map Grid.toRows)
private def box11135_15_gram1_right : Option (Grid 12) := box11135_15_gram1_rightRows.map Grid.ofRows
private theorem box11135_15_gram1_right_eq : splitChild? row11135Orientation.signs box11135_15_gram1_run0 0 0 3 4 (105118430348348) true = box11135_15_gram1_right := by decide +kernel

private def box11135_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram1_left.bind (run row11135Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11135_15_gram2_run0 : Option (Grid 12) := box11135_15_gram2_run0Rows.map Grid.ofRows
private theorem box11135_15_gram2_run0_eq : (box11135_15_gram1_left.bind (run row11135Orientation.signs 2 0x32102140)) = box11135_15_gram2_run0 := by decide +kernel

private theorem box11135_15_gram2_run : box11135_15_gram1_left.bind (run row11135Orientation.signs 2 0x32102140) = box11135_15_gram2_run0 :=
  box11135_15_gram2_run0_eq

private def box11135_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram2_run0 0 0 3 6 (73620076299658) false).map Grid.toRows)
private def box11135_15_gram2_left : Option (Grid 12) := box11135_15_gram2_leftRows.map Grid.ofRows
private theorem box11135_15_gram2_left_eq : splitChild? row11135Orientation.signs box11135_15_gram2_run0 0 0 3 6 (73620076299658) false = box11135_15_gram2_left := by decide +kernel

private def box11135_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram2_run0 0 0 3 6 (73620076299658) true).map Grid.toRows)
private def box11135_15_gram2_right : Option (Grid 12) := box11135_15_gram2_rightRows.map Grid.ofRows
private theorem box11135_15_gram2_right_eq : splitChild? row11135Orientation.signs box11135_15_gram2_run0 0 0 3 6 (73620076299658) true = box11135_15_gram2_right := by decide +kernel

private def box11135_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram2_left.bind (run row11135Orientation.signs 22 0x4320439632966394936492434031324093b8b39843969364403193b8b9a74396ba6393b8b9a7b376a673ba63))).map Grid.toRows)
private def box11135_15_gram3_run0 : Option (Grid 12) := box11135_15_gram3_run0Rows.map Grid.ofRows
private theorem box11135_15_gram3_run0_eq : (box11135_15_gram2_left.bind (run row11135Orientation.signs 22 0x4320439632966394936492434031324093b8b39843969364403193b8b9a74396ba6393b8b9a7b376a673ba63)) = box11135_15_gram3_run0 := by decide +kernel

private theorem box11135_15_gram3_run : box11135_15_gram2_left.bind (run row11135Orientation.signs 22 0x4320439632966394936492434031324093b8b39843969364403193b8b9a74396ba6393b8b9a7b376a673ba63) = box11135_15_gram3_run0 :=
  box11135_15_gram3_run0_eq

def box11135_15_gram3 : Tree 12 := .close 22 0x4320439632966394936492434031324093b8b39843969364403193b8b9a74396ba6393b8b9a7b376a673ba63
private theorem box11135_15_gram3_checked : box11135_15_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_15_gram3_run (by decide +kernel)

private theorem box11135_15_gram4_run : box11135_15_gram2_right.bind (run row11135Orientation.signs 0 0x0) = box11135_15_gram2_right :=
  run_from_zero row11135Orientation.signs 0 box11135_15_gram2_right

private def box11135_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram2_right 0 0 3 4 (67497401150975) false).map Grid.toRows)
private def box11135_15_gram4_left : Option (Grid 12) := box11135_15_gram4_leftRows.map Grid.ofRows
private theorem box11135_15_gram4_left_eq : splitChild? row11135Orientation.signs box11135_15_gram2_right 0 0 3 4 (67497401150975) false = box11135_15_gram4_left := by decide +kernel

private def box11135_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram2_right 0 0 3 4 (67497401150975) true).map Grid.toRows)
private def box11135_15_gram4_right : Option (Grid 12) := box11135_15_gram4_rightRows.map Grid.ofRows
private theorem box11135_15_gram4_right_eq : splitChild? row11135Orientation.signs box11135_15_gram2_right 0 0 3 4 (67497401150975) true = box11135_15_gram4_right := by decide +kernel

private theorem box11135_15_gram5_run : box11135_15_gram4_left.bind (run row11135Orientation.signs 0 0x0) = box11135_15_gram4_left :=
  run_from_zero row11135Orientation.signs 0 box11135_15_gram4_left

private def box11135_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram4_left 0 0 3 6 (93553172661041) false).map Grid.toRows)
private def box11135_15_gram5_left : Option (Grid 12) := box11135_15_gram5_leftRows.map Grid.ofRows
private theorem box11135_15_gram5_left_eq : splitChild? row11135Orientation.signs box11135_15_gram4_left 0 0 3 6 (93553172661041) false = box11135_15_gram5_left := by decide +kernel

private def box11135_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram4_left 0 0 3 6 (93553172661041) true).map Grid.toRows)
private def box11135_15_gram5_right : Option (Grid 12) := box11135_15_gram5_rightRows.map Grid.ofRows
private theorem box11135_15_gram5_right_eq : splitChild? row11135Orientation.signs box11135_15_gram4_left 0 0 3 6 (93553172661041) true = box11135_15_gram5_right := by decide +kernel

private def box11135_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram5_left.bind (run row11135Orientation.signs 26 0xba64a6b3b6a3b4a3b673ba63b463a643b398a3b763b7b9a7b6a7b4a7a964a6b3ba6374a9b398b9a7b376a9649364a673ba63a643))).map Grid.toRows)
private def box11135_15_gram6_run0 : Option (Grid 12) := box11135_15_gram6_run0Rows.map Grid.ofRows
private theorem box11135_15_gram6_run0_eq : (box11135_15_gram5_left.bind (run row11135Orientation.signs 26 0xba64a6b3b6a3b4a3b673ba63b463a643b398a3b763b7b9a7b6a7b4a7a964a6b3ba6374a9b398b9a7b376a9649364a673ba63a643)) = box11135_15_gram6_run0 := by decide +kernel

private theorem box11135_15_gram6_run : box11135_15_gram5_left.bind (run row11135Orientation.signs 26 0xba64a6b3b6a3b4a3b673ba63b463a643b398a3b763b7b9a7b6a7b4a7a964a6b3ba6374a9b398b9a7b376a9649364a673ba63a643) = box11135_15_gram6_run0 :=
  box11135_15_gram6_run0_eq

def box11135_15_gram6 : Tree 12 := .close 26 0xba64a6b3b6a3b4a3b673ba63b463a643b398a3b763b7b9a7b6a7b4a7a964a6b3ba6374a9b398b9a7b376a9649364a673ba63a643
private theorem box11135_15_gram6_checked : box11135_15_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_15_gram6_run (by decide +kernel)

private theorem box11135_15_gram7_run : box11135_15_gram5_right.bind (run row11135Orientation.signs 0 0x0) = box11135_15_gram5_right :=
  run_from_zero row11135Orientation.signs 0 box11135_15_gram5_right

private def box11135_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram5_right 0 0 3 4 (48686886552288) false).map Grid.toRows)
private def box11135_15_gram7_left : Option (Grid 12) := box11135_15_gram7_leftRows.map Grid.ofRows
private theorem box11135_15_gram7_left_eq : splitChild? row11135Orientation.signs box11135_15_gram5_right 0 0 3 4 (48686886552288) false = box11135_15_gram7_left := by decide +kernel

private def box11135_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram5_right 0 0 3 4 (48686886552288) true).map Grid.toRows)
private def box11135_15_gram7_right : Option (Grid 12) := box11135_15_gram7_rightRows.map Grid.ofRows
private theorem box11135_15_gram7_right_eq : splitChild? row11135Orientation.signs box11135_15_gram5_right 0 0 3 4 (48686886552288) true = box11135_15_gram7_right := by decide +kernel

private def box11135_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram7_left.bind (run row11135Orientation.signs 32 0x946393b8b3a6b964b6a3b4a3a673ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3a643b398a3b7b9a7b6a7b3a6a964a6b3ba63b398b9a7b3a6a9649364ba63a643))).map Grid.toRows)
private def box11135_15_gram8_run0 : Option (Grid 12) := box11135_15_gram8_run0Rows.map Grid.ofRows
private theorem box11135_15_gram8_run0_eq : (box11135_15_gram7_left.bind (run row11135Orientation.signs 32 0x946393b8b3a6b964b6a3b4a3a673ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3a643b398a3b7b9a7b6a7b3a6a964a6b3ba63b398b9a7b3a6a9649364ba63a643)) = box11135_15_gram8_run0 := by decide +kernel

private def box11135_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram8_run0.bind (run row11135Orientation.signs 2 0x946393b8))).map Grid.toRows)
private def box11135_15_gram8_run32 : Option (Grid 12) := box11135_15_gram8_run32Rows.map Grid.ofRows
private theorem box11135_15_gram8_run32_eq : (box11135_15_gram8_run0.bind (run row11135Orientation.signs 2 0x946393b8)) = box11135_15_gram8_run32 := by decide +kernel

private theorem box11135_15_gram8_run : box11135_15_gram7_left.bind (run row11135Orientation.signs 34 0x946393b8b3a6b964b6a3b4a3a673ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3a643b398a3b7b9a7b6a7b3a6a964a6b3ba63b398b9a7b3a6a9649364ba63a643) = box11135_15_gram8_run32 :=
  run_from_eq row11135Orientation.signs 32 2 0x946393b8b3a6b964b6a3b4a3a673ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3a643b398a3b7b9a7b6a7b3a6a964a6b3ba63b398b9a7b3a6a9649364ba63a643 box11135_15_gram8_run0_eq (box11135_15_gram8_run32_eq)

def box11135_15_gram8 : Tree 12 := .close 34 0x946393b8b3a6b964b6a3b4a3a673ba63b463a643b398a3b7b9a7b6a7b3a6a964a6b3b4a3a643b398a3b7b9a7b6a7b3a6a964a6b3ba63b398b9a7b3a6a9649364ba63a643
private theorem box11135_15_gram8_checked : box11135_15_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_15_gram8_run (by decide +kernel)

private def box11135_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram7_right.bind (run row11135Orientation.signs 32 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483804365b25362b342b042743284909340b240b398b098b9a7b4a7b265ba64b483b0439043804365b25062b34284909340b398b9a7b4a7b073ba637263706380439062b3426042849093403240b4a7926442639062604274326032324092645463726342639243904353623240a964936453643264ba6384637463a64390414031))).map Grid.toRows)
private def box11135_15_gram9_run0 : Option (Grid 12) := box11135_15_gram9_run0Rows.map Grid.ofRows
private theorem box11135_15_gram9_run0_eq : (box11135_15_gram7_right.bind (run row11135Orientation.signs 32 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483804365b25362b342b042743284909340b240b398b098b9a7b4a7b265ba64b483b0439043804365b25062b34284909340b398b9a7b4a7b073ba637263706380439062b3426042849093403240b4a7926442639062604274326032324092645463726342639243904353623240a964936453643264ba6384637463a64390414031)) = box11135_15_gram9_run0 := by decide +kernel

private def box11135_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram9_run0.bind (run row11135Orientation.signs 32 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483804365b25362b342b042743284909340b240b398b098b9a7b4a7b265ba64b483b0439043804365b25062b34284909340b398b9a7b4a7b073ba63726370638043))).map Grid.toRows)
private def box11135_15_gram9_run32 : Option (Grid 12) := box11135_15_gram9_run32Rows.map Grid.ofRows
private theorem box11135_15_gram9_run32_eq : (box11135_15_gram9_run0.bind (run row11135Orientation.signs 32 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483804365b25362b342b042743284909340b240b398b098b9a7b4a7b265ba64b483b0439043804365b25062b34284909340b398b9a7b4a7b073ba63726370638043)) = box11135_15_gram9_run32 := by decide +kernel

private def box11135_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram9_run32.bind (run row11135Orientation.signs 32 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483))).map Grid.toRows)
private def box11135_15_gram9_run64 : Option (Grid 12) := box11135_15_gram9_run64Rows.map Grid.ofRows
private theorem box11135_15_gram9_run64_eq : (box11135_15_gram9_run32.bind (run row11135Orientation.signs 32 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483)) = box11135_15_gram9_run64 := by decide +kernel

private def box11135_15_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram9_run64.bind (run row11135Orientation.signs 32 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7))).map Grid.toRows)
private def box11135_15_gram9_run96 : Option (Grid 12) := box11135_15_gram9_run96Rows.map Grid.ofRows
private theorem box11135_15_gram9_run96_eq : (box11135_15_gram9_run64.bind (run row11135Orientation.signs 32 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7)) = box11135_15_gram9_run96 := by decide +kernel

private def box11135_15_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram9_run96.bind (run row11135Orientation.signs 4 0xb29882b6b2a58694))).map Grid.toRows)
private def box11135_15_gram9_run128 : Option (Grid 12) := box11135_15_gram9_run128Rows.map Grid.ofRows
private theorem box11135_15_gram9_run128_eq : (box11135_15_gram9_run96.bind (run row11135Orientation.signs 4 0xb29882b6b2a58694)) = box11135_15_gram9_run128 := by decide +kernel

private theorem box11135_15_gram9_run : box11135_15_gram7_right.bind (run row11135Orientation.signs 132 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483804365b25362b342b042743284909340b240b398b098b9a7b4a7b265ba64b483b0439043804365b25062b34284909340b398b9a7b4a7b073ba637263706380439062b3426042849093403240b4a7926442639062604274326032324092645463726342639243904353623240a964936453643264ba6384637463a64390414031) = box11135_15_gram9_run128 :=
  run_from_eq row11135Orientation.signs 32 100 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483804365b25362b342b042743284909340b240b398b098b9a7b4a7b265ba64b483b0439043804365b25062b34284909340b398b9a7b4a7b073ba637263706380439062b3426042849093403240b4a7926442639062604274326032324092645463726342639243904353623240a964936453643264ba6384637463a64390414031 box11135_15_gram9_run0_eq (run_from_eq row11135Orientation.signs 32 68 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483804365b25362b342b042743284909340b240b398b098b9a7b4a7b265ba64b483b0439043804365b25062b34284909340b398b9a7b4a7b073ba63726370638043 box11135_15_gram9_run32_eq (run_from_eq row11135Orientation.signs 32 36 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483 box11135_15_gram9_run64_eq (run_from_eq row11135Orientation.signs 32 4 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7 box11135_15_gram9_run96_eq (box11135_15_gram9_run128_eq))))

def box11135_15_gram9 : Tree 12 := .close 132 0xb29882b6b2a58694b96482a3ba83a843a243b342a342a8b084b0b4a0ba908490b980b48082b9a3b7a2b5b3a5b26553b4ba64a043b4a25362b042a0426532b480b240b398b098a3b7b9a7b6a7a2b5b26553b4ba64a96454a3a843a643a243804365b25362b342b04284b08490b4805340b240b398b098a3b7b9a7b6a7b4a7b26550b4ba6454a3b483804365b25362b342b042743284909340b240b398b098b9a7b4a7b265ba64b483b0439043804365b25062b34284909340b398b9a7b4a7b073ba637263706380439062b3426042849093403240b4a7926442639062604274326032324092645463726342639243904353623240a964936453643264ba6384637463a64390414031
private theorem box11135_15_gram9_checked : box11135_15_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram9_run (by decide +kernel)

def box11135_15_gram7 : Tree 12 := .split 0 0x0 3 4 (48686886552288) box11135_15_gram8 box11135_15_gram9
private theorem box11135_15_gram7_checked : box11135_15_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_15_gram7_run box11135_15_gram7_left_eq box11135_15_gram7_right_eq box11135_15_gram8_checked box11135_15_gram9_checked

def box11135_15_gram5 : Tree 12 := .split 0 0x0 3 6 (93553172661041) box11135_15_gram6 box11135_15_gram7
private theorem box11135_15_gram5_checked : box11135_15_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_15_gram5_run box11135_15_gram5_left_eq box11135_15_gram5_right_eq box11135_15_gram6_checked box11135_15_gram7_checked

private def box11135_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram4_right.bind (run row11135Orientation.signs 8 0x324092644263924332409364a6434031))).map Grid.toRows)
private def box11135_15_gram10_run0 : Option (Grid 12) := box11135_15_gram10_run0Rows.map Grid.ofRows
private theorem box11135_15_gram10_run0_eq : (box11135_15_gram4_right.bind (run row11135Orientation.signs 8 0x324092644263924332409364a6434031)) = box11135_15_gram10_run0 := by decide +kernel

private theorem box11135_15_gram10_run : box11135_15_gram4_right.bind (run row11135Orientation.signs 8 0x324092644263924332409364a6434031) = box11135_15_gram10_run0 :=
  box11135_15_gram10_run0_eq

private def box11135_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram10_run0 0 0 3 6 (93553172661041) false).map Grid.toRows)
private def box11135_15_gram10_left : Option (Grid 12) := box11135_15_gram10_leftRows.map Grid.ofRows
private theorem box11135_15_gram10_left_eq : splitChild? row11135Orientation.signs box11135_15_gram10_run0 0 0 3 6 (93553172661041) false = box11135_15_gram10_left := by decide +kernel

private def box11135_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram10_run0 0 0 3 6 (93553172661041) true).map Grid.toRows)
private def box11135_15_gram10_right : Option (Grid 12) := box11135_15_gram10_rightRows.map Grid.ofRows
private theorem box11135_15_gram10_right_eq : splitChild? row11135Orientation.signs box11135_15_gram10_run0 0 0 3 6 (93553172661041) true = box11135_15_gram10_right := by decide +kernel

private def box11135_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram10_left.bind (run row11135Orientation.signs 32 0x6293926393623240432093b8b9a742963296b376a964a67392639362a63293b8a3b7b9a7b6a7b376a964a673ba639243a632324093b8b398a3b7b9a7b6a7b376a2b5a964ba63b263a632a3b7b6a7b376a2b5ba63b2634263b398b9a7b6a7a964ba639362a6323240b398b9a7b376a9649264ba63a26342639362a632))).map Grid.toRows)
private def box11135_15_gram11_run0 : Option (Grid 12) := box11135_15_gram11_run0Rows.map Grid.ofRows
private theorem box11135_15_gram11_run0_eq : (box11135_15_gram10_left.bind (run row11135Orientation.signs 32 0x6293926393623240432093b8b9a742963296b376a964a67392639362a63293b8a3b7b9a7b6a7b376a964a673ba639243a632324093b8b398a3b7b9a7b6a7b376a2b5a964ba63b263a632a3b7b6a7b376a2b5ba63b2634263b398b9a7b6a7a964ba639362a6323240b398b9a7b376a9649264ba63a26342639362a632)) = box11135_15_gram11_run0 := by decide +kernel

private def box11135_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram11_run0.bind (run row11135Orientation.signs 30 0x6293926393623240432093b8b9a742963296b376a964a67392639362a63293b8a3b7b9a7b6a7b376a964a673ba639243a632324093b8b398a3b7b9a7))).map Grid.toRows)
private def box11135_15_gram11_run32 : Option (Grid 12) := box11135_15_gram11_run32Rows.map Grid.ofRows
private theorem box11135_15_gram11_run32_eq : (box11135_15_gram11_run0.bind (run row11135Orientation.signs 30 0x6293926393623240432093b8b9a742963296b376a964a67392639362a63293b8a3b7b9a7b6a7b376a964a673ba639243a632324093b8b398a3b7b9a7)) = box11135_15_gram11_run32 := by decide +kernel

private theorem box11135_15_gram11_run : box11135_15_gram10_left.bind (run row11135Orientation.signs 62 0x6293926393623240432093b8b9a742963296b376a964a67392639362a63293b8a3b7b9a7b6a7b376a964a673ba639243a632324093b8b398a3b7b9a7b6a7b376a2b5a964ba63b263a632a3b7b6a7b376a2b5ba63b2634263b398b9a7b6a7a964ba639362a6323240b398b9a7b376a9649264ba63a26342639362a632) = box11135_15_gram11_run32 :=
  run_from_eq row11135Orientation.signs 32 30 0x6293926393623240432093b8b9a742963296b376a964a67392639362a63293b8a3b7b9a7b6a7b376a964a673ba639243a632324093b8b398a3b7b9a7b6a7b376a2b5a964ba63b263a632a3b7b6a7b376a2b5ba63b2634263b398b9a7b6a7a964ba639362a6323240b398b9a7b376a9649264ba63a26342639362a632 box11135_15_gram11_run0_eq (box11135_15_gram11_run32_eq)

def box11135_15_gram11 : Tree 12 := .close 62 0x6293926393623240432093b8b9a742963296b376a964a67392639362a63293b8a3b7b9a7b6a7b376a964a673ba639243a632324093b8b398a3b7b9a7b6a7b376a2b5a964ba63b263a632a3b7b6a7b376a2b5ba63b2634263b398b9a7b6a7a964ba639362a6323240b398b9a7b376a9649264ba63a26342639362a632
private theorem box11135_15_gram11_checked : box11135_15_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box11135_15_gram11_run (by decide +kernel)

private def box11135_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11135_15_gram12_run0 : Option (Grid 12) := box11135_15_gram12_run0Rows.map Grid.ofRows
private theorem box11135_15_gram12_run0_eq : (box11135_15_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362)) = box11135_15_gram12_run0 := by decide +kernel

private theorem box11135_15_gram12_run : box11135_15_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362) = box11135_15_gram12_run0 :=
  box11135_15_gram12_run0_eq

def box11135_15_gram12 : Tree 12 := .close 4 0x3120326421434362
private theorem box11135_15_gram12_checked : box11135_15_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram12_run (by decide +kernel)

def box11135_15_gram10 : Tree 12 := .split 8 0x324092644263924332409364a6434031 3 6 (93553172661041) box11135_15_gram11 box11135_15_gram12
private theorem box11135_15_gram10_checked : box11135_15_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11135_15_gram10_run box11135_15_gram10_left_eq box11135_15_gram10_right_eq box11135_15_gram11_checked box11135_15_gram12_checked

def box11135_15_gram4 : Tree 12 := .split 0 0x0 3 4 (67497401150975) box11135_15_gram5 box11135_15_gram10
private theorem box11135_15_gram4_checked : box11135_15_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_15_gram4_run box11135_15_gram4_left_eq box11135_15_gram4_right_eq box11135_15_gram5_checked box11135_15_gram10_checked

def box11135_15_gram2 : Tree 12 := .split 2 0x32102140 3 6 (73620076299658) box11135_15_gram3 box11135_15_gram4
private theorem box11135_15_gram2_checked : box11135_15_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_15_gram2_run box11135_15_gram2_left_eq box11135_15_gram2_right_eq box11135_15_gram3_checked box11135_15_gram4_checked

private def box11135_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_15_gram13_run0 : Option (Grid 12) := box11135_15_gram13_run0Rows.map Grid.ofRows
private theorem box11135_15_gram13_run0_eq : (box11135_15_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_15_gram13_run0 := by decide +kernel

private theorem box11135_15_gram13_run : box11135_15_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_15_gram13_run0 :=
  box11135_15_gram13_run0_eq

def box11135_15_gram13 : Tree 12 := .close 1 0x3041
private theorem box11135_15_gram13_checked : box11135_15_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram13_run (by decide +kernel)

def box11135_15_gram1 : Tree 12 := .split 2 0xb376a673 3 4 (105118430348348) box11135_15_gram2 box11135_15_gram13
private theorem box11135_15_gram1_checked : box11135_15_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_15_gram1_run box11135_15_gram1_left_eq box11135_15_gram1_right_eq box11135_15_gram2_checked box11135_15_gram13_checked

private def box11135_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram0_right.bind (run row11135Orientation.signs 9 0x213032102130321021308496b38632618631))).map Grid.toRows)
private def box11135_15_gram14_run0 : Option (Grid 12) := box11135_15_gram14_run0Rows.map Grid.ofRows
private theorem box11135_15_gram14_run0_eq : (box11135_15_gram0_right.bind (run row11135Orientation.signs 9 0x213032102130321021308496b38632618631)) = box11135_15_gram14_run0 := by decide +kernel

private theorem box11135_15_gram14_run : box11135_15_gram0_right.bind (run row11135Orientation.signs 9 0x213032102130321021308496b38632618631) = box11135_15_gram14_run0 :=
  box11135_15_gram14_run0_eq

private def box11135_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram14_run0 0 0 3 4 (70866155562998) false).map Grid.toRows)
private def box11135_15_gram14_left : Option (Grid 12) := box11135_15_gram14_leftRows.map Grid.ofRows
private theorem box11135_15_gram14_left_eq : splitChild? row11135Orientation.signs box11135_15_gram14_run0 0 0 3 4 (70866155562998) false = box11135_15_gram14_left := by decide +kernel

private def box11135_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram14_run0 0 0 3 4 (70866155562998) true).map Grid.toRows)
private def box11135_15_gram14_right : Option (Grid 12) := box11135_15_gram14_rightRows.map Grid.ofRows
private theorem box11135_15_gram14_right_eq : splitChild? row11135Orientation.signs box11135_15_gram14_run0 0 0 3 4 (70866155562998) true = box11135_15_gram14_right := by decide +kernel

private theorem box11135_15_gram15_run : box11135_15_gram14_left.bind (run row11135Orientation.signs 0 0x0) = box11135_15_gram14_left :=
  run_from_zero row11135Orientation.signs 0 box11135_15_gram14_left

private def box11135_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram14_left 0 0 3 6 (135760159088651) false).map Grid.toRows)
private def box11135_15_gram15_left : Option (Grid 12) := box11135_15_gram15_leftRows.map Grid.ofRows
private theorem box11135_15_gram15_left_eq : splitChild? row11135Orientation.signs box11135_15_gram14_left 0 0 3 6 (135760159088651) false = box11135_15_gram15_left := by decide +kernel

private def box11135_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram14_left 0 0 3 6 (135760159088651) true).map Grid.toRows)
private def box11135_15_gram15_right : Option (Grid 12) := box11135_15_gram15_rightRows.map Grid.ofRows
private theorem box11135_15_gram15_right_eq : splitChild? row11135Orientation.signs box11135_15_gram14_left 0 0 3 6 (135760159088651) true = box11135_15_gram15_right := by decide +kernel

private theorem box11135_15_gram16_run : box11135_15_gram15_left.bind (run row11135Orientation.signs 0 0x0) = box11135_15_gram15_left :=
  run_from_zero row11135Orientation.signs 0 box11135_15_gram15_left

private def box11135_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram15_left 0 0 3 4 (50371263758300) false).map Grid.toRows)
private def box11135_15_gram16_left : Option (Grid 12) := box11135_15_gram16_leftRows.map Grid.ofRows
private theorem box11135_15_gram16_left_eq : splitChild? row11135Orientation.signs box11135_15_gram15_left 0 0 3 4 (50371263758300) false = box11135_15_gram16_left := by decide +kernel

private def box11135_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram15_left 0 0 3 4 (50371263758300) true).map Grid.toRows)
private def box11135_15_gram16_right : Option (Grid 12) := box11135_15_gram16_rightRows.map Grid.ofRows
private theorem box11135_15_gram16_right_eq : splitChild? row11135Orientation.signs box11135_15_gram15_left 0 0 3 4 (50371263758300) true = box11135_15_gram16_right := by decide +kernel

private def box11135_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram16_left.bind (run row11135Orientation.signs 2 0x53623210))).map Grid.toRows)
private def box11135_15_gram17_run0 : Option (Grid 12) := box11135_15_gram17_run0Rows.map Grid.ofRows
private theorem box11135_15_gram17_run0_eq : (box11135_15_gram16_left.bind (run row11135Orientation.signs 2 0x53623210)) = box11135_15_gram17_run0 := by decide +kernel

private theorem box11135_15_gram17_run : box11135_15_gram16_left.bind (run row11135Orientation.signs 2 0x53623210) = box11135_15_gram17_run0 :=
  box11135_15_gram17_run0_eq

private def box11135_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram17_run0 0 0 3 6 (124623214055538) false).map Grid.toRows)
private def box11135_15_gram17_left : Option (Grid 12) := box11135_15_gram17_leftRows.map Grid.ofRows
private theorem box11135_15_gram17_left_eq : splitChild? row11135Orientation.signs box11135_15_gram17_run0 0 0 3 6 (124623214055538) false = box11135_15_gram17_left := by decide +kernel

private def box11135_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram17_run0 0 0 3 6 (124623214055538) true).map Grid.toRows)
private def box11135_15_gram17_right : Option (Grid 12) := box11135_15_gram17_rightRows.map Grid.ofRows
private theorem box11135_15_gram17_right_eq : splitChild? row11135Orientation.signs box11135_15_gram17_run0 0 0 3 6 (124623214055538) true = box11135_15_gram17_right := by decide +kernel

private def box11135_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram17_left.bind (run row11135Orientation.signs 5 0x74a9a9649364ba63a643))).map Grid.toRows)
private def box11135_15_gram18_run0 : Option (Grid 12) := box11135_15_gram18_run0Rows.map Grid.ofRows
private theorem box11135_15_gram18_run0_eq : (box11135_15_gram17_left.bind (run row11135Orientation.signs 5 0x74a9a9649364ba63a643)) = box11135_15_gram18_run0 := by decide +kernel

private theorem box11135_15_gram18_run : box11135_15_gram17_left.bind (run row11135Orientation.signs 5 0x74a9a9649364ba63a643) = box11135_15_gram18_run0 :=
  box11135_15_gram18_run0_eq

private def box11135_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram18_run0 0 0 3 4 (40123817855951) false).map Grid.toRows)
private def box11135_15_gram18_left : Option (Grid 12) := box11135_15_gram18_leftRows.map Grid.ofRows
private theorem box11135_15_gram18_left_eq : splitChild? row11135Orientation.signs box11135_15_gram18_run0 0 0 3 4 (40123817855951) false = box11135_15_gram18_left := by decide +kernel

private def box11135_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram18_run0 0 0 3 4 (40123817855951) true).map Grid.toRows)
private def box11135_15_gram18_right : Option (Grid 12) := box11135_15_gram18_rightRows.map Grid.ofRows
private theorem box11135_15_gram18_right_eq : splitChild? row11135Orientation.signs box11135_15_gram18_run0 0 0 3 4 (40123817855951) true = box11135_15_gram18_right := by decide +kernel

private def box11135_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram18_left.bind (run row11135Orientation.signs 32 0xb1a2ba52a142b132a13221303210b398b9a732b6a2b5b2a5a964a673ba63a643b243a24321303210a3b7b6a7a2b532b4b364b183ba63b463b643b2432130b698b398b9a7b4a7a964976493643264b483ba637463a6438431))).map Grid.toRows)
private def box11135_15_gram19_run0 : Option (Grid 12) := box11135_15_gram19_run0Rows.map Grid.ofRows
private theorem box11135_15_gram19_run0_eq : (box11135_15_gram18_left.bind (run row11135Orientation.signs 32 0xb1a2ba52a142b132a13221303210b398b9a732b6a2b5b2a5a964a673ba63a643b243a24321303210a3b7b6a7a2b532b4b364b183ba63b463b643b2432130b698b398b9a7b4a7a964976493643264b483ba637463a6438431)) = box11135_15_gram19_run0 := by decide +kernel

private def box11135_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram19_run0.bind (run row11135Orientation.signs 12 0xb1a2ba52a142b132a13221303210b398b9a732b6a2b5b2a5))).map Grid.toRows)
private def box11135_15_gram19_run32 : Option (Grid 12) := box11135_15_gram19_run32Rows.map Grid.ofRows
private theorem box11135_15_gram19_run32_eq : (box11135_15_gram19_run0.bind (run row11135Orientation.signs 12 0xb1a2ba52a142b132a13221303210b398b9a732b6a2b5b2a5)) = box11135_15_gram19_run32 := by decide +kernel

private theorem box11135_15_gram19_run : box11135_15_gram18_left.bind (run row11135Orientation.signs 44 0xb1a2ba52a142b132a13221303210b398b9a732b6a2b5b2a5a964a673ba63a643b243a24321303210a3b7b6a7a2b532b4b364b183ba63b463b643b2432130b698b398b9a7b4a7a964976493643264b483ba637463a6438431) = box11135_15_gram19_run32 :=
  run_from_eq row11135Orientation.signs 32 12 0xb1a2ba52a142b132a13221303210b398b9a732b6a2b5b2a5a964a673ba63a643b243a24321303210a3b7b6a7a2b532b4b364b183ba63b463b643b2432130b698b398b9a7b4a7a964976493643264b483ba637463a6438431 box11135_15_gram19_run0_eq (box11135_15_gram19_run32_eq)

def box11135_15_gram19 : Tree 12 := .close 44 0xb1a2ba52a142b132a13221303210b398b9a732b6a2b5b2a5a964a673ba63a643b243a24321303210a3b7b6a7a2b532b4b364b183ba63b463b643b2432130b698b398b9a7b4a7a964976493643264b483ba637463a6438431
private theorem box11135_15_gram19_checked : box11135_15_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11135_15_gram19_run (by decide +kernel)

private def box11135_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram18_right.bind (run row11135Orientation.signs 32 0xba52ba42b4324390b2403240b42093b8b398b098b9a7b4a7a2b5b265b05454a3ba93b493b983b273746354637263a243b04390435362436290625062b342934265326032403232404230b398b9a7b4a7a9649764936453643264b0737463a64392434031))).map Grid.toRows)
private def box11135_15_gram20_run0 : Option (Grid 12) := box11135_15_gram20_run0Rows.map Grid.ofRows
private theorem box11135_15_gram20_run0_eq : (box11135_15_gram18_right.bind (run row11135Orientation.signs 32 0xba52ba42b4324390b2403240b42093b8b398b098b9a7b4a7a2b5b265b05454a3ba93b493b983b273746354637263a243b04390435362436290625062b342934265326032403232404230b398b9a7b4a7a9649764936453643264b0737463a64392434031)) = box11135_15_gram20_run0 := by decide +kernel

private def box11135_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram20_run0.bind (run row11135Orientation.signs 18 0xba52ba42b4324390b2403240b42093b8b398b098b9a7b4a7a2b5b265b05454a3ba93b493))).map Grid.toRows)
private def box11135_15_gram20_run32 : Option (Grid 12) := box11135_15_gram20_run32Rows.map Grid.ofRows
private theorem box11135_15_gram20_run32_eq : (box11135_15_gram20_run0.bind (run row11135Orientation.signs 18 0xba52ba42b4324390b2403240b42093b8b398b098b9a7b4a7a2b5b265b05454a3ba93b493)) = box11135_15_gram20_run32 := by decide +kernel

private theorem box11135_15_gram20_run : box11135_15_gram18_right.bind (run row11135Orientation.signs 50 0xba52ba42b4324390b2403240b42093b8b398b098b9a7b4a7a2b5b265b05454a3ba93b493b983b273746354637263a243b04390435362436290625062b342934265326032403232404230b398b9a7b4a7a9649764936453643264b0737463a64392434031) = box11135_15_gram20_run32 :=
  run_from_eq row11135Orientation.signs 32 18 0xba52ba42b4324390b2403240b42093b8b398b098b9a7b4a7a2b5b265b05454a3ba93b493b983b273746354637263a243b04390435362436290625062b342934265326032403232404230b398b9a7b4a7a9649764936453643264b0737463a64392434031 box11135_15_gram20_run0_eq (box11135_15_gram20_run32_eq)

def box11135_15_gram20 : Tree 12 := .close 50 0xba52ba42b4324390b2403240b42093b8b398b098b9a7b4a7a2b5b265b05454a3ba93b493b983b273746354637263a243b04390435362436290625062b342934265326032403232404230b398b9a7b4a7a9649764936453643264b0737463a64392434031
private theorem box11135_15_gram20_checked : box11135_15_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram20_run (by decide +kernel)

def box11135_15_gram18 : Tree 12 := .split 5 0x74a9a9649364ba63a643 3 4 (40123817855951) box11135_15_gram19 box11135_15_gram20
private theorem box11135_15_gram18_checked : box11135_15_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box11135_15_gram18_run box11135_15_gram18_left_eq box11135_15_gram18_right_eq box11135_15_gram19_checked box11135_15_gram20_checked

private def box11135_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram17_right.bind (run row11135Orientation.signs 32 0x8496b14221303210b6a7b4868694ba64726321303210b498b9a7b6a7b4a784968694ba6421303210b498b9a7b4a78496b9868694ba64b498b9a78496b9868694ba64b483b4a78496869484968694b1837463743221308496b386ba658694a9649364536432648463546372638163a6433261))).map Grid.toRows)
private def box11135_15_gram21_run0 : Option (Grid 12) := box11135_15_gram21_run0Rows.map Grid.ofRows
private theorem box11135_15_gram21_run0_eq : (box11135_15_gram17_right.bind (run row11135Orientation.signs 32 0x8496b14221303210b6a7b4868694ba64726321303210b498b9a7b6a7b4a784968694ba6421303210b498b9a7b4a78496b9868694ba64b498b9a78496b9868694ba64b483b4a78496869484968694b1837463743221308496b386ba658694a9649364536432648463546372638163a6433261)) = box11135_15_gram21_run0 := by decide +kernel

private def box11135_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram21_run0.bind (run row11135Orientation.signs 25 0x8496b14221303210b6a7b4868694ba64726321303210b498b9a7b6a7b4a784968694ba6421303210b498b9a7b4a78496b986))).map Grid.toRows)
private def box11135_15_gram21_run32 : Option (Grid 12) := box11135_15_gram21_run32Rows.map Grid.ofRows
private theorem box11135_15_gram21_run32_eq : (box11135_15_gram21_run0.bind (run row11135Orientation.signs 25 0x8496b14221303210b6a7b4868694ba64726321303210b498b9a7b6a7b4a784968694ba6421303210b498b9a7b4a78496b986)) = box11135_15_gram21_run32 := by decide +kernel

private theorem box11135_15_gram21_run : box11135_15_gram17_right.bind (run row11135Orientation.signs 57 0x8496b14221303210b6a7b4868694ba64726321303210b498b9a7b6a7b4a784968694ba6421303210b498b9a7b4a78496b9868694ba64b498b9a78496b9868694ba64b483b4a78496869484968694b1837463743221308496b386ba658694a9649364536432648463546372638163a6433261) = box11135_15_gram21_run32 :=
  run_from_eq row11135Orientation.signs 32 25 0x8496b14221303210b6a7b4868694ba64726321303210b498b9a7b6a7b4a784968694ba6421303210b498b9a7b4a78496b9868694ba64b498b9a78496b9868694ba64b483b4a78496869484968694b1837463743221308496b386ba658694a9649364536432648463546372638163a6433261 box11135_15_gram21_run0_eq (box11135_15_gram21_run32_eq)

private def box11135_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram21_run32 0 0 3 4 (40123817855951) false).map Grid.toRows)
private def box11135_15_gram21_left : Option (Grid 12) := box11135_15_gram21_leftRows.map Grid.ofRows
private theorem box11135_15_gram21_left_eq : splitChild? row11135Orientation.signs box11135_15_gram21_run32 0 0 3 4 (40123817855951) false = box11135_15_gram21_left := by decide +kernel

private def box11135_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram21_run32 0 0 3 4 (40123817855951) true).map Grid.toRows)
private def box11135_15_gram21_right : Option (Grid 12) := box11135_15_gram21_rightRows.map Grid.ofRows
private theorem box11135_15_gram21_right_eq : splitChild? row11135Orientation.signs box11135_15_gram21_run32 0 0 3 4 (40123817855951) true = box11135_15_gram21_right := by decide +kernel

private def box11135_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram21_left.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b4869454a3726342637063924365b29072b052b14271326032b271213053203210b098b6a78496b486b186b26586946194ba647263706392439143904365b291629062b1425142b042504271326032b2712130b498b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439243914365b2b2714031))).map Grid.toRows)
private def box11135_15_gram22_run0 : Option (Grid 12) := box11135_15_gram22_run0Rows.map Grid.ofRows
private theorem box11135_15_gram22_run0_eq : (box11135_15_gram21_left.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b4869454a3726342637063924365b29072b052b14271326032b271213053203210b098b6a78496b486b186b26586946194ba647263706392439143904365b291629062b1425142b042504271326032b2712130b498b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439243914365b2b2714031)) = box11135_15_gram22_run0 := by decide +kernel

private def box11135_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram22_run0.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b4869454a3726342637063924365b29072b052b14271326032b271213053203210b098b6a78496b486b186b26586946194ba647263706392439143904365b291629062))).map Grid.toRows)
private def box11135_15_gram22_run32 : Option (Grid 12) := box11135_15_gram22_run32Rows.map Grid.ofRows
private theorem box11135_15_gram22_run32_eq : (box11135_15_gram22_run0.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b4869454a3726342637063924365b29072b052b14271326032b271213053203210b098b6a78496b486b186b26586946194ba647263706392439143904365b291629062)) = box11135_15_gram22_run32 := by decide +kernel

private def box11135_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram22_run32.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b48694))).map Grid.toRows)
private def box11135_15_gram22_run64 : Option (Grid 12) := box11135_15_gram22_run64Rows.map Grid.ofRows
private theorem box11135_15_gram22_run64_eq : (box11135_15_gram22_run32.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b48694)) = box11135_15_gram22_run64 := by decide +kernel

private def box11135_15_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram22_run64.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b142))).map Grid.toRows)
private def box11135_15_gram22_run96 : Option (Grid 12) := box11135_15_gram22_run96Rows.map Grid.ofRows
private theorem box11135_15_gram22_run96_eq : (box11135_15_gram22_run64.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b142)) = box11135_15_gram22_run96 := by decide +kernel

private def box11135_15_gram22_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram22_run96.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4))).map Grid.toRows)
private def box11135_15_gram22_run128 : Option (Grid 12) := box11135_15_gram22_run128Rows.map Grid.ofRows
private theorem box11135_15_gram22_run128_eq : (box11135_15_gram22_run96.bind (run row11135Orientation.signs 32 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4)) = box11135_15_gram22_run128 := by decide +kernel

private def box11135_15_gram22_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram22_run128.bind (run row11135Orientation.signs 14 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3))).map Grid.toRows)
private def box11135_15_gram22_run160 : Option (Grid 12) := box11135_15_gram22_run160Rows.map Grid.ofRows
private theorem box11135_15_gram22_run160_eq : (box11135_15_gram22_run128.bind (run row11135Orientation.signs 14 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3)) = box11135_15_gram22_run160 := by decide +kernel

private theorem box11135_15_gram22_run : box11135_15_gram21_left.bind (run row11135Orientation.signs 174 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b4869454a3726342637063924365b29072b052b14271326032b271213053203210b098b6a78496b486b186b26586946194ba647263706392439143904365b291629062b1425142b042504271326032b2712130b498b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439243914365b2b2714031) = box11135_15_gram22_run160 :=
  run_from_eq row11135Orientation.signs 32 142 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b4869454a3726342637063924365b29072b052b14271326032b271213053203210b098b6a78496b486b186b26586946194ba647263706392439143904365b291629062b1425142b042504271326032b2712130b498b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439243914365b2b2714031 box11135_15_gram22_run0_eq (run_from_eq row11135Orientation.signs 32 110 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b4869454a3726342637063924365b29072b052b14271326032b271213053203210b098b6a78496b486b186b26586946194ba647263706392439143904365b291629062 box11135_15_gram22_run32_eq (run_from_eq row11135Orientation.signs 32 78 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b48694 box11135_15_gram22_run64_eq (run_from_eq row11135Orientation.signs 32 46 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b142 box11135_15_gram22_run96_eq (run_from_eq row11135Orientation.signs 32 14 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4 box11135_15_gram22_run128_eq (box11135_15_gram22_run160_eq)))))

private def box11135_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram22_run160 0 0 3 6 (130191686572094) false).map Grid.toRows)
private def box11135_15_gram22_left : Option (Grid 12) := box11135_15_gram22_leftRows.map Grid.ofRows
private theorem box11135_15_gram22_left_eq : splitChild? row11135Orientation.signs box11135_15_gram22_run160 0 0 3 6 (130191686572094) false = box11135_15_gram22_left := by decide +kernel

private def box11135_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_15_gram22_run160 0 0 3 6 (130191686572094) true).map Grid.toRows)
private def box11135_15_gram22_right : Option (Grid 12) := box11135_15_gram22_rightRows.map Grid.ofRows
private theorem box11135_15_gram22_right_eq : splitChild? row11135Orientation.signs box11135_15_gram22_run160 0 0 3 6 (130191686572094) true = box11135_15_gram22_right := by decide +kernel

private def box11135_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram22_left.bind (run row11135Orientation.signs 32 0x321021b732b6b2a5b183ba63a643a243b342b398a3b7b9a7b6a7a2b5b265ba64a964b463a643b3427132b2716521b398b9a7b6a7b4a7a397b265ba64a96497649364746372634263a64351b2b1425142b2716521))).map Grid.toRows)
private def box11135_15_gram23_run0 : Option (Grid 12) := box11135_15_gram23_run0Rows.map Grid.ofRows
private theorem box11135_15_gram23_run0_eq : (box11135_15_gram22_left.bind (run row11135Orientation.signs 32 0x321021b732b6b2a5b183ba63a643a243b342b398a3b7b9a7b6a7a2b5b265ba64a964b463a643b3427132b2716521b398b9a7b6a7b4a7a397b265ba64a96497649364746372634263a64351b2b1425142b2716521)) = box11135_15_gram23_run0 := by decide +kernel

private def box11135_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram23_run0.bind (run row11135Orientation.signs 10 0x321021b732b6b2a5b183ba63a643a243b342b398))).map Grid.toRows)
private def box11135_15_gram23_run32 : Option (Grid 12) := box11135_15_gram23_run32Rows.map Grid.ofRows
private theorem box11135_15_gram23_run32_eq : (box11135_15_gram23_run0.bind (run row11135Orientation.signs 10 0x321021b732b6b2a5b183ba63a643a243b342b398)) = box11135_15_gram23_run32 := by decide +kernel

private theorem box11135_15_gram23_run : box11135_15_gram22_left.bind (run row11135Orientation.signs 42 0x321021b732b6b2a5b183ba63a643a243b342b398a3b7b9a7b6a7a2b5b265ba64a964b463a643b3427132b2716521b398b9a7b6a7b4a7a397b265ba64a96497649364746372634263a64351b2b1425142b2716521) = box11135_15_gram23_run32 :=
  run_from_eq row11135Orientation.signs 32 10 0x321021b732b6b2a5b183ba63a643a243b342b398a3b7b9a7b6a7a2b5b265ba64a964b463a643b3427132b2716521b398b9a7b6a7b4a7a397b265ba64a96497649364746372634263a64351b2b1425142b2716521 box11135_15_gram23_run0_eq (box11135_15_gram23_run32_eq)

def box11135_15_gram23 : Tree 12 := .close 42 0x321021b732b6b2a5b183ba63a643a243b342b398a3b7b9a7b6a7a2b5b265ba64a964b463a643b3427132b2716521b398b9a7b6a7b4a7a397b265ba64a96497649364746372634263a64351b2b1425142b2716521
private theorem box11135_15_gram23_checked : box11135_15_gram23.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box11135_15_gram23_run (by decide +kernel)

private def box11135_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram22_right.bind (run row11135Orientation.signs 32 0xb1a2a172ba52a142b271b186a2b5b2a58694ba647183876372638643a243b27187302130b498b9a7b6a7b4a7a3978496b986b186a2b58694ba64a964976493643264846374637063a643))).map Grid.toRows)
private def box11135_15_gram24_run0 : Option (Grid 12) := box11135_15_gram24_run0Rows.map Grid.ofRows
private theorem box11135_15_gram24_run0_eq : (box11135_15_gram22_right.bind (run row11135Orientation.signs 32 0xb1a2a172ba52a142b271b186a2b5b2a58694ba647183876372638643a243b27187302130b498b9a7b6a7b4a7a3978496b986b186a2b58694ba64a964976493643264846374637063a643)) = box11135_15_gram24_run0 := by decide +kernel

private def box11135_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram24_run0.bind (run row11135Orientation.signs 5 0xb1a2a172ba52a142b271))).map Grid.toRows)
private def box11135_15_gram24_run32 : Option (Grid 12) := box11135_15_gram24_run32Rows.map Grid.ofRows
private theorem box11135_15_gram24_run32_eq : (box11135_15_gram24_run0.bind (run row11135Orientation.signs 5 0xb1a2a172ba52a142b271)) = box11135_15_gram24_run32 := by decide +kernel

private theorem box11135_15_gram24_run : box11135_15_gram22_right.bind (run row11135Orientation.signs 37 0xb1a2a172ba52a142b271b186a2b5b2a58694ba647183876372638643a243b27187302130b498b9a7b6a7b4a7a3978496b986b186a2b58694ba64a964976493643264846374637063a643) = box11135_15_gram24_run32 :=
  run_from_eq row11135Orientation.signs 32 5 0xb1a2a172ba52a142b271b186a2b5b2a58694ba647183876372638643a243b27187302130b498b9a7b6a7b4a7a3978496b986b186a2b58694ba64a964976493643264846374637063a643 box11135_15_gram24_run0_eq (box11135_15_gram24_run32_eq)

def box11135_15_gram24 : Tree 12 := .close 37 0xb1a2a172ba52a142b271b186a2b5b2a58694ba647183876372638643a243b27187302130b498b9a7b6a7b4a7a3978496b986b186a2b58694ba64a964976493643264846374637063a643
private theorem box11135_15_gram24_checked : box11135_15_gram24.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram24_run (by decide +kernel)

def box11135_15_gram22 : Tree 12 := .split 174 0xb486b186b265869454a3b1425142652153208496b26550b4869454a3b0525142b271652153208496b486b186b26550b4869454a372634263b05251427132b27165212130532032108496b486b18650b4869454a35320b098849650b4869454a372639072b05251427132b2712130532032108496b486b18650b4869454a3726370639243213053203210b0988496b48650b4869454a39072b052b14271326032213053203210b0988496b486b26550b4869454a3726342637063924365b29072b0526032b271213053203210b09851b68496b486b186b26550b4869454a3726342637063924365b29072b052b14271326032b271213053203210b098b6a78496b486b186b26586946194ba647263706392439143904365b291629062b1425142b042504271326032b2712130b498b9a7b6a7b4a78496b986b186b26586946194ba64a964976493649264326474634263a6439243914365b2b2714031 3 6 (130191686572094) box11135_15_gram23 box11135_15_gram24
private theorem box11135_15_gram22_checked : box11135_15_gram22.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box11135_15_gram22_run box11135_15_gram22_left_eq box11135_15_gram22_right_eq box11135_15_gram23_checked box11135_15_gram24_checked

private def box11135_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram21_right.bind (run row11135Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box11135_15_gram25_run0 : Option (Grid 12) := box11135_15_gram25_run0Rows.map Grid.ofRows
private theorem box11135_15_gram25_run0_eq : (box11135_15_gram21_right.bind (run row11135Orientation.signs 2 0x43204031)) = box11135_15_gram25_run0 := by decide +kernel

private theorem box11135_15_gram25_run : box11135_15_gram21_right.bind (run row11135Orientation.signs 2 0x43204031) = box11135_15_gram25_run0 :=
  box11135_15_gram25_run0_eq

def box11135_15_gram25 : Tree 12 := .close 2 0x43204031
private theorem box11135_15_gram25_checked : box11135_15_gram25.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram25_run (by decide +kernel)

def box11135_15_gram21 : Tree 12 := .split 57 0x8496b14221303210b6a7b4868694ba64726321303210b498b9a7b6a7b4a784968694ba6421303210b498b9a7b4a78496b9868694ba64b498b9a78496b9868694ba64b483b4a78496869484968694b1837463743221308496b386ba658694a9649364536432648463546372638163a6433261 3 4 (40123817855951) box11135_15_gram22 box11135_15_gram25
private theorem box11135_15_gram21_checked : box11135_15_gram21.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box11135_15_gram21_run box11135_15_gram21_left_eq box11135_15_gram21_right_eq box11135_15_gram22_checked box11135_15_gram25_checked

def box11135_15_gram17 : Tree 12 := .split 2 0x53623210 3 6 (124623214055538) box11135_15_gram18 box11135_15_gram21
private theorem box11135_15_gram17_checked : box11135_15_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box11135_15_gram17_run box11135_15_gram17_left_eq box11135_15_gram17_right_eq box11135_15_gram18_checked box11135_15_gram21_checked

private def box11135_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_15_gram26_run0 : Option (Grid 12) := box11135_15_gram26_run0Rows.map Grid.ofRows
private theorem box11135_15_gram26_run0_eq : (box11135_15_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_15_gram26_run0 := by decide +kernel

private theorem box11135_15_gram26_run : box11135_15_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_15_gram26_run0 :=
  box11135_15_gram26_run0_eq

def box11135_15_gram26 : Tree 12 := .close 3 0x432032644031
private theorem box11135_15_gram26_checked : box11135_15_gram26.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram26_run (by decide +kernel)

def box11135_15_gram16 : Tree 12 := .split 0 0x0 3 4 (50371263758300) box11135_15_gram17 box11135_15_gram26
private theorem box11135_15_gram16_checked : box11135_15_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box11135_15_gram16_run box11135_15_gram16_left_eq box11135_15_gram16_right_eq box11135_15_gram17_checked box11135_15_gram26_checked

private def box11135_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram15_right.bind (run row11135Orientation.signs 7 0x8496869484968694849686948463))).map Grid.toRows)
private def box11135_15_gram27_run0 : Option (Grid 12) := box11135_15_gram27_run0Rows.map Grid.ofRows
private theorem box11135_15_gram27_run0_eq : (box11135_15_gram15_right.bind (run row11135Orientation.signs 7 0x8496869484968694849686948463)) = box11135_15_gram27_run0 := by decide +kernel

private theorem box11135_15_gram27_run : box11135_15_gram15_right.bind (run row11135Orientation.signs 7 0x8496869484968694849686948463) = box11135_15_gram27_run0 :=
  box11135_15_gram27_run0_eq

def box11135_15_gram27 : Tree 12 := .close 7 0x8496869484968694849686948463
private theorem box11135_15_gram27_checked : box11135_15_gram27.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram27_run (by decide +kernel)

def box11135_15_gram15 : Tree 12 := .split 0 0x0 3 6 (135760159088651) box11135_15_gram16 box11135_15_gram27
private theorem box11135_15_gram15_checked : box11135_15_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_15_gram15_run box11135_15_gram15_left_eq box11135_15_gram15_right_eq box11135_15_gram16_checked box11135_15_gram27_checked

private def box11135_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_15_gram14_right.bind (run row11135Orientation.signs 3 0x326443623241))).map Grid.toRows)
private def box11135_15_gram28_run0 : Option (Grid 12) := box11135_15_gram28_run0Rows.map Grid.ofRows
private theorem box11135_15_gram28_run0_eq : (box11135_15_gram14_right.bind (run row11135Orientation.signs 3 0x326443623241)) = box11135_15_gram28_run0 := by decide +kernel

private theorem box11135_15_gram28_run : box11135_15_gram14_right.bind (run row11135Orientation.signs 3 0x326443623241) = box11135_15_gram28_run0 :=
  box11135_15_gram28_run0_eq

def box11135_15_gram28 : Tree 12 := .close 3 0x326443623241
private theorem box11135_15_gram28_checked : box11135_15_gram28.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_15_gram28_run (by decide +kernel)

def box11135_15_gram14 : Tree 12 := .split 9 0x213032102130321021308496b38632618631 3 4 (70866155562998) box11135_15_gram15 box11135_15_gram28
private theorem box11135_15_gram14_checked : box11135_15_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_15_gram14_run box11135_15_gram14_left_eq box11135_15_gram14_right_eq box11135_15_gram15_checked box11135_15_gram28_checked

def box11135_15_gram0 : Tree 12 := .split 4 0xb26565b2b2657261 3 6 (113486269022425) box11135_15_gram1 box11135_15_gram14
private theorem box11135_15_gram0_checked : box11135_15_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_15_start = true :=
  Tree.checkToFrom_split_eq box11135_15_gram0_run box11135_15_gram0_left_eq box11135_15_gram0_right_eq box11135_15_gram1_checked box11135_15_gram14_checked

def box11135_15 : CoherenceTree 12 := .box box11135_15_gram0

theorem box11135_15_checked : box11135_15.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11135_15_gram0)
    box11135_15_start_eq box11135_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
