module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (198086519524310, 198516384590305)))).map Grid.toRows)
private def box34449_9_start : Option (Grid 11) := box34449_9_startRows.map Grid.ofRows
private theorem box34449_9_start_eq : (some (angleStart row34449Pattern row34449Cuts (198086519524310, 198516384590305))) = box34449_9_start := by decide +kernel

private def box34449_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_start.bind (run row34449Orientation.signs 8 0x21303210213032107032213032102130))).map Grid.toRows)
private def box34449_9_gram0_run0 : Option (Grid 11) := box34449_9_gram0_run0Rows.map Grid.ofRows
private theorem box34449_9_gram0_run0_eq : (box34449_9_start.bind (run row34449Orientation.signs 8 0x21303210213032107032213032102130)) = box34449_9_gram0_run0 := by decide +kernel

private theorem box34449_9_gram0_run : box34449_9_start.bind (run row34449Orientation.signs 8 0x21303210213032107032213032102130) = box34449_9_gram0_run0 :=
  box34449_9_gram0_run0_eq

private def box34449_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram0_run0 0 0 1 9 (97923039720421) false).map Grid.toRows)
private def box34449_9_gram0_left : Option (Grid 11) := box34449_9_gram0_leftRows.map Grid.ofRows
private theorem box34449_9_gram0_left_eq : splitChild? row34449Orientation.signs box34449_9_gram0_run0 0 0 1 9 (97923039720421) false = box34449_9_gram0_left := by decide +kernel

private def box34449_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram0_run0 0 0 1 9 (97923039720421) true).map Grid.toRows)
private def box34449_9_gram0_right : Option (Grid 11) := box34449_9_gram0_rightRows.map Grid.ofRows
private theorem box34449_9_gram0_right_eq : splitChild? row34449Orientation.signs box34449_9_gram0_run0 0 0 1 9 (97923039720421) true = box34449_9_gram0_right := by decide +kernel

private theorem box34449_9_gram1_run : box34449_9_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_9_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_9_gram0_left

private def box34449_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram0_left 0 0 3 9 (-97923039720422) false).map Grid.toRows)
private def box34449_9_gram1_left : Option (Grid 11) := box34449_9_gram1_leftRows.map Grid.ofRows
private theorem box34449_9_gram1_left_eq : splitChild? row34449Orientation.signs box34449_9_gram0_left 0 0 3 9 (-97923039720422) false = box34449_9_gram1_left := by decide +kernel

private def box34449_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram0_left 0 0 3 9 (-97923039720422) true).map Grid.toRows)
private def box34449_9_gram1_right : Option (Grid 11) := box34449_9_gram1_rightRows.map Grid.ofRows
private theorem box34449_9_gram1_right_eq : splitChild? row34449Orientation.signs box34449_9_gram0_left 0 0 3 9 (-97923039720422) true = box34449_9_gram1_right := by decide +kernel

private def box34449_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram1_left.bind (run row34449Orientation.signs 1 0x9043))).map Grid.toRows)
private def box34449_9_gram2_run0 : Option (Grid 11) := box34449_9_gram2_run0Rows.map Grid.ofRows
private theorem box34449_9_gram2_run0_eq : (box34449_9_gram1_left.bind (run row34449Orientation.signs 1 0x9043)) = box34449_9_gram2_run0 := by decide +kernel

private theorem box34449_9_gram2_run : box34449_9_gram1_left.bind (run row34449Orientation.signs 1 0x9043) = box34449_9_gram2_run0 :=
  box34449_9_gram2_run0_eq

private def box34449_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram2_run0 0 0 1 9 (47626367285479) false).map Grid.toRows)
private def box34449_9_gram2_left : Option (Grid 11) := box34449_9_gram2_leftRows.map Grid.ofRows
private theorem box34449_9_gram2_left_eq : splitChild? row34449Orientation.signs box34449_9_gram2_run0 0 0 1 9 (47626367285479) false = box34449_9_gram2_left := by decide +kernel

private def box34449_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram2_run0 0 0 1 9 (47626367285479) true).map Grid.toRows)
private def box34449_9_gram2_right : Option (Grid 11) := box34449_9_gram2_rightRows.map Grid.ofRows
private theorem box34449_9_gram2_right_eq : splitChild? row34449Orientation.signs box34449_9_gram2_run0 0 0 1 9 (47626367285479) true = box34449_9_gram2_right := by decide +kernel

private theorem box34449_9_gram3_run : box34449_9_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_9_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_9_gram2_left

private def box34449_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram2_left 0 0 3 9 (-148219712155364) false).map Grid.toRows)
private def box34449_9_gram3_left : Option (Grid 11) := box34449_9_gram3_leftRows.map Grid.ofRows
private theorem box34449_9_gram3_left_eq : splitChild? row34449Orientation.signs box34449_9_gram2_left 0 0 3 9 (-148219712155364) false = box34449_9_gram3_left := by decide +kernel

private def box34449_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram2_left 0 0 3 9 (-148219712155364) true).map Grid.toRows)
private def box34449_9_gram3_right : Option (Grid 11) := box34449_9_gram3_rightRows.map Grid.ofRows
private theorem box34449_9_gram3_right_eq : splitChild? row34449Orientation.signs box34449_9_gram2_left 0 0 3 9 (-148219712155364) true = box34449_9_gram3_right := by decide +kernel

private def box34449_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram3_left.bind (run row34449Orientation.signs 2 0x73988793))).map Grid.toRows)
private def box34449_9_gram4_run0 : Option (Grid 11) := box34449_9_gram4_run0Rows.map Grid.ofRows
private theorem box34449_9_gram4_run0_eq : (box34449_9_gram3_left.bind (run row34449Orientation.signs 2 0x73988793)) = box34449_9_gram4_run0 := by decide +kernel

private theorem box34449_9_gram4_run : box34449_9_gram3_left.bind (run row34449Orientation.signs 2 0x73988793) = box34449_9_gram4_run0 :=
  box34449_9_gram4_run0_eq

def box34449_9_gram4 : Tree 11 := .close 2 0x73988793
private theorem box34449_9_gram4_checked : box34449_9_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram4_run (by decide +kernel)

private theorem box34449_9_gram5_run : box34449_9_gram3_right.bind (run row34449Orientation.signs 0 0x0) = box34449_9_gram3_right :=
  run_from_zero row34449Orientation.signs 0 box34449_9_gram3_right

private def box34449_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram3_right 0 0 3 9 (-123071375937893) false).map Grid.toRows)
private def box34449_9_gram5_left : Option (Grid 11) := box34449_9_gram5_leftRows.map Grid.ofRows
private theorem box34449_9_gram5_left_eq : splitChild? row34449Orientation.signs box34449_9_gram3_right 0 0 3 9 (-123071375937893) false = box34449_9_gram5_left := by decide +kernel

private def box34449_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram3_right 0 0 3 9 (-123071375937893) true).map Grid.toRows)
private def box34449_9_gram5_right : Option (Grid 11) := box34449_9_gram5_rightRows.map Grid.ofRows
private theorem box34449_9_gram5_right_eq : splitChild? row34449Orientation.signs box34449_9_gram3_right 0 0 3 9 (-123071375937893) true = box34449_9_gram5_right := by decide +kernel

private def box34449_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram5_left.bind (run row34449Orientation.signs 8 0x9273968196a8a3988610857390738073a9536072768132708793759371437043a79873988793))).map Grid.toRows)
private def box34449_9_gram6_run0 : Option (Grid 11) := box34449_9_gram6_run0Rows.map Grid.ofRows
private theorem box34449_9_gram6_run0_eq : (box34449_9_gram5_left.bind (run row34449Orientation.signs 8 0x9273968196a8a3988610857390738073a9536072768132708793759371437043a79873988793)) = box34449_9_gram6_run0 := by decide +kernel

private def box34449_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram6_run0.bind (run row34449Orientation.signs 8 0x9273968196a8a3988610857390738073a95360727681))).map Grid.toRows)
private def box34449_9_gram6_run8 : Option (Grid 11) := box34449_9_gram6_run8Rows.map Grid.ofRows
private theorem box34449_9_gram6_run8_eq : (box34449_9_gram6_run0.bind (run row34449Orientation.signs 8 0x9273968196a8a3988610857390738073a95360727681)) = box34449_9_gram6_run8 := by decide +kernel

private def box34449_9_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram6_run8.bind (run row34449Orientation.signs 3 0x9273968196a8))).map Grid.toRows)
private def box34449_9_gram6_run16 : Option (Grid 11) := box34449_9_gram6_run16Rows.map Grid.ofRows
private theorem box34449_9_gram6_run16_eq : (box34449_9_gram6_run8.bind (run row34449Orientation.signs 3 0x9273968196a8)) = box34449_9_gram6_run16 := by decide +kernel

private theorem box34449_9_gram6_run : box34449_9_gram5_left.bind (run row34449Orientation.signs 19 0x9273968196a8a3988610857390738073a9536072768132708793759371437043a79873988793) = box34449_9_gram6_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x9273968196a8a3988610857390738073a9536072768132708793759371437043a79873988793 box34449_9_gram6_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x9273968196a8a3988610857390738073a95360727681 box34449_9_gram6_run8_eq (box34449_9_gram6_run16_eq))

private def box34449_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram6_run16 0 0 1 9 (22478031068008) false).map Grid.toRows)
private def box34449_9_gram6_left : Option (Grid 11) := box34449_9_gram6_leftRows.map Grid.ofRows
private theorem box34449_9_gram6_left_eq : splitChild? row34449Orientation.signs box34449_9_gram6_run16 0 0 1 9 (22478031068008) false = box34449_9_gram6_left := by decide +kernel

private def box34449_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram6_run16 0 0 1 9 (22478031068008) true).map Grid.toRows)
private def box34449_9_gram6_right : Option (Grid 11) := box34449_9_gram6_rightRows.map Grid.ofRows
private theorem box34449_9_gram6_right_eq : splitChild? row34449Orientation.signs box34449_9_gram6_run16 0 0 1 9 (22478031068008) true = box34449_9_gram6_right := by decide +kernel

private def box34449_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram6_left.bind (run row34449Orientation.signs 8 0x9073706276919681608171949674819394319031))).map Grid.toRows)
private def box34449_9_gram7_run0 : Option (Grid 11) := box34449_9_gram7_run0Rows.map Grid.ofRows
private theorem box34449_9_gram7_run0_eq : (box34449_9_gram6_left.bind (run row34449Orientation.signs 8 0x9073706276919681608171949674819394319031)) = box34449_9_gram7_run0 := by decide +kernel

private def box34449_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram7_run0.bind (run row34449Orientation.signs 2 0x90737062))).map Grid.toRows)
private def box34449_9_gram7_run8 : Option (Grid 11) := box34449_9_gram7_run8Rows.map Grid.ofRows
private theorem box34449_9_gram7_run8_eq : (box34449_9_gram7_run0.bind (run row34449Orientation.signs 2 0x90737062)) = box34449_9_gram7_run8 := by decide +kernel

private theorem box34449_9_gram7_run : box34449_9_gram6_left.bind (run row34449Orientation.signs 10 0x9073706276919681608171949674819394319031) = box34449_9_gram7_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x9073706276919681608171949674819394319031 box34449_9_gram7_run0_eq (box34449_9_gram7_run8_eq)

def box34449_9_gram7 : Tree 11 := .close 10 0x9073706276919681608171949674819394319031
private theorem box34449_9_gram7_checked : box34449_9_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram7_run (by decide +kernel)

private def box34449_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram6_right.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a16570649273967260727032608192613270213065a870649273a753607276813290a985719496747093859194319031))).map Grid.toRows)
private def box34449_9_gram8_run0 : Option (Grid 11) := box34449_9_gram8_run0Rows.map Grid.ofRows
private theorem box34449_9_gram8_run0_eq : (box34449_9_gram6_right.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a16570649273967260727032608192613270213065a870649273a753607276813290a985719496747093859194319031)) = box34449_9_gram8_run0 := by decide +kernel

private def box34449_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram8_run0.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a16570649273967260727032608192613270213065a870649273a75360727681))).map Grid.toRows)
private def box34449_9_gram8_run8 : Option (Grid 11) := box34449_9_gram8_run8Rows.map Grid.ofRows
private theorem box34449_9_gram8_run8_eq : (box34449_9_gram8_run0.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a16570649273967260727032608192613270213065a870649273a75360727681)) = box34449_9_gram8_run8 := by decide +kernel

private def box34449_9_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram8_run8.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a1657064927396726072703260819261))).map Grid.toRows)
private def box34449_9_gram8_run16 : Option (Grid 11) := box34449_9_gram8_run16Rows.map Grid.ofRows
private theorem box34449_9_gram8_run16_eq : (box34449_9_gram8_run8.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a1657064927396726072703260819261)) = box34449_9_gram8_run16 := by decide +kernel

private def box34449_9_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram8_run16.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195))).map Grid.toRows)
private def box34449_9_gram8_run24 : Option (Grid 11) := box34449_9_gram8_run24Rows.map Grid.ofRows
private theorem box34449_9_gram8_run24_eq : (box34449_9_gram8_run16.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195)) = box34449_9_gram8_run24 := by decide +kernel

private def box34449_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram8_run24.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a981))).map Grid.toRows)
private def box34449_9_gram8_run32 : Option (Grid 11) := box34449_9_gram8_run32Rows.map Grid.ofRows
private theorem box34449_9_gram8_run32_eq : (box34449_9_gram8_run24.bind (run row34449Orientation.signs 8 0x3120328782a62196a273927382739672a76286917691a291a981)) = box34449_9_gram8_run32 := by decide +kernel

private def box34449_9_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram8_run32.bind (run row34449Orientation.signs 5 0x3120328782a62196a273))).map Grid.toRows)
private def box34449_9_gram8_run40 : Option (Grid 11) := box34449_9_gram8_run40Rows.map Grid.ofRows
private theorem box34449_9_gram8_run40_eq : (box34449_9_gram8_run32.bind (run row34449Orientation.signs 5 0x3120328782a62196a273)) = box34449_9_gram8_run40 := by decide +kernel

private theorem box34449_9_gram8_run : box34449_9_gram6_right.bind (run row34449Orientation.signs 45 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a16570649273967260727032608192613270213065a870649273a753607276813290a985719496747093859194319031) = box34449_9_gram8_run40 :=
  run_from_eq row34449Orientation.signs 8 37 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a16570649273967260727032608192613270213065a870649273a753607276813290a985719496747093859194319031 box34449_9_gram8_run0_eq (run_from_eq row34449Orientation.signs 8 29 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a16570649273967260727032608192613270213065a870649273a75360727681 box34449_9_gram8_run8_eq (run_from_eq row34449Orientation.signs 8 21 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a1657064927396726072703260819261 box34449_9_gram8_run16_eq (run_from_eq row34449Orientation.signs 8 13 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195 box34449_9_gram8_run24_eq (run_from_eq row34449Orientation.signs 8 5 0x3120328782a62196a273927382739672a76286917691a291a981 box34449_9_gram8_run32_eq (box34449_9_gram8_run40_eq)))))

def box34449_9_gram8 : Tree 11 := .close 45 0x3120328782a62196a273927382739672a76286917691a291a9819261327096407640714071302130a195a16570649273967260727032608192613270213065a870649273a753607276813290a985719496747093859194319031
private theorem box34449_9_gram8_checked : box34449_9_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram8_run (by decide +kernel)

def box34449_9_gram6 : Tree 11 := .split 19 0x9273968196a8a3988610857390738073a9536072768132708793759371437043a79873988793 1 9 (22478031068008) box34449_9_gram7 box34449_9_gram8
private theorem box34449_9_gram6_checked : box34449_9_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram6_run box34449_9_gram6_left_eq box34449_9_gram6_right_eq box34449_9_gram7_checked box34449_9_gram8_checked

private def box34449_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram5_right.bind (run row34449Orientation.signs 8 0x9372926121303210219696747364927376919681967186713290764063407140213063109674706492739073607270327681327096409230719487937093907394319031))).map Grid.toRows)
private def box34449_9_gram9_run0 : Option (Grid 11) := box34449_9_gram9_run0Rows.map Grid.ofRows
private theorem box34449_9_gram9_run0_eq : (box34449_9_gram5_right.bind (run row34449Orientation.signs 8 0x9372926121303210219696747364927376919681967186713290764063407140213063109674706492739073607270327681327096409230719487937093907394319031)) = box34449_9_gram9_run0 := by decide +kernel

private def box34449_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram9_run0.bind (run row34449Orientation.signs 8 0x93729261213032102196967473649273769196819671867132907640634071402130631096747064927390736072703276813270))).map Grid.toRows)
private def box34449_9_gram9_run8 : Option (Grid 11) := box34449_9_gram9_run8Rows.map Grid.ofRows
private theorem box34449_9_gram9_run8_eq : (box34449_9_gram9_run0.bind (run row34449Orientation.signs 8 0x93729261213032102196967473649273769196819671867132907640634071402130631096747064927390736072703276813270)) = box34449_9_gram9_run8 := by decide +kernel

private def box34449_9_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram9_run8.bind (run row34449Orientation.signs 8 0x937292612130321021969674736492737691968196718671329076406340714021306310))).map Grid.toRows)
private def box34449_9_gram9_run16 : Option (Grid 11) := box34449_9_gram9_run16Rows.map Grid.ofRows
private theorem box34449_9_gram9_run16_eq : (box34449_9_gram9_run8.bind (run row34449Orientation.signs 8 0x937292612130321021969674736492737691968196718671329076406340714021306310)) = box34449_9_gram9_run16 := by decide +kernel

private def box34449_9_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram9_run16.bind (run row34449Orientation.signs 8 0x9372926121303210219696747364927376919681))).map Grid.toRows)
private def box34449_9_gram9_run24 : Option (Grid 11) := box34449_9_gram9_run24Rows.map Grid.ofRows
private theorem box34449_9_gram9_run24_eq : (box34449_9_gram9_run16.bind (run row34449Orientation.signs 8 0x9372926121303210219696747364927376919681)) = box34449_9_gram9_run24 := by decide +kernel

private def box34449_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram9_run24.bind (run row34449Orientation.signs 2 0x93729261))).map Grid.toRows)
private def box34449_9_gram9_run32 : Option (Grid 11) := box34449_9_gram9_run32Rows.map Grid.ofRows
private theorem box34449_9_gram9_run32_eq : (box34449_9_gram9_run24.bind (run row34449Orientation.signs 2 0x93729261)) = box34449_9_gram9_run32 := by decide +kernel

private theorem box34449_9_gram9_run : box34449_9_gram5_right.bind (run row34449Orientation.signs 34 0x9372926121303210219696747364927376919681967186713290764063407140213063109674706492739073607270327681327096409230719487937093907394319031) = box34449_9_gram9_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0x9372926121303210219696747364927376919681967186713290764063407140213063109674706492739073607270327681327096409230719487937093907394319031 box34449_9_gram9_run0_eq (run_from_eq row34449Orientation.signs 8 18 0x93729261213032102196967473649273769196819671867132907640634071402130631096747064927390736072703276813270 box34449_9_gram9_run8_eq (run_from_eq row34449Orientation.signs 8 10 0x937292612130321021969674736492737691968196718671329076406340714021306310 box34449_9_gram9_run16_eq (run_from_eq row34449Orientation.signs 8 2 0x9372926121303210219696747364927376919681 box34449_9_gram9_run24_eq (box34449_9_gram9_run32_eq))))

def box34449_9_gram9 : Tree 11 := .close 34 0x9372926121303210219696747364927376919681967186713290764063407140213063109674706492739073607270327681327096409230719487937093907394319031
private theorem box34449_9_gram9_checked : box34449_9_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram9_run (by decide +kernel)

def box34449_9_gram5 : Tree 11 := .split 0 0x0 3 9 (-123071375937893) box34449_9_gram6 box34449_9_gram9
private theorem box34449_9_gram5_checked : box34449_9_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram5_run box34449_9_gram5_left_eq box34449_9_gram5_right_eq box34449_9_gram6_checked box34449_9_gram9_checked

def box34449_9_gram3 : Tree 11 := .split 0 0x0 3 9 (-148219712155364) box34449_9_gram4 box34449_9_gram5
private theorem box34449_9_gram3_checked : box34449_9_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram3_run box34449_9_gram3_left_eq box34449_9_gram3_right_eq box34449_9_gram4_checked box34449_9_gram5_checked

private def box34449_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_9_gram10_run0 : Option (Grid 11) := box34449_9_gram10_run0Rows.map Grid.ofRows
private theorem box34449_9_gram10_run0_eq : (box34449_9_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_9_gram10_run0 := by decide +kernel

private theorem box34449_9_gram10_run : box34449_9_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_9_gram10_run0 :=
  box34449_9_gram10_run0_eq

private def box34449_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram10_run0 0 0 3 9 (-137510844558512) false).map Grid.toRows)
private def box34449_9_gram10_left : Option (Grid 11) := box34449_9_gram10_leftRows.map Grid.ofRows
private theorem box34449_9_gram10_left_eq : splitChild? row34449Orientation.signs box34449_9_gram10_run0 0 0 3 9 (-137510844558512) false = box34449_9_gram10_left := by decide +kernel

private def box34449_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram10_run0 0 0 3 9 (-137510844558512) true).map Grid.toRows)
private def box34449_9_gram10_right : Option (Grid 11) := box34449_9_gram10_rightRows.map Grid.ofRows
private theorem box34449_9_gram10_right_eq : splitChild? row34449Orientation.signs box34449_9_gram10_run0 0 0 3 9 (-137510844558512) true = box34449_9_gram10_right := by decide +kernel

private def box34449_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram10_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681904132709387879394738473714370437398))).map Grid.toRows)
private def box34449_9_gram11_run0 : Option (Grid 11) := box34449_9_gram11_run0Rows.map Grid.ofRows
private theorem box34449_9_gram11_run0_eq : (box34449_9_gram10_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681904132709387879394738473714370437398)) = box34449_9_gram11_run0 := by decide +kernel

private def box34449_9_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram11_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041))).map Grid.toRows)
private def box34449_9_gram11_run8 : Option (Grid 11) := box34449_9_gram11_run8Rows.map Grid.ofRows
private theorem box34449_9_gram11_run8_eq : (box34449_9_gram11_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041)) = box34449_9_gram11_run8 := by decide +kernel

private def box34449_9_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram11_run8.bind (run row34449Orientation.signs 1 0x8064))).map Grid.toRows)
private def box34449_9_gram11_run16 : Option (Grid 11) := box34449_9_gram11_run16Rows.map Grid.ofRows
private theorem box34449_9_gram11_run16_eq : (box34449_9_gram11_run8.bind (run row34449Orientation.signs 1 0x8064)) = box34449_9_gram11_run16 := by decide +kernel

private theorem box34449_9_gram11_run : box34449_9_gram10_left.bind (run row34449Orientation.signs 17 0x80648093907386436372607284917681904132709387879394738473714370437398) = box34449_9_gram11_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x80648093907386436372607284917681904132709387879394738473714370437398 box34449_9_gram11_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x806480939073864363726072849176819041 box34449_9_gram11_run8_eq (box34449_9_gram11_run16_eq))

def box34449_9_gram11 : Tree 11 := .close 17 0x80648093907386436372607284917681904132709387879394738473714370437398
private theorem box34449_9_gram11_checked : box34449_9_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram11_run (by decide +kernel)

private def box34449_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram10_right.bind (run row34449Orientation.signs 4 0x8573768187937593))).map Grid.toRows)
private def box34449_9_gram12_run0 : Option (Grid 11) := box34449_9_gram12_run0Rows.map Grid.ofRows
private theorem box34449_9_gram12_run0_eq : (box34449_9_gram10_right.bind (run row34449Orientation.signs 4 0x8573768187937593)) = box34449_9_gram12_run0 := by decide +kernel

private theorem box34449_9_gram12_run : box34449_9_gram10_right.bind (run row34449Orientation.signs 4 0x8573768187937593) = box34449_9_gram12_run0 :=
  box34449_9_gram12_run0_eq

private def box34449_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram12_run0 0 0 1 9 (72774703502950) false).map Grid.toRows)
private def box34449_9_gram12_left : Option (Grid 11) := box34449_9_gram12_leftRows.map Grid.ofRows
private theorem box34449_9_gram12_left_eq : splitChild? row34449Orientation.signs box34449_9_gram12_run0 0 0 1 9 (72774703502950) false = box34449_9_gram12_left := by decide +kernel

private def box34449_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram12_run0 0 0 1 9 (72774703502950) true).map Grid.toRows)
private def box34449_9_gram12_right : Option (Grid 11) := box34449_9_gram12_rightRows.map Grid.ofRows
private theorem box34449_9_gram12_right_eq : splitChild? row34449Orientation.signs box34449_9_gram12_run0 0 0 1 9 (72774703502950) true = box34449_9_gram12_right := by decide +kernel

private def box34449_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram12_left.bind (run row34449Orientation.signs 2 0xa9858591))).map Grid.toRows)
private def box34449_9_gram13_run0 : Option (Grid 11) := box34449_9_gram13_run0Rows.map Grid.ofRows
private theorem box34449_9_gram13_run0_eq : (box34449_9_gram12_left.bind (run row34449Orientation.signs 2 0xa9858591)) = box34449_9_gram13_run0 := by decide +kernel

private theorem box34449_9_gram13_run : box34449_9_gram12_left.bind (run row34449Orientation.signs 2 0xa9858591) = box34449_9_gram13_run0 :=
  box34449_9_gram13_run0_eq

private def box34449_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram13_run0 0 0 3 9 (-117716942139467) false).map Grid.toRows)
private def box34449_9_gram13_left : Option (Grid 11) := box34449_9_gram13_leftRows.map Grid.ofRows
private theorem box34449_9_gram13_left_eq : splitChild? row34449Orientation.signs box34449_9_gram13_run0 0 0 3 9 (-117716942139467) false = box34449_9_gram13_left := by decide +kernel

private def box34449_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram13_run0 0 0 3 9 (-117716942139467) true).map Grid.toRows)
private def box34449_9_gram13_right : Option (Grid 11) := box34449_9_gram13_rightRows.map Grid.ofRows
private theorem box34449_9_gram13_right_eq : splitChild? row34449Orientation.signs box34449_9_gram13_run0 0 0 3 9 (-117716942139467) true = box34449_9_gram13_right := by decide +kernel

private def box34449_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram13_left.bind (run row34449Orientation.signs 8 0x968196a8869196a89672869196a8a3989273a953967286703270607276818793714370436081a798a398739880939273904194319031))).map Grid.toRows)
private def box34449_9_gram14_run0 : Option (Grid 11) := box34449_9_gram14_run0Rows.map Grid.ofRows
private theorem box34449_9_gram14_run0_eq : (box34449_9_gram13_left.bind (run row34449Orientation.signs 8 0x968196a8869196a89672869196a8a3989273a953967286703270607276818793714370436081a798a398739880939273904194319031)) = box34449_9_gram14_run0 := by decide +kernel

private def box34449_9_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram14_run0.bind (run row34449Orientation.signs 8 0x968196a8869196a89672869196a8a3989273a953967286703270607276818793714370436081))).map Grid.toRows)
private def box34449_9_gram14_run8 : Option (Grid 11) := box34449_9_gram14_run8Rows.map Grid.ofRows
private theorem box34449_9_gram14_run8_eq : (box34449_9_gram14_run0.bind (run row34449Orientation.signs 8 0x968196a8869196a89672869196a8a3989273a953967286703270607276818793714370436081)) = box34449_9_gram14_run8 := by decide +kernel

private def box34449_9_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram14_run8.bind (run row34449Orientation.signs 8 0x968196a8869196a89672869196a8a3989273a9539672))).map Grid.toRows)
private def box34449_9_gram14_run16 : Option (Grid 11) := box34449_9_gram14_run16Rows.map Grid.ofRows
private theorem box34449_9_gram14_run16_eq : (box34449_9_gram14_run8.bind (run row34449Orientation.signs 8 0x968196a8869196a89672869196a8a3989273a9539672)) = box34449_9_gram14_run16 := by decide +kernel

private def box34449_9_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram14_run16.bind (run row34449Orientation.signs 3 0x968196a88691))).map Grid.toRows)
private def box34449_9_gram14_run24 : Option (Grid 11) := box34449_9_gram14_run24Rows.map Grid.ofRows
private theorem box34449_9_gram14_run24_eq : (box34449_9_gram14_run16.bind (run row34449Orientation.signs 3 0x968196a88691)) = box34449_9_gram14_run24 := by decide +kernel

private theorem box34449_9_gram14_run : box34449_9_gram13_left.bind (run row34449Orientation.signs 27 0x968196a8869196a89672869196a8a3989273a953967286703270607276818793714370436081a798a398739880939273904194319031) = box34449_9_gram14_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x968196a8869196a89672869196a8a3989273a953967286703270607276818793714370436081a798a398739880939273904194319031 box34449_9_gram14_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x968196a8869196a89672869196a8a3989273a953967286703270607276818793714370436081 box34449_9_gram14_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x968196a8869196a89672869196a8a3989273a9539672 box34449_9_gram14_run16_eq (box34449_9_gram14_run24_eq)))

private def box34449_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram14_run24 0 0 1 9 (60200535394214) false).map Grid.toRows)
private def box34449_9_gram14_left : Option (Grid 11) := box34449_9_gram14_leftRows.map Grid.ofRows
private theorem box34449_9_gram14_left_eq : splitChild? row34449Orientation.signs box34449_9_gram14_run24 0 0 1 9 (60200535394214) false = box34449_9_gram14_left := by decide +kernel

private def box34449_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram14_run24 0 0 1 9 (60200535394214) true).map Grid.toRows)
private def box34449_9_gram14_right : Option (Grid 11) := box34449_9_gram14_rightRows.map Grid.ofRows
private theorem box34449_9_gram14_right_eq : splitChild? row34449Orientation.signs box34449_9_gram14_run24 0 0 1 9 (60200535394214) true = box34449_9_gram14_right := by decide +kernel

private def box34449_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram14_left.bind (run row34449Orientation.signs 7 0x7064607270627691719496749431))).map Grid.toRows)
private def box34449_9_gram15_run0 : Option (Grid 11) := box34449_9_gram15_run0Rows.map Grid.ofRows
private theorem box34449_9_gram15_run0_eq : (box34449_9_gram14_left.bind (run row34449Orientation.signs 7 0x7064607270627691719496749431)) = box34449_9_gram15_run0 := by decide +kernel

private theorem box34449_9_gram15_run : box34449_9_gram14_left.bind (run row34449Orientation.signs 7 0x7064607270627691719496749431) = box34449_9_gram15_run0 :=
  box34449_9_gram15_run0_eq

def box34449_9_gram15 : Tree 11 := .close 7 0x7064607270627691719496749431
private theorem box34449_9_gram15_checked : box34449_9_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram15_run (by decide +kernel)

private def box34449_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram14_right.bind (run row34449Orientation.signs 8 0x71807062608180938591659190419431))).map Grid.toRows)
private def box34449_9_gram16_run0 : Option (Grid 11) := box34449_9_gram16_run0Rows.map Grid.ofRows
private theorem box34449_9_gram16_run0_eq : (box34449_9_gram14_right.bind (run row34449Orientation.signs 8 0x71807062608180938591659190419431)) = box34449_9_gram16_run0 := by decide +kernel

private theorem box34449_9_gram16_run : box34449_9_gram14_right.bind (run row34449Orientation.signs 8 0x71807062608180938591659190419431) = box34449_9_gram16_run0 :=
  box34449_9_gram16_run0_eq

private def box34449_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram16_run0 0 0 3 9 (-127613893348990) false).map Grid.toRows)
private def box34449_9_gram16_left : Option (Grid 11) := box34449_9_gram16_leftRows.map Grid.ofRows
private theorem box34449_9_gram16_left_eq : splitChild? row34449Orientation.signs box34449_9_gram16_run0 0 0 3 9 (-127613893348990) false = box34449_9_gram16_left := by decide +kernel

private def box34449_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram16_run0 0 0 3 9 (-127613893348990) true).map Grid.toRows)
private def box34449_9_gram16_right : Option (Grid 11) := box34449_9_gram16_rightRows.map Grid.ofRows
private theorem box34449_9_gram16_right_eq : splitChild? row34449Orientation.signs box34449_9_gram16_run0 0 0 3 9 (-127613893348990) true = box34449_9_gram16_right := by decide +kernel

private def box34449_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram16_left.bind (run row34449Orientation.signs 8 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a261429086703270216071407598a3987398a19560949674a764879380937093a953a4535491639194319031))).map Grid.toRows)
private def box34449_9_gram17_run0 : Option (Grid 11) := box34449_9_gram17_run0Rows.map Grid.ofRows
private theorem box34449_9_gram17_run0_eq : (box34449_9_gram16_left.bind (run row34449Orientation.signs 8 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a261429086703270216071407598a3987398a19560949674a764879380937093a953a4535491639194319031)) = box34449_9_gram17_run0 := by decide +kernel

private def box34449_9_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram17_run0.bind (run row34449Orientation.signs 8 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a261429086703270216071407598a3987398a19560949674a7648793))).map Grid.toRows)
private def box34449_9_gram17_run8 : Option (Grid 11) := box34449_9_gram17_run8Rows.map Grid.ofRows
private theorem box34449_9_gram17_run8_eq : (box34449_9_gram17_run0.bind (run row34449Orientation.signs 8 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a261429086703270216071407598a3987398a19560949674a7648793)) = box34449_9_gram17_run8 := by decide +kernel

private def box34449_9_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram17_run8.bind (run row34449Orientation.signs 8 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a26142908670327021607140))).map Grid.toRows)
private def box34449_9_gram17_run16 : Option (Grid 11) := box34449_9_gram17_run16Rows.map Grid.ofRows
private theorem box34449_9_gram17_run16_eq : (box34449_9_gram17_run8.bind (run row34449Orientation.signs 8 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a26142908670327021607140)) = box34449_9_gram17_run16 := by decide +kernel

private def box34449_9_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram17_run16.bind (run row34449Orientation.signs 8 0x8420821082a642a621a6617476a38093a27382739073a753a45371437062))).map Grid.toRows)
private def box34449_9_gram17_run24 : Option (Grid 11) := box34449_9_gram17_run24Rows.map Grid.ofRows
private theorem box34449_9_gram17_run24_eq : (box34449_9_gram17_run16.bind (run row34449Orientation.signs 8 0x8420821082a642a621a6617476a38093a27382739073a753a45371437062)) = box34449_9_gram17_run24 := by decide +kernel

private def box34449_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram17_run24.bind (run row34449Orientation.signs 7 0x8420821082a642a621a6617476a3))).map Grid.toRows)
private def box34449_9_gram17_run32 : Option (Grid 11) := box34449_9_gram17_run32Rows.map Grid.ofRows
private theorem box34449_9_gram17_run32_eq : (box34449_9_gram17_run24.bind (run row34449Orientation.signs 7 0x8420821082a642a621a6617476a3)) = box34449_9_gram17_run32 := by decide +kernel

private theorem box34449_9_gram17_run : box34449_9_gram16_left.bind (run row34449Orientation.signs 39 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a261429086703270216071407598a3987398a19560949674a764879380937093a953a4535491639194319031) = box34449_9_gram17_run32 :=
  run_from_eq row34449Orientation.signs 8 31 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a261429086703270216071407598a3987398a19560949674a764879380937093a953a4535491639194319031 box34449_9_gram17_run0_eq (run_from_eq row34449Orientation.signs 8 23 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a261429086703270216071407598a3987398a19560949674a7648793 box34449_9_gram17_run8_eq (run_from_eq row34449Orientation.signs 8 15 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a26142908670327021607140 box34449_9_gram17_run16_eq (run_from_eq row34449Orientation.signs 8 7 0x8420821082a642a621a6617476a38093a27382739073a753a45371437062 box34449_9_gram17_run24_eq (box34449_9_gram17_run32_eq))))

def box34449_9_gram17 : Tree 11 := .close 39 0x8420821082a642a621a6617476a38093a27382739073a753a4537143706276816081a261429086703270216071407598a3987398a19560949674a764879380937093a953a4535491639194319031
private theorem box34449_9_gram17_checked : box34449_9_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram17_run (by decide +kernel)

private def box34449_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram16_right.bind (run row34449Orientation.signs 8 0x91a661a5a195a165967465747593a953549153919431))).map Grid.toRows)
private def box34449_9_gram18_run0 : Option (Grid 11) := box34449_9_gram18_run0Rows.map Grid.ofRows
private theorem box34449_9_gram18_run0_eq : (box34449_9_gram16_right.bind (run row34449Orientation.signs 8 0x91a661a5a195a165967465747593a953549153919431)) = box34449_9_gram18_run0 := by decide +kernel

private def box34449_9_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram18_run0.bind (run row34449Orientation.signs 3 0x91a661a5a195))).map Grid.toRows)
private def box34449_9_gram18_run8 : Option (Grid 11) := box34449_9_gram18_run8Rows.map Grid.ofRows
private theorem box34449_9_gram18_run8_eq : (box34449_9_gram18_run0.bind (run row34449Orientation.signs 3 0x91a661a5a195)) = box34449_9_gram18_run8 := by decide +kernel

private theorem box34449_9_gram18_run : box34449_9_gram16_right.bind (run row34449Orientation.signs 11 0x91a661a5a195a165967465747593a953549153919431) = box34449_9_gram18_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x91a661a5a195a165967465747593a953549153919431 box34449_9_gram18_run0_eq (box34449_9_gram18_run8_eq)

def box34449_9_gram18 : Tree 11 := .close 11 0x91a661a5a195a165967465747593a953549153919431
private theorem box34449_9_gram18_checked : box34449_9_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram18_run (by decide +kernel)

def box34449_9_gram16 : Tree 11 := .split 8 0x71807062608180938591659190419431 3 9 (-127613893348990) box34449_9_gram17 box34449_9_gram18
private theorem box34449_9_gram16_checked : box34449_9_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram16_run box34449_9_gram16_left_eq box34449_9_gram16_right_eq box34449_9_gram17_checked box34449_9_gram18_checked

def box34449_9_gram14 : Tree 11 := .split 27 0x968196a8869196a89672869196a8a3989273a953967286703270607276818793714370436081a798a398739880939273904194319031 1 9 (60200535394214) box34449_9_gram15 box34449_9_gram16
private theorem box34449_9_gram14_checked : box34449_9_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram14_run box34449_9_gram14_left_eq box34449_9_gram14_right_eq box34449_9_gram15_checked box34449_9_gram16_checked

private def box34449_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram13_right.bind (run row34449Orientation.signs 8 0x762060747064607276919681867196407194967487938193709394319031))).map Grid.toRows)
private def box34449_9_gram19_run0 : Option (Grid 11) := box34449_9_gram19_run0Rows.map Grid.ofRows
private theorem box34449_9_gram19_run0_eq : (box34449_9_gram13_right.bind (run row34449Orientation.signs 8 0x762060747064607276919681867196407194967487938193709394319031)) = box34449_9_gram19_run0 := by decide +kernel

private def box34449_9_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram19_run0.bind (run row34449Orientation.signs 7 0x7620607470646072769196818671))).map Grid.toRows)
private def box34449_9_gram19_run8 : Option (Grid 11) := box34449_9_gram19_run8Rows.map Grid.ofRows
private theorem box34449_9_gram19_run8_eq : (box34449_9_gram19_run0.bind (run row34449Orientation.signs 7 0x7620607470646072769196818671)) = box34449_9_gram19_run8 := by decide +kernel

private theorem box34449_9_gram19_run : box34449_9_gram13_right.bind (run row34449Orientation.signs 15 0x762060747064607276919681867196407194967487938193709394319031) = box34449_9_gram19_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x762060747064607276919681867196407194967487938193709394319031 box34449_9_gram19_run0_eq (box34449_9_gram19_run8_eq)

def box34449_9_gram19 : Tree 11 := .close 15 0x762060747064607276919681867196407194967487938193709394319031
private theorem box34449_9_gram19_checked : box34449_9_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram19_run (by decide +kernel)

def box34449_9_gram13 : Tree 11 := .split 2 0xa9858591 3 9 (-117716942139467) box34449_9_gram14 box34449_9_gram19
private theorem box34449_9_gram13_checked : box34449_9_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram13_run box34449_9_gram13_left_eq box34449_9_gram13_right_eq box34449_9_gram14_checked box34449_9_gram19_checked

private def box34449_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram12_right.bind (run row34449Orientation.signs 2 0xa9858591))).map Grid.toRows)
private def box34449_9_gram20_run0 : Option (Grid 11) := box34449_9_gram20_run0Rows.map Grid.ofRows
private theorem box34449_9_gram20_run0_eq : (box34449_9_gram12_right.bind (run row34449Orientation.signs 2 0xa9858591)) = box34449_9_gram20_run0 := by decide +kernel

private theorem box34449_9_gram20_run : box34449_9_gram12_right.bind (run row34449Orientation.signs 2 0xa9858591) = box34449_9_gram20_run0 :=
  box34449_9_gram20_run0_eq

private def box34449_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram20_run0 0 0 3 9 (-117716942139467) false).map Grid.toRows)
private def box34449_9_gram20_left : Option (Grid 11) := box34449_9_gram20_leftRows.map Grid.ofRows
private theorem box34449_9_gram20_left_eq : splitChild? row34449Orientation.signs box34449_9_gram20_run0 0 0 3 9 (-117716942139467) false = box34449_9_gram20_left := by decide +kernel

private def box34449_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram20_run0 0 0 3 9 (-117716942139467) true).map Grid.toRows)
private def box34449_9_gram20_right : Option (Grid 11) := box34449_9_gram20_rightRows.map Grid.ofRows
private theorem box34449_9_gram20_right_eq : splitChild? row34449Orientation.signs box34449_9_gram20_run0 0 0 3 9 (-117716942139467) true = box34449_9_gram20_right := by decide +kernel

private def box34449_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram20_left.bind (run row34449Orientation.signs 8 0x96a8a3987180867060727062768132708793a953714370436081a798a398739880939273a95390419431))).map Grid.toRows)
private def box34449_9_gram21_run0 : Option (Grid 11) := box34449_9_gram21_run0Rows.map Grid.ofRows
private theorem box34449_9_gram21_run0_eq : (box34449_9_gram20_left.bind (run row34449Orientation.signs 8 0x96a8a3987180867060727062768132708793a953714370436081a798a398739880939273a95390419431)) = box34449_9_gram21_run0 := by decide +kernel

private def box34449_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram21_run0.bind (run row34449Orientation.signs 8 0x96a8a3987180867060727062768132708793a953714370436081))).map Grid.toRows)
private def box34449_9_gram21_run8 : Option (Grid 11) := box34449_9_gram21_run8Rows.map Grid.ofRows
private theorem box34449_9_gram21_run8_eq : (box34449_9_gram21_run0.bind (run row34449Orientation.signs 8 0x96a8a3987180867060727062768132708793a953714370436081)) = box34449_9_gram21_run8 := by decide +kernel

private def box34449_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram21_run8.bind (run row34449Orientation.signs 5 0x96a8a398718086706072))).map Grid.toRows)
private def box34449_9_gram21_run16 : Option (Grid 11) := box34449_9_gram21_run16Rows.map Grid.ofRows
private theorem box34449_9_gram21_run16_eq : (box34449_9_gram21_run8.bind (run row34449Orientation.signs 5 0x96a8a398718086706072)) = box34449_9_gram21_run16 := by decide +kernel

private theorem box34449_9_gram21_run : box34449_9_gram20_left.bind (run row34449Orientation.signs 21 0x96a8a3987180867060727062768132708793a953714370436081a798a398739880939273a95390419431) = box34449_9_gram21_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x96a8a3987180867060727062768132708793a953714370436081a798a398739880939273a95390419431 box34449_9_gram21_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x96a8a3987180867060727062768132708793a953714370436081 box34449_9_gram21_run8_eq (box34449_9_gram21_run16_eq))

private def box34449_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram21_run16 0 0 1 9 (85348871611685) false).map Grid.toRows)
private def box34449_9_gram21_left : Option (Grid 11) := box34449_9_gram21_leftRows.map Grid.ofRows
private theorem box34449_9_gram21_left_eq : splitChild? row34449Orientation.signs box34449_9_gram21_run16 0 0 1 9 (85348871611685) false = box34449_9_gram21_left := by decide +kernel

private def box34449_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram21_run16 0 0 1 9 (85348871611685) true).map Grid.toRows)
private def box34449_9_gram21_right : Option (Grid 11) := box34449_9_gram21_rightRows.map Grid.ofRows
private theorem box34449_9_gram21_right_eq : splitChild? row34449Orientation.signs box34449_9_gram21_run16 0 0 1 9 (85348871611685) true = box34449_9_gram21_right := by decide +kernel

private def box34449_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram21_left.bind (run row34449Orientation.signs 8 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273a753706296a160817598a195a9859674a7648093a45385915491968190419431))).map Grid.toRows)
private def box34449_9_gram22_run0 : Option (Grid 11) := box34449_9_gram22_run0Rows.map Grid.ofRows
private theorem box34449_9_gram22_run0_eq : (box34449_9_gram21_left.bind (run row34449Orientation.signs 8 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273a753706296a160817598a195a9859674a7648093a45385915491968190419431)) = box34449_9_gram22_run0 := by decide +kernel

private def box34449_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram22_run0.bind (run row34449Orientation.signs 8 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273a753706296a160817598a195a9859674))).map Grid.toRows)
private def box34449_9_gram22_run8 : Option (Grid 11) := box34449_9_gram22_run8Rows.map Grid.ofRows
private theorem box34449_9_gram22_run8_eq : (box34449_9_gram22_run0.bind (run row34449Orientation.signs 8 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273a753706296a160817598a195a9859674)) = box34449_9_gram22_run8 := by decide +kernel

private def box34449_9_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram22_run8.bind (run row34449Orientation.signs 8 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273))).map Grid.toRows)
private def box34449_9_gram22_run16 : Option (Grid 11) := box34449_9_gram22_run16Rows.map Grid.ofRows
private theorem box34449_9_gram22_run16_eq : (box34449_9_gram22_run8.bind (run row34449Orientation.signs 8 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273)) = box34449_9_gram22_run16 := by decide +kernel

private def box34449_9_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram22_run16.bind (run row34449Orientation.signs 8 0x612021a6a19560946174a973a2739672a7627691))).map Grid.toRows)
private def box34449_9_gram22_run24 : Option (Grid 11) := box34449_9_gram22_run24Rows.map Grid.ofRows
private theorem box34449_9_gram22_run24_eq : (box34449_9_gram22_run16.bind (run row34449Orientation.signs 8 0x612021a6a19560946174a973a2739672a7627691)) = box34449_9_gram22_run24 := by decide +kernel

private def box34449_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram22_run24.bind (run row34449Orientation.signs 2 0x612021a6))).map Grid.toRows)
private def box34449_9_gram22_run32 : Option (Grid 11) := box34449_9_gram22_run32Rows.map Grid.ofRows
private theorem box34449_9_gram22_run32_eq : (box34449_9_gram22_run24.bind (run row34449Orientation.signs 2 0x612021a6)) = box34449_9_gram22_run32 := by decide +kernel

private theorem box34449_9_gram22_run : box34449_9_gram21_left.bind (run row34449Orientation.signs 34 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273a753706296a160817598a195a9859674a7648093a45385915491968190419431) = box34449_9_gram22_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273a753706296a160817598a195a9859674a7648093a45385915491968190419431 box34449_9_gram22_run0_eq (run_from_eq row34449Orientation.signs 8 18 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273a753706296a160817598a195a9859674 box34449_9_gram22_run8_eq (run_from_eq row34449Orientation.signs 8 10 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273 box34449_9_gram22_run16_eq (run_from_eq row34449Orientation.signs 8 2 0x612021a6a19560946174a973a2739672a7627691 box34449_9_gram22_run24_eq (box34449_9_gram22_run32_eq))))

def box34449_9_gram22 : Tree 11 := .close 34 0x612021a6a19560946174a973a2739672a7627691a261926194703270216076407140a273a753706296a160817598a195a9859674a7648093a45385915491968190419431
private theorem box34449_9_gram22_checked : box34449_9_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram22_run (by decide +kernel)

private def box34449_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram21_right.bind (run row34449Orientation.signs 8 0x706276426042429092707640924042a66094a27370629681608186109674a7648093a753a4537591549190419431))).map Grid.toRows)
private def box34449_9_gram23_run0 : Option (Grid 11) := box34449_9_gram23_run0Rows.map Grid.ofRows
private theorem box34449_9_gram23_run0_eq : (box34449_9_gram21_right.bind (run row34449Orientation.signs 8 0x706276426042429092707640924042a66094a27370629681608186109674a7648093a753a4537591549190419431)) = box34449_9_gram23_run0 := by decide +kernel

private def box34449_9_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram23_run0.bind (run row34449Orientation.signs 8 0x706276426042429092707640924042a66094a27370629681608186109674))).map Grid.toRows)
private def box34449_9_gram23_run8 : Option (Grid 11) := box34449_9_gram23_run8Rows.map Grid.ofRows
private theorem box34449_9_gram23_run8_eq : (box34449_9_gram23_run0.bind (run row34449Orientation.signs 8 0x706276426042429092707640924042a66094a27370629681608186109674)) = box34449_9_gram23_run8 := by decide +kernel

private def box34449_9_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram23_run8.bind (run row34449Orientation.signs 7 0x7062764260424290927076409240))).map Grid.toRows)
private def box34449_9_gram23_run16 : Option (Grid 11) := box34449_9_gram23_run16Rows.map Grid.ofRows
private theorem box34449_9_gram23_run16_eq : (box34449_9_gram23_run8.bind (run row34449Orientation.signs 7 0x7062764260424290927076409240)) = box34449_9_gram23_run16 := by decide +kernel

private theorem box34449_9_gram23_run : box34449_9_gram21_right.bind (run row34449Orientation.signs 23 0x706276426042429092707640924042a66094a27370629681608186109674a7648093a753a4537591549190419431) = box34449_9_gram23_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x706276426042429092707640924042a66094a27370629681608186109674a7648093a753a4537591549190419431 box34449_9_gram23_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x706276426042429092707640924042a66094a27370629681608186109674 box34449_9_gram23_run8_eq (box34449_9_gram23_run16_eq))

def box34449_9_gram23 : Tree 11 := .close 23 0x706276426042429092707640924042a66094a27370629681608186109674a7648093a753a4537591549190419431
private theorem box34449_9_gram23_checked : box34449_9_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram23_run (by decide +kernel)

def box34449_9_gram21 : Tree 11 := .split 21 0x96a8a3987180867060727062768132708793a953714370436081a798a398739880939273a95390419431 1 9 (85348871611685) box34449_9_gram22 box34449_9_gram23
private theorem box34449_9_gram21_checked : box34449_9_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram21_run box34449_9_gram21_left_eq box34449_9_gram21_right_eq box34449_9_gram22_checked box34449_9_gram23_checked

private def box34449_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram20_right.bind (run row34449Orientation.signs 3 0x7681a7988793))).map Grid.toRows)
private def box34449_9_gram24_run0 : Option (Grid 11) := box34449_9_gram24_run0Rows.map Grid.ofRows
private theorem box34449_9_gram24_run0_eq : (box34449_9_gram20_right.bind (run row34449Orientation.signs 3 0x7681a7988793)) = box34449_9_gram24_run0 := by decide +kernel

private theorem box34449_9_gram24_run : box34449_9_gram20_right.bind (run row34449Orientation.signs 3 0x7681a7988793) = box34449_9_gram24_run0 :=
  box34449_9_gram24_run0_eq

private def box34449_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram24_run0 0 0 1 9 (85348871611685) false).map Grid.toRows)
private def box34449_9_gram24_left : Option (Grid 11) := box34449_9_gram24_leftRows.map Grid.ofRows
private theorem box34449_9_gram24_left_eq : splitChild? row34449Orientation.signs box34449_9_gram24_run0 0 0 1 9 (85348871611685) false = box34449_9_gram24_left := by decide +kernel

private def box34449_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram24_run0 0 0 1 9 (85348871611685) true).map Grid.toRows)
private def box34449_9_gram24_right : Option (Grid 11) := box34449_9_gram24_rightRows.map Grid.ofRows
private theorem box34449_9_gram24_right_eq : splitChild? row34449Orientation.signs box34449_9_gram24_run0 0 0 1 9 (85348871611685) true = box34449_9_gram24_right := by decide +kernel

private def box34449_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram24_left.bind (run row34449Orientation.signs 8 0x7064607270627691968170816081867196a5a98571949674657475938093a9538591549194319031))).map Grid.toRows)
private def box34449_9_gram25_run0 : Option (Grid 11) := box34449_9_gram25_run0Rows.map Grid.ofRows
private theorem box34449_9_gram25_run0_eq : (box34449_9_gram24_left.bind (run row34449Orientation.signs 8 0x7064607270627691968170816081867196a5a98571949674657475938093a9538591549194319031)) = box34449_9_gram25_run0 := by decide +kernel

private def box34449_9_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram25_run0.bind (run row34449Orientation.signs 8 0x7064607270627691968170816081867196a5a98571949674))).map Grid.toRows)
private def box34449_9_gram25_run8 : Option (Grid 11) := box34449_9_gram25_run8Rows.map Grid.ofRows
private theorem box34449_9_gram25_run8_eq : (box34449_9_gram25_run0.bind (run row34449Orientation.signs 8 0x7064607270627691968170816081867196a5a98571949674)) = box34449_9_gram25_run8 := by decide +kernel

private def box34449_9_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram25_run8.bind (run row34449Orientation.signs 4 0x7064607270627691))).map Grid.toRows)
private def box34449_9_gram25_run16 : Option (Grid 11) := box34449_9_gram25_run16Rows.map Grid.ofRows
private theorem box34449_9_gram25_run16_eq : (box34449_9_gram25_run8.bind (run row34449Orientation.signs 4 0x7064607270627691)) = box34449_9_gram25_run16 := by decide +kernel

private theorem box34449_9_gram25_run : box34449_9_gram24_left.bind (run row34449Orientation.signs 20 0x7064607270627691968170816081867196a5a98571949674657475938093a9538591549194319031) = box34449_9_gram25_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x7064607270627691968170816081867196a5a98571949674657475938093a9538591549194319031 box34449_9_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x7064607270627691968170816081867196a5a98571949674 box34449_9_gram25_run8_eq (box34449_9_gram25_run16_eq))

def box34449_9_gram25 : Tree 11 := .close 20 0x7064607270627691968170816081867196a5a98571949674657475938093a9538591549194319031
private theorem box34449_9_gram25_checked : box34449_9_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram25_run (by decide +kernel)

private theorem box34449_9_gram26_run : box34449_9_gram24_right.bind (run row34449Orientation.signs 0 0x0) = box34449_9_gram24_right :=
  run_from_zero row34449Orientation.signs 0 box34449_9_gram24_right

private def box34449_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram24_right 0 0 3 9 (-107819990929945) false).map Grid.toRows)
private def box34449_9_gram26_left : Option (Grid 11) := box34449_9_gram26_leftRows.map Grid.ofRows
private theorem box34449_9_gram26_left_eq : splitChild? row34449Orientation.signs box34449_9_gram24_right 0 0 3 9 (-107819990929945) false = box34449_9_gram26_left := by decide +kernel

private def box34449_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram24_right 0 0 3 9 (-107819990929945) true).map Grid.toRows)
private def box34449_9_gram26_right : Option (Grid 11) := box34449_9_gram26_rightRows.map Grid.ofRows
private theorem box34449_9_gram26_right_eq : splitChild? row34449Orientation.signs box34449_9_gram24_right 0 0 3 9 (-107819990929945) true = box34449_9_gram26_right := by decide +kernel

private def box34449_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram26_left.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a3988093706260819041947080939041718094707062a49176816081a195879375938093a953849190419431))).map Grid.toRows)
private def box34449_9_gram27_run0 : Option (Grid 11) := box34449_9_gram27_run0Rows.map Grid.ofRows
private theorem box34449_9_gram27_run0_eq : (box34449_9_gram26_left.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a3988093706260819041947080939041718094707062a49176816081a195879375938093a953849190419431)) = box34449_9_gram27_run0 := by decide +kernel

private def box34449_9_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run0.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a3988093706260819041947080939041718094707062a49176816081))).map Grid.toRows)
private def box34449_9_gram27_run8 : Option (Grid 11) := box34449_9_gram27_run8Rows.map Grid.ofRows
private theorem box34449_9_gram27_run8_eq : (box34449_9_gram27_run0.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a3988093706260819041947080939041718094707062a49176816081)) = box34449_9_gram27_run8 := by decide +kernel

private def box34449_9_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run8.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a39880937062608190419470))).map Grid.toRows)
private def box34449_9_gram27_run16 : Option (Grid 11) := box34449_9_gram27_run16Rows.map Grid.ofRows
private theorem box34449_9_gram27_run16_eq : (box34449_9_gram27_run8.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a39880937062608190419470)) = box34449_9_gram27_run16 := by decide +kernel

private def box34449_9_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run16.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a453706254916081))).map Grid.toRows)
private def box34449_9_gram27_run24 : Option (Grid 11) := box34449_9_gram27_run24Rows.map Grid.ofRows
private theorem box34449_9_gram27_run24_eq : (box34449_9_gram27_run16.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a453706254916081)) = box34449_9_gram27_run24 := by decide +kernel

private def box34449_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run24.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387))).map Grid.toRows)
private def box34449_9_gram27_run32 : Option (Grid 11) := box34449_9_gram27_run32Rows.map Grid.ofRows
private theorem box34449_9_gram27_run32_eq : (box34449_9_gram27_run24.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387)) = box34449_9_gram27_run32 := by decide +kernel

private def box34449_9_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run32.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a453))).map Grid.toRows)
private def box34449_9_gram27_run40 : Option (Grid 11) := box34449_9_gram27_run40Rows.map Grid.ofRows
private theorem box34449_9_gram27_run40_eq : (box34449_9_gram27_run32.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a453)) = box34449_9_gram27_run40 := by decide +kernel

private def box34449_9_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run40.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470))).map Grid.toRows)
private def box34449_9_gram27_run48 : Option (Grid 11) := box34449_9_gram27_run48Rows.map Grid.ofRows
private theorem box34449_9_gram27_run48_eq : (box34449_9_gram27_run40.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470)) = box34449_9_gram27_run48 := by decide +kernel

private def box34449_9_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run48.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a453))).map Grid.toRows)
private def box34449_9_gram27_run56 : Option (Grid 11) := box34449_9_gram27_run56Rows.map Grid.ofRows
private theorem box34449_9_gram27_run56_eq : (box34449_9_gram27_run48.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a453)) = box34449_9_gram27_run56 := by decide +kernel

private def box34449_9_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run56.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195))).map Grid.toRows)
private def box34449_9_gram27_run64 : Option (Grid 11) := box34449_9_gram27_run64Rows.map Grid.ofRows
private theorem box34449_9_gram27_run64_eq : (box34449_9_gram27_run56.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195)) = box34449_9_gram27_run64 := by decide +kernel

private def box34449_9_gram27_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run64.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041))).map Grid.toRows)
private def box34449_9_gram27_run72 : Option (Grid 11) := box34449_9_gram27_run72Rows.map Grid.ofRows
private theorem box34449_9_gram27_run72_eq : (box34449_9_gram27_run64.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041)) = box34449_9_gram27_run72 := by decide +kernel

private def box34449_9_gram27_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run72.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a453))).map Grid.toRows)
private def box34449_9_gram27_run80 : Option (Grid 11) := box34449_9_gram27_run80Rows.map Grid.ofRows
private theorem box34449_9_gram27_run80_eq : (box34449_9_gram27_run72.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a453)) = box34449_9_gram27_run80 := by decide +kernel

private def box34449_9_gram27_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run80.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a261904194707140))).map Grid.toRows)
private def box34449_9_gram27_run88 : Option (Grid 11) := box34449_9_gram27_run88Rows.map Grid.ofRows
private theorem box34449_9_gram27_run88_eq : (box34449_9_gram27_run80.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a261904194707140)) = box34449_9_gram27_run88 := by decide +kernel

private def box34449_9_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run88.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a4538143))).map Grid.toRows)
private def box34449_9_gram27_run96 : Option (Grid 11) := box34449_9_gram27_run96Rows.map Grid.ofRows
private theorem box34449_9_gram27_run96_eq : (box34449_9_gram27_run88.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a4538143)) = box34449_9_gram27_run96 := by decide +kernel

private def box34449_9_gram27_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run96.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210))).map Grid.toRows)
private def box34449_9_gram27_run104 : Option (Grid 11) := box34449_9_gram27_run104Rows.map Grid.ofRows
private theorem box34449_9_gram27_run104_eq : (box34449_9_gram27_run96.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210)) = box34449_9_gram27_run104 := by decide +kernel

private def box34449_9_gram27_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run104.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753))).map Grid.toRows)
private def box34449_9_gram27_run112 : Option (Grid 11) := box34449_9_gram27_run112Rows.map Grid.ofRows
private theorem box34449_9_gram27_run112_eq : (box34449_9_gram27_run104.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753)) = box34449_9_gram27_run112 := by decide +kernel

private def box34449_9_gram27_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run112.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5))).map Grid.toRows)
private def box34449_9_gram27_run120 : Option (Grid 11) := box34449_9_gram27_run120Rows.map Grid.ofRows
private theorem box34449_9_gram27_run120_eq : (box34449_9_gram27_run112.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5)) = box34449_9_gram27_run120 := by decide +kernel

private def box34449_9_gram27_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run120.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a261))).map Grid.toRows)
private def box34449_9_gram27_run128 : Option (Grid 11) := box34449_9_gram27_run128Rows.map Grid.ofRows
private theorem box34449_9_gram27_run128_eq : (box34449_9_gram27_run120.bind (run row34449Orientation.signs 8 0xa87387a273a2a382a372a762764282a18291a281a261)) = box34449_9_gram27_run128 := by decide +kernel

private def box34449_9_gram27_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram27_run128.bind (run row34449Orientation.signs 3 0xa87387a273a2))).map Grid.toRows)
private def box34449_9_gram27_run136 : Option (Grid 11) := box34449_9_gram27_run136Rows.map Grid.ofRows
private theorem box34449_9_gram27_run136_eq : (box34449_9_gram27_run128.bind (run row34449Orientation.signs 3 0xa87387a273a2)) = box34449_9_gram27_run136 := by decide +kernel

private theorem box34449_9_gram27_run : box34449_9_gram26_left.bind (run row34449Orientation.signs 139 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a3988093706260819041947080939041718094707062a49176816081a195879375938093a953849190419431) = box34449_9_gram27_run136 :=
  run_from_eq row34449Orientation.signs 8 131 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a3988093706260819041947080939041718094707062a49176816081a195879375938093a953849190419431 box34449_9_gram27_run0_eq (run_from_eq row34449Orientation.signs 8 123 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a3988093706260819041947080939041718094707062a49176816081 box34449_9_gram27_run8_eq (run_from_eq row34449Orientation.signs 8 115 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a39880937062608190419470 box34449_9_gram27_run16_eq (run_from_eq row34449Orientation.signs 8 107 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a453706254916081 box34449_9_gram27_run24_eq (run_from_eq row34449Orientation.signs 8 99 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387 box34449_9_gram27_run32_eq (run_from_eq row34449Orientation.signs 8 91 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a453 box34449_9_gram27_run40_eq (run_from_eq row34449Orientation.signs 8 83 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470 box34449_9_gram27_run48_eq (run_from_eq row34449Orientation.signs 8 75 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a453 box34449_9_gram27_run56_eq (run_from_eq row34449Orientation.signs 8 67 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195 box34449_9_gram27_run64_eq (run_from_eq row34449Orientation.signs 8 59 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041 box34449_9_gram27_run72_eq (run_from_eq row34449Orientation.signs 8 51 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a453 box34449_9_gram27_run80_eq (run_from_eq row34449Orientation.signs 8 43 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a261904194707140 box34449_9_gram27_run88_eq (run_from_eq row34449Orientation.signs 8 35 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a4538143 box34449_9_gram27_run96_eq (run_from_eq row34449Orientation.signs 8 27 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210 box34449_9_gram27_run104_eq (run_from_eq row34449Orientation.signs 8 19 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753 box34449_9_gram27_run112_eq (run_from_eq row34449Orientation.signs 8 11 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5 box34449_9_gram27_run120_eq (run_from_eq row34449Orientation.signs 8 3 0xa87387a273a2a382a372a762764282a18291a281a261 box34449_9_gram27_run128_eq (box34449_9_gram27_run136_eq)))))))))))))))))

def box34449_9_gram27 : Tree 11 := .close 139 0xa87387a273a2a382a372a762764282a18291a281a2618261324121403210219782a642a686a5a195657476a3a973a27392738273a753a4538591549142909470634071403210a3982197a387a7649273a953a45381437062549176816081a26190419470714032102197a387a764849380939273a4538143706265a186915491768160819041947071403210a3982197a38796a5a195a98596746574a764849380939273a45381437062859154917681608190419470714032102197a387a76484938093a4538143706254916081904194707140a387a764849380939273a45370625491608190419470a3988093706260819041947080939041718094707062a49176816081a195879375938093a953849190419431
private theorem box34449_9_gram27_checked : box34449_9_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram27_run (by decide +kernel)

private def box34449_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram26_right.bind (run row34449Orientation.signs 8 0x70627681608186a5719470946574759380935491539194319031))).map Grid.toRows)
private def box34449_9_gram28_run0 : Option (Grid 11) := box34449_9_gram28_run0Rows.map Grid.ofRows
private theorem box34449_9_gram28_run0_eq : (box34449_9_gram26_right.bind (run row34449Orientation.signs 8 0x70627681608186a5719470946574759380935491539194319031)) = box34449_9_gram28_run0 := by decide +kernel

private def box34449_9_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram28_run0.bind (run row34449Orientation.signs 5 0x70627681608186a57194))).map Grid.toRows)
private def box34449_9_gram28_run8 : Option (Grid 11) := box34449_9_gram28_run8Rows.map Grid.ofRows
private theorem box34449_9_gram28_run8_eq : (box34449_9_gram28_run0.bind (run row34449Orientation.signs 5 0x70627681608186a57194)) = box34449_9_gram28_run8 := by decide +kernel

private theorem box34449_9_gram28_run : box34449_9_gram26_right.bind (run row34449Orientation.signs 13 0x70627681608186a5719470946574759380935491539194319031) = box34449_9_gram28_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x70627681608186a5719470946574759380935491539194319031 box34449_9_gram28_run0_eq (box34449_9_gram28_run8_eq)

def box34449_9_gram28 : Tree 11 := .close 13 0x70627681608186a5719470946574759380935491539194319031
private theorem box34449_9_gram28_checked : box34449_9_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram28_run (by decide +kernel)

def box34449_9_gram26 : Tree 11 := .split 0 0x0 3 9 (-107819990929945) box34449_9_gram27 box34449_9_gram28
private theorem box34449_9_gram26_checked : box34449_9_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram26_run box34449_9_gram26_left_eq box34449_9_gram26_right_eq box34449_9_gram27_checked box34449_9_gram28_checked

def box34449_9_gram24 : Tree 11 := .split 3 0x7681a7988793 1 9 (85348871611685) box34449_9_gram25 box34449_9_gram26
private theorem box34449_9_gram24_checked : box34449_9_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram24_run box34449_9_gram24_left_eq box34449_9_gram24_right_eq box34449_9_gram25_checked box34449_9_gram26_checked

def box34449_9_gram20 : Tree 11 := .split 2 0xa9858591 3 9 (-117716942139467) box34449_9_gram21 box34449_9_gram24
private theorem box34449_9_gram20_checked : box34449_9_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram20_run box34449_9_gram20_left_eq box34449_9_gram20_right_eq box34449_9_gram21_checked box34449_9_gram24_checked

def box34449_9_gram12 : Tree 11 := .split 4 0x8573768187937593 1 9 (72774703502950) box34449_9_gram13 box34449_9_gram20
private theorem box34449_9_gram12_checked : box34449_9_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram12_run box34449_9_gram12_left_eq box34449_9_gram12_right_eq box34449_9_gram13_checked box34449_9_gram20_checked

def box34449_9_gram10 : Tree 11 := .split 1 0x9341 3 9 (-137510844558512) box34449_9_gram11 box34449_9_gram12
private theorem box34449_9_gram10_checked : box34449_9_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram10_run box34449_9_gram10_left_eq box34449_9_gram10_right_eq box34449_9_gram11_checked box34449_9_gram12_checked

def box34449_9_gram2 : Tree 11 := .split 1 0x9043 1 9 (47626367285479) box34449_9_gram3 box34449_9_gram10
private theorem box34449_9_gram2_checked : box34449_9_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram2_run box34449_9_gram2_left_eq box34449_9_gram2_right_eq box34449_9_gram3_checked box34449_9_gram10_checked

private def box34449_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram1_right.bind (run row34449Orientation.signs 2 0x71957593))).map Grid.toRows)
private def box34449_9_gram29_run0 : Option (Grid 11) := box34449_9_gram29_run0Rows.map Grid.ofRows
private theorem box34449_9_gram29_run0_eq : (box34449_9_gram1_right.bind (run row34449Orientation.signs 2 0x71957593)) = box34449_9_gram29_run0 := by decide +kernel

private theorem box34449_9_gram29_run : box34449_9_gram1_right.bind (run row34449Orientation.signs 2 0x71957593) = box34449_9_gram29_run0 :=
  box34449_9_gram29_run0_eq

private def box34449_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram29_run0 0 0 3 9 (-47626367285480) false).map Grid.toRows)
private def box34449_9_gram29_left : Option (Grid 11) := box34449_9_gram29_leftRows.map Grid.ofRows
private theorem box34449_9_gram29_left_eq : splitChild? row34449Orientation.signs box34449_9_gram29_run0 0 0 3 9 (-47626367285480) false = box34449_9_gram29_left := by decide +kernel

private def box34449_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram29_run0 0 0 3 9 (-47626367285480) true).map Grid.toRows)
private def box34449_9_gram29_right : Option (Grid 11) := box34449_9_gram29_rightRows.map Grid.ofRows
private theorem box34449_9_gram29_right_eq : splitChild? row34449Orientation.signs box34449_9_gram29_run0 0 0 3 9 (-47626367285480) true = box34449_9_gram29_right := by decide +kernel

private def box34449_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram29_left.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_9_gram30_run0 : Option (Grid 11) := box34449_9_gram30_run0Rows.map Grid.ofRows
private theorem box34449_9_gram30_run0_eq : (box34449_9_gram29_left.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_9_gram30_run0 := by decide +kernel

private theorem box34449_9_gram30_run : box34449_9_gram29_left.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_9_gram30_run0 :=
  box34449_9_gram30_run0_eq

private def box34449_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram30_run0 0 0 1 9 (47626367285479) false).map Grid.toRows)
private def box34449_9_gram30_left : Option (Grid 11) := box34449_9_gram30_leftRows.map Grid.ofRows
private theorem box34449_9_gram30_left_eq : splitChild? row34449Orientation.signs box34449_9_gram30_run0 0 0 1 9 (47626367285479) false = box34449_9_gram30_left := by decide +kernel

private def box34449_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram30_run0 0 0 1 9 (47626367285479) true).map Grid.toRows)
private def box34449_9_gram30_right : Option (Grid 11) := box34449_9_gram30_rightRows.map Grid.ofRows
private theorem box34449_9_gram30_right_eq : splitChild? row34449Orientation.signs box34449_9_gram30_run0 0 0 1 9 (47626367285479) true = box34449_9_gram30_right := by decide +kernel

private def box34449_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram30_left.bind (run row34449Orientation.signs 8 0x6074607276919671703171959674968196419431))).map Grid.toRows)
private def box34449_9_gram31_run0 : Option (Grid 11) := box34449_9_gram31_run0Rows.map Grid.ofRows
private theorem box34449_9_gram31_run0_eq : (box34449_9_gram30_left.bind (run row34449Orientation.signs 8 0x6074607276919671703171959674968196419431)) = box34449_9_gram31_run0 := by decide +kernel

private def box34449_9_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram31_run0.bind (run row34449Orientation.signs 2 0x60746072))).map Grid.toRows)
private def box34449_9_gram31_run8 : Option (Grid 11) := box34449_9_gram31_run8Rows.map Grid.ofRows
private theorem box34449_9_gram31_run8_eq : (box34449_9_gram31_run0.bind (run row34449Orientation.signs 2 0x60746072)) = box34449_9_gram31_run8 := by decide +kernel

private theorem box34449_9_gram31_run : box34449_9_gram30_left.bind (run row34449Orientation.signs 10 0x6074607276919671703171959674968196419431) = box34449_9_gram31_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x6074607276919671703171959674968196419431 box34449_9_gram31_run0_eq (box34449_9_gram31_run8_eq)

def box34449_9_gram31 : Tree 11 := .close 10 0x6074607276919671703171959674968196419431
private theorem box34449_9_gram31_checked : box34449_9_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram31_run (by decide +kernel)

private def box34449_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram30_right.bind (run row34449Orientation.signs 2 0x90439431))).map Grid.toRows)
private def box34449_9_gram32_run0 : Option (Grid 11) := box34449_9_gram32_run0Rows.map Grid.ofRows
private theorem box34449_9_gram32_run0_eq : (box34449_9_gram30_right.bind (run row34449Orientation.signs 2 0x90439431)) = box34449_9_gram32_run0 := by decide +kernel

private theorem box34449_9_gram32_run : box34449_9_gram30_right.bind (run row34449Orientation.signs 2 0x90439431) = box34449_9_gram32_run0 :=
  box34449_9_gram32_run0_eq

private def box34449_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram32_run0 0 0 1 9 (72774703502950) false).map Grid.toRows)
private def box34449_9_gram32_left : Option (Grid 11) := box34449_9_gram32_leftRows.map Grid.ofRows
private theorem box34449_9_gram32_left_eq : splitChild? row34449Orientation.signs box34449_9_gram32_run0 0 0 1 9 (72774703502950) false = box34449_9_gram32_left := by decide +kernel

private def box34449_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram32_run0 0 0 1 9 (72774703502950) true).map Grid.toRows)
private def box34449_9_gram32_right : Option (Grid 11) := box34449_9_gram32_rightRows.map Grid.ofRows
private theorem box34449_9_gram32_right_eq : splitChild? row34449Orientation.signs box34449_9_gram32_run0 0 0 1 9 (72774703502950) true = box34449_9_gram32_right := by decide +kernel

private def box34449_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram32_left.bind (run row34449Orientation.signs 8 0x76206074706460727691968196718671719496747093964194319031))).map Grid.toRows)
private def box34449_9_gram33_run0 : Option (Grid 11) := box34449_9_gram33_run0Rows.map Grid.ofRows
private theorem box34449_9_gram33_run0_eq : (box34449_9_gram32_left.bind (run row34449Orientation.signs 8 0x76206074706460727691968196718671719496747093964194319031)) = box34449_9_gram33_run0 := by decide +kernel

private def box34449_9_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram33_run0.bind (run row34449Orientation.signs 6 0x762060747064607276919681))).map Grid.toRows)
private def box34449_9_gram33_run8 : Option (Grid 11) := box34449_9_gram33_run8Rows.map Grid.ofRows
private theorem box34449_9_gram33_run8_eq : (box34449_9_gram33_run0.bind (run row34449Orientation.signs 6 0x762060747064607276919681)) = box34449_9_gram33_run8 := by decide +kernel

private theorem box34449_9_gram33_run : box34449_9_gram32_left.bind (run row34449Orientation.signs 14 0x76206074706460727691968196718671719496747093964194319031) = box34449_9_gram33_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x76206074706460727691968196718671719496747093964194319031 box34449_9_gram33_run0_eq (box34449_9_gram33_run8_eq)

def box34449_9_gram33 : Tree 11 := .close 14 0x76206074706460727691968196718671719496747093964194319031
private theorem box34449_9_gram33_checked : box34449_9_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram33_run (by decide +kernel)

private def box34449_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram32_right.bind (run row34449Orientation.signs 7 0x9273329092739073327070939031))).map Grid.toRows)
private def box34449_9_gram34_run0 : Option (Grid 11) := box34449_9_gram34_run0Rows.map Grid.ofRows
private theorem box34449_9_gram34_run0_eq : (box34449_9_gram32_right.bind (run row34449Orientation.signs 7 0x9273329092739073327070939031)) = box34449_9_gram34_run0 := by decide +kernel

private theorem box34449_9_gram34_run : box34449_9_gram32_right.bind (run row34449Orientation.signs 7 0x9273329092739073327070939031) = box34449_9_gram34_run0 :=
  box34449_9_gram34_run0_eq

private def box34449_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram34_run0 0 0 3 9 (-72774703502951) false).map Grid.toRows)
private def box34449_9_gram34_left : Option (Grid 11) := box34449_9_gram34_leftRows.map Grid.ofRows
private theorem box34449_9_gram34_left_eq : splitChild? row34449Orientation.signs box34449_9_gram34_run0 0 0 3 9 (-72774703502951) false = box34449_9_gram34_left := by decide +kernel

private def box34449_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram34_run0 0 0 3 9 (-72774703502951) true).map Grid.toRows)
private def box34449_9_gram34_right : Option (Grid 11) := box34449_9_gram34_rightRows.map Grid.ofRows
private theorem box34449_9_gram34_right_eq : splitChild? row34449Orientation.signs box34449_9_gram34_run0 0 0 3 9 (-72774703502951) true = box34449_9_gram34_right := by decide +kernel

private def box34449_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram34_left.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674657470649273607270327681867132909640a798a9857194879385937593819380937093927354915391943190313290))).map Grid.toRows)
private def box34449_9_gram35_run0 : Option (Grid 11) := box34449_9_gram35_run0Rows.map Grid.ofRows
private theorem box34449_9_gram35_run0_eq : (box34449_9_gram34_left.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674657470649273607270327681867132909640a798a9857194879385937593819380937093927354915391943190313290)) = box34449_9_gram35_run0 := by decide +kernel

private def box34449_9_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram35_run0.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674657470649273607270327681867132909640a798a98571948793859375938193))).map Grid.toRows)
private def box34449_9_gram35_run8 : Option (Grid 11) := box34449_9_gram35_run8Rows.map Grid.ofRows
private theorem box34449_9_gram35_run8_eq : (box34449_9_gram35_run0.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674657470649273607270327681867132909640a798a98571948793859375938193)) = box34449_9_gram35_run8 := by decide +kernel

private def box34449_9_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram35_run8.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a165967465747064927360727032768186713290))).map Grid.toRows)
private def box34449_9_gram35_run16 : Option (Grid 11) := box34449_9_gram35_run16Rows.map Grid.ofRows
private theorem box34449_9_gram35_run16_eq : (box34449_9_gram35_run8.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a165967465747064927360727032768186713290)) = box34449_9_gram35_run16 := by decide +kernel

private def box34449_9_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram35_run16.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674))).map Grid.toRows)
private def box34449_9_gram35_run24 : Option (Grid 11) := box34449_9_gram35_run24Rows.map Grid.ofRows
private theorem box34449_9_gram35_run24_eq : (box34449_9_gram35_run16.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674)) = box34449_9_gram35_run24 := by decide +kernel

private def box34449_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram35_run24.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a78196819671))).map Grid.toRows)
private def box34449_9_gram35_run32 : Option (Grid 11) := box34449_9_gram35_run32Rows.map Grid.ofRows
private theorem box34449_9_gram35_run32_eq : (box34449_9_gram35_run24.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762869176916591a291a981a78196819671)) = box34449_9_gram35_run32 := by decide +kernel

private def box34449_9_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram35_run32.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762))).map Grid.toRows)
private def box34449_9_gram35_run40 : Option (Grid 11) := box34449_9_gram35_run40Rows.map Grid.ofRows
private theorem box34449_9_gram35_run40_eq : (box34449_9_gram35_run32.bind (run row34449Orientation.signs 8 0x807687a586a56074706487936072a762)) = box34449_9_gram35_run40 := by decide +kernel

private theorem box34449_9_gram35_run : box34449_9_gram34_left.bind (run row34449Orientation.signs 48 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674657470649273607270327681867132909640a798a9857194879385937593819380937093927354915391943190313290) = box34449_9_gram35_run40 :=
  run_from_eq row34449Orientation.signs 8 40 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674657470649273607270327681867132909640a798a9857194879385937593819380937093927354915391943190313290 box34449_9_gram35_run0_eq (run_from_eq row34449Orientation.signs 8 32 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674657470649273607270327681867132909640a798a98571948793859375938193 box34449_9_gram35_run8_eq (run_from_eq row34449Orientation.signs 8 24 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a165967465747064927360727032768186713290 box34449_9_gram35_run16_eq (run_from_eq row34449Orientation.signs 8 16 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674 box34449_9_gram35_run24_eq (run_from_eq row34449Orientation.signs 8 8 0x807687a586a56074706487936072a762869176916591a291a981a78196819671 box34449_9_gram35_run32_eq (box34449_9_gram35_run40_eq)))))

def box34449_9_gram35 : Tree 11 := .close 48 0x807687a586a56074706487936072a762869176916591a291a981a781968196718671a26176407340213065a8a1659674657470649273607270327681867132909640a798a9857194879385937593819380937093927354915391943190313290
private theorem box34449_9_gram35_checked : box34449_9_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram35_run (by decide +kernel)

private def box34449_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram34_right.bind (run row34449Orientation.signs 8 0x9732329073409230907470939273907394319031))).map Grid.toRows)
private def box34449_9_gram36_run0 : Option (Grid 11) := box34449_9_gram36_run0Rows.map Grid.ofRows
private theorem box34449_9_gram36_run0_eq : (box34449_9_gram34_right.bind (run row34449Orientation.signs 8 0x9732329073409230907470939273907394319031)) = box34449_9_gram36_run0 := by decide +kernel

private def box34449_9_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram36_run0.bind (run row34449Orientation.signs 2 0x97323290))).map Grid.toRows)
private def box34449_9_gram36_run8 : Option (Grid 11) := box34449_9_gram36_run8Rows.map Grid.ofRows
private theorem box34449_9_gram36_run8_eq : (box34449_9_gram36_run0.bind (run row34449Orientation.signs 2 0x97323290)) = box34449_9_gram36_run8 := by decide +kernel

private theorem box34449_9_gram36_run : box34449_9_gram34_right.bind (run row34449Orientation.signs 10 0x9732329073409230907470939273907394319031) = box34449_9_gram36_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x9732329073409230907470939273907394319031 box34449_9_gram36_run0_eq (box34449_9_gram36_run8_eq)

def box34449_9_gram36 : Tree 11 := .close 10 0x9732329073409230907470939273907394319031
private theorem box34449_9_gram36_checked : box34449_9_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram36_run (by decide +kernel)

def box34449_9_gram34 : Tree 11 := .split 7 0x9273329092739073327070939031 3 9 (-72774703502951) box34449_9_gram35 box34449_9_gram36
private theorem box34449_9_gram34_checked : box34449_9_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram34_run box34449_9_gram34_left_eq box34449_9_gram34_right_eq box34449_9_gram35_checked box34449_9_gram36_checked

def box34449_9_gram32 : Tree 11 := .split 2 0x90439431 1 9 (72774703502950) box34449_9_gram33 box34449_9_gram34
private theorem box34449_9_gram32_checked : box34449_9_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram32_run box34449_9_gram32_left_eq box34449_9_gram32_right_eq box34449_9_gram33_checked box34449_9_gram34_checked

def box34449_9_gram30 : Tree 11 := .split 3 0x857376818793 1 9 (47626367285479) box34449_9_gram31 box34449_9_gram32
private theorem box34449_9_gram30_checked : box34449_9_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram30_run box34449_9_gram30_left_eq box34449_9_gram30_right_eq box34449_9_gram31_checked box34449_9_gram32_checked

private def box34449_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram29_right.bind (run row34449Orientation.signs 8 0x90749073703273919031703171959175759390439431))).map Grid.toRows)
private def box34449_9_gram37_run0 : Option (Grid 11) := box34449_9_gram37_run0Rows.map Grid.ofRows
private theorem box34449_9_gram37_run0_eq : (box34449_9_gram29_right.bind (run row34449Orientation.signs 8 0x90749073703273919031703171959175759390439431)) = box34449_9_gram37_run0 := by decide +kernel

private def box34449_9_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram37_run0.bind (run row34449Orientation.signs 3 0x907490737032))).map Grid.toRows)
private def box34449_9_gram37_run8 : Option (Grid 11) := box34449_9_gram37_run8Rows.map Grid.ofRows
private theorem box34449_9_gram37_run8_eq : (box34449_9_gram37_run0.bind (run row34449Orientation.signs 3 0x907490737032)) = box34449_9_gram37_run8 := by decide +kernel

private theorem box34449_9_gram37_run : box34449_9_gram29_right.bind (run row34449Orientation.signs 11 0x90749073703273919031703171959175759390439431) = box34449_9_gram37_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x90749073703273919031703171959175759390439431 box34449_9_gram37_run0_eq (box34449_9_gram37_run8_eq)

def box34449_9_gram37 : Tree 11 := .close 11 0x90749073703273919031703171959175759390439431
private theorem box34449_9_gram37_checked : box34449_9_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram37_run (by decide +kernel)

def box34449_9_gram29 : Tree 11 := .split 2 0x71957593 3 9 (-47626367285480) box34449_9_gram30 box34449_9_gram37
private theorem box34449_9_gram29_checked : box34449_9_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram29_run box34449_9_gram29_left_eq box34449_9_gram29_right_eq box34449_9_gram30_checked box34449_9_gram37_checked

def box34449_9_gram1 : Tree 11 := .split 0 0x0 3 9 (-97923039720422) box34449_9_gram2 box34449_9_gram29
private theorem box34449_9_gram1_checked : box34449_9_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram1_run box34449_9_gram1_left_eq box34449_9_gram1_right_eq box34449_9_gram2_checked box34449_9_gram29_checked

private theorem box34449_9_gram38_run : box34449_9_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_9_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_9_gram0_right

private def box34449_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram0_right 0 0 3 9 (-79935909448741) false).map Grid.toRows)
private def box34449_9_gram38_left : Option (Grid 11) := box34449_9_gram38_leftRows.map Grid.ofRows
private theorem box34449_9_gram38_left_eq : splitChild? row34449Orientation.signs box34449_9_gram0_right 0 0 3 9 (-79935909448741) false = box34449_9_gram38_left := by decide +kernel

private def box34449_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram0_right 0 0 3 9 (-79935909448741) true).map Grid.toRows)
private def box34449_9_gram38_right : Option (Grid 11) := box34449_9_gram38_rightRows.map Grid.ofRows
private theorem box34449_9_gram38_right_eq : splitChild? row34449Orientation.signs box34449_9_gram0_right 0 0 3 9 (-79935909448741) true = box34449_9_gram38_right := by decide +kernel

private theorem box34449_9_gram39_run : box34449_9_gram38_left.bind (run row34449Orientation.signs 0 0x0) = box34449_9_gram38_left :=
  run_from_zero row34449Orientation.signs 0 box34449_9_gram38_left

private def box34449_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram38_left 0 0 1 9 (141212240296177) false).map Grid.toRows)
private def box34449_9_gram39_left : Option (Grid 11) := box34449_9_gram39_leftRows.map Grid.ofRows
private theorem box34449_9_gram39_left_eq : splitChild? row34449Orientation.signs box34449_9_gram38_left 0 0 1 9 (141212240296177) false = box34449_9_gram39_left := by decide +kernel

private def box34449_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram38_left 0 0 1 9 (141212240296177) true).map Grid.toRows)
private def box34449_9_gram39_right : Option (Grid 11) := box34449_9_gram39_rightRows.map Grid.ofRows
private theorem box34449_9_gram39_right_eq : splitChild? row34449Orientation.signs box34449_9_gram38_left 0 0 1 9 (141212240296177) true = box34449_9_gram39_right := by decide +kernel

private def box34449_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram39_left.bind (run row34449Orientation.signs 2 0xa195a981))).map Grid.toRows)
private def box34449_9_gram40_run0 : Option (Grid 11) := box34449_9_gram40_run0Rows.map Grid.ofRows
private theorem box34449_9_gram40_run0_eq : (box34449_9_gram39_left.bind (run row34449Orientation.signs 2 0xa195a981)) = box34449_9_gram40_run0 := by decide +kernel

private theorem box34449_9_gram40_run : box34449_9_gram39_left.bind (run row34449Orientation.signs 2 0xa195a981) = box34449_9_gram40_run0 :=
  box34449_9_gram40_run0_eq

private def box34449_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram40_run0 0 0 3 9 (-112795015189229) false).map Grid.toRows)
private def box34449_9_gram40_left : Option (Grid 11) := box34449_9_gram40_leftRows.map Grid.ofRows
private theorem box34449_9_gram40_left_eq : splitChild? row34449Orientation.signs box34449_9_gram40_run0 0 0 3 9 (-112795015189229) false = box34449_9_gram40_left := by decide +kernel

private def box34449_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram40_run0 0 0 3 9 (-112795015189229) true).map Grid.toRows)
private def box34449_9_gram40_right : Option (Grid 11) := box34449_9_gram40_rightRows.map Grid.ofRows
private theorem box34449_9_gram40_right_eq : splitChild? row34449Orientation.signs box34449_9_gram40_run0 0 0 3 9 (-112795015189229) true = box34449_9_gram40_right := by decide +kernel

private def box34449_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram40_left.bind (run row34449Orientation.signs 8 0x8760764060727062768160818790704386a170417398a19571938093a9539043934190419431))).map Grid.toRows)
private def box34449_9_gram41_run0 : Option (Grid 11) := box34449_9_gram41_run0Rows.map Grid.ofRows
private theorem box34449_9_gram41_run0_eq : (box34449_9_gram40_left.bind (run row34449Orientation.signs 8 0x8760764060727062768160818790704386a170417398a19571938093a9539043934190419431)) = box34449_9_gram41_run0 := by decide +kernel

private def box34449_9_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram41_run0.bind (run row34449Orientation.signs 8 0x8760764060727062768160818790704386a170417398))).map Grid.toRows)
private def box34449_9_gram41_run8 : Option (Grid 11) := box34449_9_gram41_run8Rows.map Grid.ofRows
private theorem box34449_9_gram41_run8_eq : (box34449_9_gram41_run0.bind (run row34449Orientation.signs 8 0x8760764060727062768160818790704386a170417398)) = box34449_9_gram41_run8 := by decide +kernel

private def box34449_9_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram41_run8.bind (run row34449Orientation.signs 3 0x876076406072))).map Grid.toRows)
private def box34449_9_gram41_run16 : Option (Grid 11) := box34449_9_gram41_run16Rows.map Grid.ofRows
private theorem box34449_9_gram41_run16_eq : (box34449_9_gram41_run8.bind (run row34449Orientation.signs 3 0x876076406072)) = box34449_9_gram41_run16 := by decide +kernel

private theorem box34449_9_gram41_run : box34449_9_gram40_left.bind (run row34449Orientation.signs 19 0x8760764060727062768160818790704386a170417398a19571938093a9539043934190419431) = box34449_9_gram41_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x8760764060727062768160818790704386a170417398a19571938093a9539043934190419431 box34449_9_gram41_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x8760764060727062768160818790704386a170417398 box34449_9_gram41_run8_eq (box34449_9_gram41_run16_eq))

def box34449_9_gram41 : Tree 11 := .close 19 0x8760764060727062768160818790704386a170417398a19571938093a9539043934190419431
private theorem box34449_9_gram41_checked : box34449_9_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram41_run (by decide +kernel)

private def box34449_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram40_right.bind (run row34449Orientation.signs 3 0x857382738793))).map Grid.toRows)
private def box34449_9_gram42_run0 : Option (Grid 11) := box34449_9_gram42_run0Rows.map Grid.ofRows
private theorem box34449_9_gram42_run0_eq : (box34449_9_gram40_right.bind (run row34449Orientation.signs 3 0x857382738793)) = box34449_9_gram42_run0 := by decide +kernel

private theorem box34449_9_gram42_run : box34449_9_gram40_right.bind (run row34449Orientation.signs 3 0x857382738793) = box34449_9_gram42_run0 :=
  box34449_9_gram42_run0_eq

private def box34449_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram42_run0 0 0 1 9 (119567640008299) false).map Grid.toRows)
private def box34449_9_gram42_left : Option (Grid 11) := box34449_9_gram42_leftRows.map Grid.ofRows
private theorem box34449_9_gram42_left_eq : splitChild? row34449Orientation.signs box34449_9_gram42_run0 0 0 1 9 (119567640008299) false = box34449_9_gram42_left := by decide +kernel

private def box34449_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram42_run0 0 0 1 9 (119567640008299) true).map Grid.toRows)
private def box34449_9_gram42_right : Option (Grid 11) := box34449_9_gram42_rightRows.map Grid.ofRows
private theorem box34449_9_gram42_right_eq : splitChild? row34449Orientation.signs box34449_9_gram42_run0 0 0 1 9 (119567640008299) true = box34449_9_gram42_right := by decide +kernel

private def box34449_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram42_left.bind (run row34449Orientation.signs 6 0x65a1a19550435491a9819431))).map Grid.toRows)
private def box34449_9_gram43_run0 : Option (Grid 11) := box34449_9_gram43_run0Rows.map Grid.ofRows
private theorem box34449_9_gram43_run0_eq : (box34449_9_gram42_left.bind (run row34449Orientation.signs 6 0x65a1a19550435491a9819431)) = box34449_9_gram43_run0 := by decide +kernel

private theorem box34449_9_gram43_run : box34449_9_gram42_left.bind (run row34449Orientation.signs 6 0x65a1a19550435491a9819431) = box34449_9_gram43_run0 :=
  box34449_9_gram43_run0_eq

private def box34449_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram43_run0 0 0 3 9 (-96365462318985) false).map Grid.toRows)
private def box34449_9_gram43_left : Option (Grid 11) := box34449_9_gram43_leftRows.map Grid.ofRows
private theorem box34449_9_gram43_left_eq : splitChild? row34449Orientation.signs box34449_9_gram43_run0 0 0 3 9 (-96365462318985) false = box34449_9_gram43_left := by decide +kernel

private def box34449_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram43_run0 0 0 3 9 (-96365462318985) true).map Grid.toRows)
private def box34449_9_gram43_right : Option (Grid 11) := box34449_9_gram43_rightRows.map Grid.ofRows
private theorem box34449_9_gram43_right_eq : splitChild? row34449Orientation.signs box34449_9_gram43_run0 0 0 3 9 (-96365462318985) true = box34449_9_gram43_right := by decide +kernel

private def box34449_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram43_left.bind (run row34449Orientation.signs 8 0x21607681608187937593809350435491904194319031))).map Grid.toRows)
private def box34449_9_gram44_run0 : Option (Grid 11) := box34449_9_gram44_run0Rows.map Grid.ofRows
private theorem box34449_9_gram44_run0_eq : (box34449_9_gram43_left.bind (run row34449Orientation.signs 8 0x21607681608187937593809350435491904194319031)) = box34449_9_gram44_run0 := by decide +kernel

private def box34449_9_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram44_run0.bind (run row34449Orientation.signs 3 0x216076816081))).map Grid.toRows)
private def box34449_9_gram44_run8 : Option (Grid 11) := box34449_9_gram44_run8Rows.map Grid.ofRows
private theorem box34449_9_gram44_run8_eq : (box34449_9_gram44_run0.bind (run row34449Orientation.signs 3 0x216076816081)) = box34449_9_gram44_run8 := by decide +kernel

private theorem box34449_9_gram44_run : box34449_9_gram43_left.bind (run row34449Orientation.signs 11 0x21607681608187937593809350435491904194319031) = box34449_9_gram44_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x21607681608187937593809350435491904194319031 box34449_9_gram44_run0_eq (box34449_9_gram44_run8_eq)

private def box34449_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram44_run8 0 0 1 9 (108745339864360) false).map Grid.toRows)
private def box34449_9_gram44_left : Option (Grid 11) := box34449_9_gram44_leftRows.map Grid.ofRows
private theorem box34449_9_gram44_left_eq : splitChild? row34449Orientation.signs box34449_9_gram44_run8 0 0 1 9 (108745339864360) false = box34449_9_gram44_left := by decide +kernel

private def box34449_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram44_run8 0 0 1 9 (108745339864360) true).map Grid.toRows)
private def box34449_9_gram44_right : Option (Grid 11) := box34449_9_gram44_rightRows.map Grid.ofRows
private theorem box34449_9_gram44_right_eq : splitChild? row34449Orientation.signs box34449_9_gram44_run8 0 0 1 9 (108745339864360) true = box34449_9_gram44_right := by decide +kernel

private def box34449_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram44_left.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a981768190419470216086a5657470627681608186a5a985657480938591549190419431))).map Grid.toRows)
private def box34449_9_gram45_run0 : Option (Grid 11) := box34449_9_gram45_run0Rows.map Grid.ofRows
private theorem box34449_9_gram45_run0_eq : (box34449_9_gram44_left.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a981768190419470216086a5657470627681608186a5a985657480938591549190419431)) = box34449_9_gram45_run0 := by decide +kernel

private def box34449_9_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram45_run0.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a981768190419470216086a56574706276816081))).map Grid.toRows)
private def box34449_9_gram45_run8 : Option (Grid 11) := box34449_9_gram45_run8Rows.map Grid.ofRows
private theorem box34449_9_gram45_run8_eq : (box34449_9_gram45_run0.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a981768190419470216086a56574706276816081)) = box34449_9_gram45_run8 := by decide +kernel

private def box34449_9_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram45_run8.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a9817681))).map Grid.toRows)
private def box34449_9_gram45_run16 : Option (Grid 11) := box34449_9_gram45_run16Rows.map Grid.ofRows
private theorem box34449_9_gram45_run16_eq : (box34449_9_gram45_run8.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a9817681)) = box34449_9_gram45_run16 := by decide +kernel

private def box34449_9_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram45_run16.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210))).map Grid.toRows)
private def box34449_9_gram45_run24 : Option (Grid 11) := box34449_9_gram45_run24Rows.map Grid.ofRows
private theorem box34449_9_gram45_run24_eq : (box34449_9_gram45_run16.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210)) = box34449_9_gram45_run24 := by decide +kernel

private def box34449_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram45_run24.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a453706254917681))).map Grid.toRows)
private def box34449_9_gram45_run32 : Option (Grid 11) := box34449_9_gram45_run32Rows.map Grid.ofRows
private theorem box34449_9_gram45_run32_eq : (box34449_9_gram45_run24.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a453706254917681)) = box34449_9_gram45_run32 := by decide +kernel

private def box34449_9_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram45_run32.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a764))).map Grid.toRows)
private def box34449_9_gram45_run40 : Option (Grid 11) := box34449_9_gram45_run40Rows.map Grid.ofRows
private theorem box34449_9_gram45_run40_eq : (box34449_9_gram45_run32.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a764)) = box34449_9_gram45_run40 := by decide +kernel

private def box34449_9_gram45_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram45_run40.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281))).map Grid.toRows)
private def box34449_9_gram45_run48 : Option (Grid 11) := box34449_9_gram45_run48Rows.map Grid.ofRows
private theorem box34449_9_gram45_run48_eq : (box34449_9_gram45_run40.bind (run row34449Orientation.signs 8 0x81a6a195a964a453967286725491968176819281)) = box34449_9_gram45_run48 := by decide +kernel

private def box34449_9_gram45_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram45_run48.bind (run row34449Orientation.signs 2 0x81a6a195))).map Grid.toRows)
private def box34449_9_gram45_run56 : Option (Grid 11) := box34449_9_gram45_run56Rows.map Grid.ofRows
private theorem box34449_9_gram45_run56_eq : (box34449_9_gram45_run48.bind (run row34449Orientation.signs 2 0x81a6a195)) = box34449_9_gram45_run56 := by decide +kernel

private theorem box34449_9_gram45_run : box34449_9_gram44_left.bind (run row34449Orientation.signs 58 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a981768190419470216086a5657470627681608186a5a985657480938591549190419431) = box34449_9_gram45_run56 :=
  run_from_eq row34449Orientation.signs 8 50 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a981768190419470216086a5657470627681608186a5a985657480938591549190419431 box34449_9_gram45_run0_eq (run_from_eq row34449Orientation.signs 8 42 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a981768190419470216086a56574706276816081 box34449_9_gram45_run8_eq (run_from_eq row34449Orientation.signs 8 34 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a9817681 box34449_9_gram45_run16_eq (run_from_eq row34449Orientation.signs 8 26 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210 box34449_9_gram45_run24_eq (run_from_eq row34449Orientation.signs 8 18 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a453706254917681 box34449_9_gram45_run32_eq (run_from_eq row34449Orientation.signs 8 10 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a764 box34449_9_gram45_run40_eq (run_from_eq row34449Orientation.signs 8 2 0x81a6a195a964a453967286725491968176819281 box34449_9_gram45_run48_eq (box34449_9_gram45_run56_eq)))))))

def box34449_9_gram45 : Tree 11 := .close 58 0x81a6a195a964a453967286725491968176819281826186218790218094708270a387a7649273827390738073a45370625491768160819470706286a1a491768160813210a39896a586a5a19565748093a981768190419470216086a5657470627681608186a5a985657480938591549190419431
private theorem box34449_9_gram45_checked : box34449_9_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram45_run (by decide +kernel)

private def box34449_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram44_right.bind (run row34449Orientation.signs 8 0x807380727062608182618621602187907680218082a6706286a176816081a26186a5a1956574809385915491a981905190419431))).map Grid.toRows)
private def box34449_9_gram46_run0 : Option (Grid 11) := box34449_9_gram46_run0Rows.map Grid.ofRows
private theorem box34449_9_gram46_run0_eq : (box34449_9_gram44_right.bind (run row34449Orientation.signs 8 0x807380727062608182618621602187907680218082a6706286a176816081a26186a5a1956574809385915491a981905190419431)) = box34449_9_gram46_run0 := by decide +kernel

private def box34449_9_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram46_run0.bind (run row34449Orientation.signs 8 0x807380727062608182618621602187907680218082a6706286a176816081a26186a5a195))).map Grid.toRows)
private def box34449_9_gram46_run8 : Option (Grid 11) := box34449_9_gram46_run8Rows.map Grid.ofRows
private theorem box34449_9_gram46_run8_eq : (box34449_9_gram46_run0.bind (run row34449Orientation.signs 8 0x807380727062608182618621602187907680218082a6706286a176816081a26186a5a195)) = box34449_9_gram46_run8 := by decide +kernel

private def box34449_9_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram46_run8.bind (run row34449Orientation.signs 8 0x8073807270626081826186216021879076802180))).map Grid.toRows)
private def box34449_9_gram46_run16 : Option (Grid 11) := box34449_9_gram46_run16Rows.map Grid.ofRows
private theorem box34449_9_gram46_run16_eq : (box34449_9_gram46_run8.bind (run row34449Orientation.signs 8 0x8073807270626081826186216021879076802180)) = box34449_9_gram46_run16 := by decide +kernel

private def box34449_9_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram46_run16.bind (run row34449Orientation.signs 2 0x80738072))).map Grid.toRows)
private def box34449_9_gram46_run24 : Option (Grid 11) := box34449_9_gram46_run24Rows.map Grid.ofRows
private theorem box34449_9_gram46_run24_eq : (box34449_9_gram46_run16.bind (run row34449Orientation.signs 2 0x80738072)) = box34449_9_gram46_run24 := by decide +kernel

private theorem box34449_9_gram46_run : box34449_9_gram44_right.bind (run row34449Orientation.signs 26 0x807380727062608182618621602187907680218082a6706286a176816081a26186a5a1956574809385915491a981905190419431) = box34449_9_gram46_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x807380727062608182618621602187907680218082a6706286a176816081a26186a5a1956574809385915491a981905190419431 box34449_9_gram46_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x807380727062608182618621602187907680218082a6706286a176816081a26186a5a195 box34449_9_gram46_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x8073807270626081826186216021879076802180 box34449_9_gram46_run16_eq (box34449_9_gram46_run24_eq)))

def box34449_9_gram46 : Tree 11 := .close 26 0x807380727062608182618621602187907680218082a6706286a176816081a26186a5a1956574809385915491a981905190419431
private theorem box34449_9_gram46_checked : box34449_9_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram46_run (by decide +kernel)

def box34449_9_gram44 : Tree 11 := .split 11 0x21607681608187937593809350435491904194319031 1 9 (108745339864360) box34449_9_gram45 box34449_9_gram46
private theorem box34449_9_gram44_checked : box34449_9_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram44_run box34449_9_gram44_left_eq box34449_9_gram44_right_eq box34449_9_gram45_checked box34449_9_gram46_checked

private def box34449_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram43_right.bind (run row34449Orientation.signs 8 0x706276818790762086a56574617460747054809390736072706254917681608190517041718094708093907350736072706286a17681608186a5657470548093549176819041719587938593759394539031))).map Grid.toRows)
private def box34449_9_gram47_run0 : Option (Grid 11) := box34449_9_gram47_run0Rows.map Grid.ofRows
private theorem box34449_9_gram47_run0_eq : (box34449_9_gram43_right.bind (run row34449Orientation.signs 8 0x706276818790762086a56574617460747054809390736072706254917681608190517041718094708093907350736072706286a17681608186a5657470548093549176819041719587938593759394539031)) = box34449_9_gram47_run0 := by decide +kernel

private def box34449_9_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram47_run0.bind (run row34449Orientation.signs 8 0x706276818790762086a56574617460747054809390736072706254917681608190517041718094708093907350736072706286a17681608186a56574705480935491))).map Grid.toRows)
private def box34449_9_gram47_run8 : Option (Grid 11) := box34449_9_gram47_run8Rows.map Grid.ofRows
private theorem box34449_9_gram47_run8_eq : (box34449_9_gram47_run0.bind (run row34449Orientation.signs 8 0x706276818790762086a56574617460747054809390736072706254917681608190517041718094708093907350736072706286a17681608186a56574705480935491)) = box34449_9_gram47_run8 := by decide +kernel

private def box34449_9_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram47_run8.bind (run row34449Orientation.signs 8 0x706276818790762086a565746174607470548093907360727062549176816081905170417180947080939073507360727062))).map Grid.toRows)
private def box34449_9_gram47_run16 : Option (Grid 11) := box34449_9_gram47_run16Rows.map Grid.ofRows
private theorem box34449_9_gram47_run16_eq : (box34449_9_gram47_run8.bind (run row34449Orientation.signs 8 0x706276818790762086a565746174607470548093907360727062549176816081905170417180947080939073507360727062)) = box34449_9_gram47_run16 := by decide +kernel

private def box34449_9_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram47_run16.bind (run row34449Orientation.signs 8 0x706276818790762086a5657461746074705480939073607270625491768160819051))).map Grid.toRows)
private def box34449_9_gram47_run24 : Option (Grid 11) := box34449_9_gram47_run24Rows.map Grid.ofRows
private theorem box34449_9_gram47_run24_eq : (box34449_9_gram47_run16.bind (run row34449Orientation.signs 8 0x706276818790762086a5657461746074705480939073607270625491768160819051)) = box34449_9_gram47_run24 := by decide +kernel

private def box34449_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram47_run24.bind (run row34449Orientation.signs 8 0x706276818790762086a56574617460747054))).map Grid.toRows)
private def box34449_9_gram47_run32 : Option (Grid 11) := box34449_9_gram47_run32Rows.map Grid.ofRows
private theorem box34449_9_gram47_run32_eq : (box34449_9_gram47_run24.bind (run row34449Orientation.signs 8 0x706276818790762086a56574617460747054)) = box34449_9_gram47_run32 := by decide +kernel

private def box34449_9_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram47_run32.bind (run row34449Orientation.signs 1 0x7062))).map Grid.toRows)
private def box34449_9_gram47_run40 : Option (Grid 11) := box34449_9_gram47_run40Rows.map Grid.ofRows
private theorem box34449_9_gram47_run40_eq : (box34449_9_gram47_run32.bind (run row34449Orientation.signs 1 0x7062)) = box34449_9_gram47_run40 := by decide +kernel

private theorem box34449_9_gram47_run : box34449_9_gram43_right.bind (run row34449Orientation.signs 41 0x706276818790762086a56574617460747054809390736072706254917681608190517041718094708093907350736072706286a17681608186a5657470548093549176819041719587938593759394539031) = box34449_9_gram47_run40 :=
  run_from_eq row34449Orientation.signs 8 33 0x706276818790762086a56574617460747054809390736072706254917681608190517041718094708093907350736072706286a17681608186a5657470548093549176819041719587938593759394539031 box34449_9_gram47_run0_eq (run_from_eq row34449Orientation.signs 8 25 0x706276818790762086a56574617460747054809390736072706254917681608190517041718094708093907350736072706286a17681608186a56574705480935491 box34449_9_gram47_run8_eq (run_from_eq row34449Orientation.signs 8 17 0x706276818790762086a565746174607470548093907360727062549176816081905170417180947080939073507360727062 box34449_9_gram47_run16_eq (run_from_eq row34449Orientation.signs 8 9 0x706276818790762086a5657461746074705480939073607270625491768160819051 box34449_9_gram47_run24_eq (run_from_eq row34449Orientation.signs 8 1 0x706276818790762086a56574617460747054 box34449_9_gram47_run32_eq (box34449_9_gram47_run40_eq)))))

def box34449_9_gram47 : Tree 11 := .close 41 0x706276818790762086a56574617460747054809390736072706254917681608190517041718094708093907350736072706286a17681608186a5657470548093549176819041719587938593759394539031
private theorem box34449_9_gram47_checked : box34449_9_gram47.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram47_run (by decide +kernel)

def box34449_9_gram43 : Tree 11 := .split 6 0x65a1a19550435491a9819431 3 9 (-96365462318985) box34449_9_gram44 box34449_9_gram47
private theorem box34449_9_gram43_checked : box34449_9_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram43_run box34449_9_gram43_left_eq box34449_9_gram43_right_eq box34449_9_gram44_checked box34449_9_gram47_checked

private def box34449_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram42_right.bind (run row34449Orientation.signs 8 0x8073807270627681608182616021218082a6809386a1a26190515041a1955491a98190419431))).map Grid.toRows)
private def box34449_9_gram48_run0 : Option (Grid 11) := box34449_9_gram48_run0Rows.map Grid.ofRows
private theorem box34449_9_gram48_run0_eq : (box34449_9_gram42_right.bind (run row34449Orientation.signs 8 0x8073807270627681608182616021218082a6809386a1a26190515041a1955491a98190419431)) = box34449_9_gram48_run0 := by decide +kernel

private def box34449_9_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram48_run0.bind (run row34449Orientation.signs 8 0x8073807270627681608182616021218082a6809386a1))).map Grid.toRows)
private def box34449_9_gram48_run8 : Option (Grid 11) := box34449_9_gram48_run8Rows.map Grid.ofRows
private theorem box34449_9_gram48_run8_eq : (box34449_9_gram48_run0.bind (run row34449Orientation.signs 8 0x8073807270627681608182616021218082a6809386a1)) = box34449_9_gram48_run8 := by decide +kernel

private def box34449_9_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram48_run8.bind (run row34449Orientation.signs 3 0x807380727062))).map Grid.toRows)
private def box34449_9_gram48_run16 : Option (Grid 11) := box34449_9_gram48_run16Rows.map Grid.ofRows
private theorem box34449_9_gram48_run16_eq : (box34449_9_gram48_run8.bind (run row34449Orientation.signs 3 0x807380727062)) = box34449_9_gram48_run16 := by decide +kernel

private theorem box34449_9_gram48_run : box34449_9_gram42_right.bind (run row34449Orientation.signs 19 0x8073807270627681608182616021218082a6809386a1a26190515041a1955491a98190419431) = box34449_9_gram48_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x8073807270627681608182616021218082a6809386a1a26190515041a1955491a98190419431 box34449_9_gram48_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x8073807270627681608182616021218082a6809386a1 box34449_9_gram48_run8_eq (box34449_9_gram48_run16_eq))

def box34449_9_gram48 : Tree 11 := .close 19 0x8073807270627681608182616021218082a6809386a1a26190515041a1955491a98190419431
private theorem box34449_9_gram48_checked : box34449_9_gram48.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram48_run (by decide +kernel)

def box34449_9_gram42 : Tree 11 := .split 3 0x857382738793 1 9 (119567640008299) box34449_9_gram43 box34449_9_gram48
private theorem box34449_9_gram42_checked : box34449_9_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram42_run box34449_9_gram42_left_eq box34449_9_gram42_right_eq box34449_9_gram43_checked box34449_9_gram48_checked

def box34449_9_gram40 : Tree 11 := .split 2 0xa195a981 3 9 (-112795015189229) box34449_9_gram41 box34449_9_gram42
private theorem box34449_9_gram40_checked : box34449_9_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram40_run box34449_9_gram40_left_eq box34449_9_gram40_right_eq box34449_9_gram41_checked box34449_9_gram42_checked

private def box34449_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram39_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_9_gram49_run0 : Option (Grid 11) := box34449_9_gram49_run0Rows.map Grid.ofRows
private theorem box34449_9_gram49_run0_eq : (box34449_9_gram39_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_9_gram49_run0 := by decide +kernel

private theorem box34449_9_gram49_run : box34449_9_gram39_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_9_gram49_run0 :=
  box34449_9_gram49_run0_eq

def box34449_9_gram49 : Tree 11 := .close 1 0x9031
private theorem box34449_9_gram49_checked : box34449_9_gram49.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram49_run (by decide +kernel)

def box34449_9_gram39 : Tree 11 := .split 0 0x0 1 9 (141212240296177) box34449_9_gram40 box34449_9_gram49
private theorem box34449_9_gram39_checked : box34449_9_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram39_run box34449_9_gram39_left_eq box34449_9_gram39_right_eq box34449_9_gram40_checked box34449_9_gram49_checked

private def box34449_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram38_right.bind (run row34449Orientation.signs 3 0x507352977593))).map Grid.toRows)
private def box34449_9_gram50_run0 : Option (Grid 11) := box34449_9_gram50_run0Rows.map Grid.ofRows
private theorem box34449_9_gram50_run0_eq : (box34449_9_gram38_right.bind (run row34449Orientation.signs 3 0x507352977593)) = box34449_9_gram50_run0 := by decide +kernel

private theorem box34449_9_gram50_run : box34449_9_gram38_right.bind (run row34449Orientation.signs 3 0x507352977593) = box34449_9_gram50_run0 :=
  box34449_9_gram50_run0_eq

private def box34449_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram50_run0 0 0 1 9 (148219712155363) false).map Grid.toRows)
private def box34449_9_gram50_left : Option (Grid 11) := box34449_9_gram50_leftRows.map Grid.ofRows
private theorem box34449_9_gram50_left_eq : splitChild? row34449Orientation.signs box34449_9_gram50_run0 0 0 1 9 (148219712155363) false = box34449_9_gram50_left := by decide +kernel

private def box34449_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram50_run0 0 0 1 9 (148219712155363) true).map Grid.toRows)
private def box34449_9_gram50_right : Option (Grid 11) := box34449_9_gram50_rightRows.map Grid.ofRows
private theorem box34449_9_gram50_right_eq : splitChild? row34449Orientation.signs box34449_9_gram50_run0 0 0 1 9 (148219712155363) true = box34449_9_gram50_right := by decide +kernel

private def box34449_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram50_left.bind (run row34449Orientation.signs 5 0xa195a981a195a9819051))).map Grid.toRows)
private def box34449_9_gram51_run0 : Option (Grid 11) := box34449_9_gram51_run0Rows.map Grid.ofRows
private theorem box34449_9_gram51_run0_eq : (box34449_9_gram50_left.bind (run row34449Orientation.signs 5 0xa195a981a195a9819051)) = box34449_9_gram51_run0 := by decide +kernel

private theorem box34449_9_gram51_run : box34449_9_gram50_left.bind (run row34449Orientation.signs 5 0xa195a981a195a9819051) = box34449_9_gram51_run0 :=
  box34449_9_gram51_run0_eq

private def box34449_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram51_run0 0 0 3 9 (-38632802149640) false).map Grid.toRows)
private def box34449_9_gram51_left : Option (Grid 11) := box34449_9_gram51_leftRows.map Grid.ofRows
private theorem box34449_9_gram51_left_eq : splitChild? row34449Orientation.signs box34449_9_gram51_run0 0 0 3 9 (-38632802149640) false = box34449_9_gram51_left := by decide +kernel

private def box34449_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram51_run0 0 0 3 9 (-38632802149640) true).map Grid.toRows)
private def box34449_9_gram51_right : Option (Grid 11) := box34449_9_gram51_rightRows.map Grid.ofRows
private theorem box34449_9_gram51_right_eq : splitChild? row34449Orientation.signs box34449_9_gram51_run0 0 0 3 9 (-38632802149640) true = box34449_9_gram51_right := by decide +kernel

private def box34449_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram51_left.bind (run row34449Orientation.signs 5 0xa9858593857387937593))).map Grid.toRows)
private def box34449_9_gram52_run0 : Option (Grid 11) := box34449_9_gram52_run0Rows.map Grid.ofRows
private theorem box34449_9_gram52_run0_eq : (box34449_9_gram51_left.bind (run row34449Orientation.signs 5 0xa9858593857387937593)) = box34449_9_gram52_run0 := by decide +kernel

private theorem box34449_9_gram52_run : box34449_9_gram51_left.bind (run row34449Orientation.signs 5 0xa9858593857387937593) = box34449_9_gram52_run0 :=
  box34449_9_gram52_run0_eq

private def box34449_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram52_run0 0 0 1 9 (123071375937892) false).map Grid.toRows)
private def box34449_9_gram52_left : Option (Grid 11) := box34449_9_gram52_leftRows.map Grid.ofRows
private theorem box34449_9_gram52_left_eq : splitChild? row34449Orientation.signs box34449_9_gram52_run0 0 0 1 9 (123071375937892) false = box34449_9_gram52_left := by decide +kernel

private def box34449_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram52_run0 0 0 1 9 (123071375937892) true).map Grid.toRows)
private def box34449_9_gram52_right : Option (Grid 11) := box34449_9_gram52_rightRows.map Grid.ofRows
private theorem box34449_9_gram52_right_eq : splitChild? row34449Orientation.signs box34449_9_gram52_run0 0 0 1 9 (123071375937892) true = box34449_9_gram52_right := by decide +kernel

private def box34449_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram52_left.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290213092733290a195927332909273a98132909273903132707195709390419431))).map Grid.toRows)
private def box34449_9_gram53_run0 : Option (Grid 11) := box34449_9_gram53_run0Rows.map Grid.ofRows
private theorem box34449_9_gram53_run0_eq : (box34449_9_gram52_left.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290213092733290a195927332909273a98132909273903132707195709390419431)) = box34449_9_gram53_run0 := by decide +kernel

private def box34449_9_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram53_run0.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290213092733290a195927332909273a981))).map Grid.toRows)
private def box34449_9_gram53_run8 : Option (Grid 11) := box34449_9_gram53_run8Rows.map Grid.ofRows
private theorem box34449_9_gram53_run8_eq : (box34449_9_gram53_run0.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290213092733290a195927332909273a981)) = box34449_9_gram53_run8 := by decide +kernel

private def box34449_9_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram53_run8.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290))).map Grid.toRows)
private def box34449_9_gram53_run16 : Option (Grid 11) := box34449_9_gram53_run16Rows.map Grid.ofRows
private theorem box34449_9_gram53_run16_eq : (box34449_9_gram53_run8.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290)) = box34449_9_gram53_run16 := by decide +kernel

private def box34449_9_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram53_run16.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261))).map Grid.toRows)
private def box34449_9_gram53_run24 : Option (Grid 11) := box34449_9_gram53_run24Rows.map Grid.ofRows
private theorem box34449_9_gram53_run24_eq : (box34449_9_gram53_run16.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261)) = box34449_9_gram53_run24 := by decide +kernel

private def box34449_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram53_run24.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921))).map Grid.toRows)
private def box34449_9_gram53_run32 : Option (Grid 11) := box34449_9_gram53_run32Rows.map Grid.ofRows
private theorem box34449_9_gram53_run32_eq : (box34449_9_gram53_run24.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921)) = box34449_9_gram53_run32 := by decide +kernel

private def box34449_9_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram53_run32.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973))).map Grid.toRows)
private def box34449_9_gram53_run40 : Option (Grid 11) := box34449_9_gram53_run40Rows.map Grid.ofRows
private theorem box34449_9_gram53_run40_eq : (box34449_9_gram53_run32.bind (run row34449Orientation.signs 8 0x82a18291a261213032102186a195a973)) = box34449_9_gram53_run40 := by decide +kernel

private theorem box34449_9_gram53_run : box34449_9_gram52_left.bind (run row34449Orientation.signs 48 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290213092733290a195927332909273a98132909273903132707195709390419431) = box34449_9_gram53_run40 :=
  run_from_eq row34449Orientation.signs 8 40 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290213092733290a195927332909273a98132909273903132707195709390419431 box34449_9_gram53_run0_eq (run_from_eq row34449Orientation.signs 8 32 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290213092733290a195927332909273a981 box34449_9_gram53_run8_eq (run_from_eq row34449Orientation.signs 8 24 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290 box34449_9_gram53_run16_eq (run_from_eq row34449Orientation.signs 8 16 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261 box34449_9_gram53_run24_eq (run_from_eq row34449Orientation.signs 8 8 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921 box34449_9_gram53_run32_eq (box34449_9_gram53_run40_eq)))))

def box34449_9_gram53 : Tree 11 := .close 48 0x82a18291a261213032102186a195a973a76286a1a291a981a7817681a261a921a39882a6a795a195827386a1a981a261a921a195a261a92121309273a2613290213092733290a195927332909273a98132909273903132707195709390419431
private theorem box34449_9_gram53_checked : box34449_9_gram53.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram53_run (by decide +kernel)

private def box34449_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram52_right.bind (run row34449Orientation.signs 8 0x706460727062768160817054809386a1a1955491a981945194319031))).map Grid.toRows)
private def box34449_9_gram54_run0 : Option (Grid 11) := box34449_9_gram54_run0Rows.map Grid.ofRows
private theorem box34449_9_gram54_run0_eq : (box34449_9_gram52_right.bind (run row34449Orientation.signs 8 0x706460727062768160817054809386a1a1955491a981945194319031)) = box34449_9_gram54_run0 := by decide +kernel

private def box34449_9_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram54_run0.bind (run row34449Orientation.signs 6 0x706460727062768160817054))).map Grid.toRows)
private def box34449_9_gram54_run8 : Option (Grid 11) := box34449_9_gram54_run8Rows.map Grid.ofRows
private theorem box34449_9_gram54_run8_eq : (box34449_9_gram54_run0.bind (run row34449Orientation.signs 6 0x706460727062768160817054)) = box34449_9_gram54_run8 := by decide +kernel

private theorem box34449_9_gram54_run : box34449_9_gram52_right.bind (run row34449Orientation.signs 14 0x706460727062768160817054809386a1a1955491a981945194319031) = box34449_9_gram54_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x706460727062768160817054809386a1a1955491a981945194319031 box34449_9_gram54_run0_eq (box34449_9_gram54_run8_eq)

def box34449_9_gram54 : Tree 11 := .close 14 0x706460727062768160817054809386a1a1955491a981945194319031
private theorem box34449_9_gram54_checked : box34449_9_gram54.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram54_run (by decide +kernel)

def box34449_9_gram52 : Tree 11 := .split 5 0xa9858593857387937593 1 9 (123071375937892) box34449_9_gram53 box34449_9_gram54
private theorem box34449_9_gram52_checked : box34449_9_gram52.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram52_run box34449_9_gram52_left_eq box34449_9_gram52_right_eq box34449_9_gram53_checked box34449_9_gram54_checked

private def box34449_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram51_right.bind (run row34449Orientation.signs 8 0xa192a162a261a25121303210a195529321939273a9329132a26121303210219392733290927390739031))).map Grid.toRows)
private def box34449_9_gram55_run0 : Option (Grid 11) := box34449_9_gram55_run0Rows.map Grid.ofRows
private theorem box34449_9_gram55_run0_eq : (box34449_9_gram51_right.bind (run row34449Orientation.signs 8 0xa192a162a261a25121303210a195529321939273a9329132a26121303210219392733290927390739031)) = box34449_9_gram55_run0 := by decide +kernel

private def box34449_9_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram55_run0.bind (run row34449Orientation.signs 8 0xa192a162a261a25121303210a195529321939273a9329132a261))).map Grid.toRows)
private def box34449_9_gram55_run8 : Option (Grid 11) := box34449_9_gram55_run8Rows.map Grid.ofRows
private theorem box34449_9_gram55_run8_eq : (box34449_9_gram55_run0.bind (run row34449Orientation.signs 8 0xa192a162a261a25121303210a195529321939273a9329132a261)) = box34449_9_gram55_run8 := by decide +kernel

private def box34449_9_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram55_run8.bind (run row34449Orientation.signs 5 0xa192a162a261a2512130))).map Grid.toRows)
private def box34449_9_gram55_run16 : Option (Grid 11) := box34449_9_gram55_run16Rows.map Grid.ofRows
private theorem box34449_9_gram55_run16_eq : (box34449_9_gram55_run8.bind (run row34449Orientation.signs 5 0xa192a162a261a2512130)) = box34449_9_gram55_run16 := by decide +kernel

private theorem box34449_9_gram55_run : box34449_9_gram51_right.bind (run row34449Orientation.signs 21 0xa192a162a261a25121303210a195529321939273a9329132a26121303210219392733290927390739031) = box34449_9_gram55_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0xa192a162a261a25121303210a195529321939273a9329132a26121303210219392733290927390739031 box34449_9_gram55_run0_eq (run_from_eq row34449Orientation.signs 8 5 0xa192a162a261a25121303210a195529321939273a9329132a261 box34449_9_gram55_run8_eq (box34449_9_gram55_run16_eq))

def box34449_9_gram55 : Tree 11 := .close 21 0xa192a162a261a25121303210a195529321939273a9329132a26121303210219392733290927390739031
private theorem box34449_9_gram55_checked : box34449_9_gram55.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram55_run (by decide +kernel)

def box34449_9_gram51 : Tree 11 := .split 5 0xa195a981a195a9819051 3 9 (-38632802149640) box34449_9_gram52 box34449_9_gram55
private theorem box34449_9_gram51_checked : box34449_9_gram51.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box34449_9_gram51_run box34449_9_gram51_left_eq box34449_9_gram51_right_eq box34449_9_gram52_checked box34449_9_gram55_checked

private def box34449_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram50_right.bind (run row34449Orientation.signs 8 0xa195a95182a6a19586a1a981a261a9515297a19592735491a98194519041))).map Grid.toRows)
private def box34449_9_gram56_run0 : Option (Grid 11) := box34449_9_gram56_run0Rows.map Grid.ofRows
private theorem box34449_9_gram56_run0_eq : (box34449_9_gram50_right.bind (run row34449Orientation.signs 8 0xa195a95182a6a19586a1a981a261a9515297a19592735491a98194519041)) = box34449_9_gram56_run0 := by decide +kernel

private def box34449_9_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram56_run0.bind (run row34449Orientation.signs 7 0xa195a95182a6a19586a1a981a261))).map Grid.toRows)
private def box34449_9_gram56_run8 : Option (Grid 11) := box34449_9_gram56_run8Rows.map Grid.ofRows
private theorem box34449_9_gram56_run8_eq : (box34449_9_gram56_run0.bind (run row34449Orientation.signs 7 0xa195a95182a6a19586a1a981a261)) = box34449_9_gram56_run8 := by decide +kernel

private theorem box34449_9_gram56_run : box34449_9_gram50_right.bind (run row34449Orientation.signs 15 0xa195a95182a6a19586a1a981a261a9515297a19592735491a98194519041) = box34449_9_gram56_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0xa195a95182a6a19586a1a981a261a9515297a19592735491a98194519041 box34449_9_gram56_run0_eq (box34449_9_gram56_run8_eq)

private def box34449_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram56_run8 0 0 3 9 (-38632802149640) false).map Grid.toRows)
private def box34449_9_gram56_left : Option (Grid 11) := box34449_9_gram56_leftRows.map Grid.ofRows
private theorem box34449_9_gram56_left_eq : splitChild? row34449Orientation.signs box34449_9_gram56_run8 0 0 3 9 (-38632802149640) false = box34449_9_gram56_left := by decide +kernel

private def box34449_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_9_gram56_run8 0 0 3 9 (-38632802149640) true).map Grid.toRows)
private def box34449_9_gram56_right : Option (Grid 11) := box34449_9_gram56_rightRows.map Grid.ofRows
private theorem box34449_9_gram56_right_eq : splitChild? row34449Orientation.signs box34449_9_gram56_run8 0 0 3 9 (-38632802149640) true = box34449_9_gram56_right := by decide +kernel

private def box34449_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram56_left.bind (run row34449Orientation.signs 8 0x70646072706276816081705487938093904354919431))).map Grid.toRows)
private def box34449_9_gram57_run0 : Option (Grid 11) := box34449_9_gram57_run0Rows.map Grid.ofRows
private theorem box34449_9_gram57_run0_eq : (box34449_9_gram56_left.bind (run row34449Orientation.signs 8 0x70646072706276816081705487938093904354919431)) = box34449_9_gram57_run0 := by decide +kernel

private def box34449_9_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram57_run0.bind (run row34449Orientation.signs 3 0x706460727062))).map Grid.toRows)
private def box34449_9_gram57_run8 : Option (Grid 11) := box34449_9_gram57_run8Rows.map Grid.ofRows
private theorem box34449_9_gram57_run8_eq : (box34449_9_gram57_run0.bind (run row34449Orientation.signs 3 0x706460727062)) = box34449_9_gram57_run8 := by decide +kernel

private theorem box34449_9_gram57_run : box34449_9_gram56_left.bind (run row34449Orientation.signs 11 0x70646072706276816081705487938093904354919431) = box34449_9_gram57_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x70646072706276816081705487938093904354919431 box34449_9_gram57_run0_eq (box34449_9_gram57_run8_eq)

def box34449_9_gram57 : Tree 11 := .close 11 0x70646072706276816081705487938093904354919431
private theorem box34449_9_gram57_checked : box34449_9_gram57.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box34449_9_gram57_run (by decide +kernel)

private def box34449_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram56_right.bind (run row34449Orientation.signs 8 0x3210329821a592735273a261826132902160618460849083927380613290843090839273846360727681806132706310607286a17681a195715470548793759386a1a951))).map Grid.toRows)
private def box34449_9_gram58_run0 : Option (Grid 11) := box34449_9_gram58_run0Rows.map Grid.ofRows
private theorem box34449_9_gram58_run0_eq : (box34449_9_gram56_right.bind (run row34449Orientation.signs 8 0x3210329821a592735273a261826132902160618460849083927380613290843090839273846360727681806132706310607286a17681a195715470548793759386a1a951)) = box34449_9_gram58_run0 := by decide +kernel

private def box34449_9_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram58_run0.bind (run row34449Orientation.signs 8 0x3210329821a592735273a261826132902160618460849083927380613290843090839273846360727681806132706310607286a1))).map Grid.toRows)
private def box34449_9_gram58_run8 : Option (Grid 11) := box34449_9_gram58_run8Rows.map Grid.ofRows
private theorem box34449_9_gram58_run8_eq : (box34449_9_gram58_run0.bind (run row34449Orientation.signs 8 0x3210329821a592735273a261826132902160618460849083927380613290843090839273846360727681806132706310607286a1)) = box34449_9_gram58_run8 := by decide +kernel

private def box34449_9_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram58_run8.bind (run row34449Orientation.signs 8 0x3210329821a592735273a261826132902160618460849083927380613290843090839273))).map Grid.toRows)
private def box34449_9_gram58_run16 : Option (Grid 11) := box34449_9_gram58_run16Rows.map Grid.ofRows
private theorem box34449_9_gram58_run16_eq : (box34449_9_gram58_run8.bind (run row34449Orientation.signs 8 0x3210329821a592735273a261826132902160618460849083927380613290843090839273)) = box34449_9_gram58_run16 := by decide +kernel

private def box34449_9_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram58_run16.bind (run row34449Orientation.signs 8 0x3210329821a592735273a2618261329021606184))).map Grid.toRows)
private def box34449_9_gram58_run24 : Option (Grid 11) := box34449_9_gram58_run24Rows.map Grid.ofRows
private theorem box34449_9_gram58_run24_eq : (box34449_9_gram58_run16.bind (run row34449Orientation.signs 8 0x3210329821a592735273a2618261329021606184)) = box34449_9_gram58_run24 := by decide +kernel

private def box34449_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_9_gram58_run24.bind (run row34449Orientation.signs 2 0x32103298))).map Grid.toRows)
private def box34449_9_gram58_run32 : Option (Grid 11) := box34449_9_gram58_run32Rows.map Grid.ofRows
private theorem box34449_9_gram58_run32_eq : (box34449_9_gram58_run24.bind (run row34449Orientation.signs 2 0x32103298)) = box34449_9_gram58_run32 := by decide +kernel

private theorem box34449_9_gram58_run : box34449_9_gram56_right.bind (run row34449Orientation.signs 34 0x3210329821a592735273a261826132902160618460849083927380613290843090839273846360727681806132706310607286a17681a195715470548793759386a1a951) = box34449_9_gram58_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0x3210329821a592735273a261826132902160618460849083927380613290843090839273846360727681806132706310607286a17681a195715470548793759386a1a951 box34449_9_gram58_run0_eq (run_from_eq row34449Orientation.signs 8 18 0x3210329821a592735273a261826132902160618460849083927380613290843090839273846360727681806132706310607286a1 box34449_9_gram58_run8_eq (run_from_eq row34449Orientation.signs 8 10 0x3210329821a592735273a261826132902160618460849083927380613290843090839273 box34449_9_gram58_run16_eq (run_from_eq row34449Orientation.signs 8 2 0x3210329821a592735273a2618261329021606184 box34449_9_gram58_run24_eq (box34449_9_gram58_run32_eq))))

def box34449_9_gram58 : Tree 11 := .close 34 0x3210329821a592735273a261826132902160618460849083927380613290843090839273846360727681806132706310607286a17681a195715470548793759386a1a951
private theorem box34449_9_gram58_checked : box34449_9_gram58.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box34449_9_gram58_run (by decide +kernel)

def box34449_9_gram56 : Tree 11 := .split 15 0xa195a95182a6a19586a1a981a261a9515297a19592735491a98194519041 3 9 (-38632802149640) box34449_9_gram57 box34449_9_gram58
private theorem box34449_9_gram56_checked : box34449_9_gram56.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram56_run box34449_9_gram56_left_eq box34449_9_gram56_right_eq box34449_9_gram57_checked box34449_9_gram58_checked

def box34449_9_gram50 : Tree 11 := .split 3 0x507352977593 1 9 (148219712155363) box34449_9_gram51 box34449_9_gram56
private theorem box34449_9_gram50_checked : box34449_9_gram50.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram50_run box34449_9_gram50_left_eq box34449_9_gram50_right_eq box34449_9_gram51_checked box34449_9_gram56_checked

def box34449_9_gram38 : Tree 11 := .split 0 0x0 3 9 (-79935909448741) box34449_9_gram39 box34449_9_gram50
private theorem box34449_9_gram38_checked : box34449_9_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_9_gram38_run box34449_9_gram38_left_eq box34449_9_gram38_right_eq box34449_9_gram39_checked box34449_9_gram50_checked

def box34449_9_gram0 : Tree 11 := .split 8 0x21303210213032107032213032102130 1 9 (97923039720421) box34449_9_gram1 box34449_9_gram38
private theorem box34449_9_gram0_checked : box34449_9_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_9_start = true :=
  Tree.checkToFrom_split_eq box34449_9_gram0_run box34449_9_gram0_left_eq box34449_9_gram0_right_eq box34449_9_gram1_checked box34449_9_gram38_checked

def box34449_9 : CoherenceTree 11 := .box box34449_9_gram0

theorem box34449_9_checked : box34449_9.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (198086519524310, 198516384590305)) (t := box34449_9_gram0)
    box34449_9_start_eq box34449_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
