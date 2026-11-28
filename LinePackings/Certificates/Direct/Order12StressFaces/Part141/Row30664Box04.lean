module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30664_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30664_4_start : Option (Grid 12) := box30664_4_startRows.map Grid.ofRows
private theorem box30664_4_start_eq : (some (angleStart row30664Pattern row30664Cuts (206373934487043, 206743370393976))) = box30664_4_start := by decide +kernel

private def box30664_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_start.bind (run row30664Orientation.signs 11 0xb9a69853a6b853b821947094a6b34092974240912190))).map Grid.toRows)
private def box30664_4_gram0_run0 : Option (Grid 12) := box30664_4_gram0_run0Rows.map Grid.ofRows
private theorem box30664_4_gram0_run0_eq : (box30664_4_start.bind (run row30664Orientation.signs 11 0xb9a69853a6b853b821947094a6b34092974240912190)) = box30664_4_gram0_run0 := by decide +kernel

private theorem box30664_4_gram0_run : box30664_4_start.bind (run row30664Orientation.signs 11 0xb9a69853a6b853b821947094a6b34092974240912190) = box30664_4_gram0_run0 :=
  box30664_4_gram0_run0_eq

private def box30664_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram0_run0 0 0 6 7 (113944985933378) false).map Grid.toRows)
private def box30664_4_gram0_left : Option (Grid 12) := box30664_4_gram0_leftRows.map Grid.ofRows
private theorem box30664_4_gram0_left_eq : splitChild? row30664Orientation.signs box30664_4_gram0_run0 0 0 6 7 (113944985933378) false = box30664_4_gram0_left := by decide +kernel

private def box30664_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram0_run0 0 0 6 7 (113944985933378) true).map Grid.toRows)
private def box30664_4_gram0_right : Option (Grid 12) := box30664_4_gram0_rightRows.map Grid.ofRows
private theorem box30664_4_gram0_right_eq : splitChild? row30664Orientation.signs box30664_4_gram0_run0 0 0 6 7 (113944985933378) true = box30664_4_gram0_right := by decide +kernel

private def box30664_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram0_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_4_gram1_run0 : Option (Grid 12) := box30664_4_gram1_run0Rows.map Grid.ofRows
private theorem box30664_4_gram1_run0_eq : (box30664_4_gram0_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_4_gram1_run0 := by decide +kernel

private theorem box30664_4_gram1_run : box30664_4_gram0_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_4_gram1_run0 :=
  box30664_4_gram1_run0_eq

private def box30664_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram1_run0 0 0 9 11 (-154394671440626) false).map Grid.toRows)
private def box30664_4_gram1_left : Option (Grid 12) := box30664_4_gram1_leftRows.map Grid.ofRows
private theorem box30664_4_gram1_left_eq : splitChild? row30664Orientation.signs box30664_4_gram1_run0 0 0 9 11 (-154394671440626) false = box30664_4_gram1_left := by decide +kernel

private def box30664_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram1_run0 0 0 9 11 (-154394671440626) true).map Grid.toRows)
private def box30664_4_gram1_right : Option (Grid 12) := box30664_4_gram1_rightRows.map Grid.ofRows
private theorem box30664_4_gram1_right_eq : splitChild? row30664Orientation.signs box30664_4_gram1_run0 0 0 9 11 (-154394671440626) true = box30664_4_gram1_right := by decide +kernel

private def box30664_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram1_left.bind (run row30664Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30664_4_gram2_run0 : Option (Grid 12) := box30664_4_gram2_run0Rows.map Grid.ofRows
private theorem box30664_4_gram2_run0_eq : (box30664_4_gram1_left.bind (run row30664Orientation.signs 1 0xb195)) = box30664_4_gram2_run0 := by decide +kernel

private theorem box30664_4_gram2_run : box30664_4_gram1_left.bind (run row30664Orientation.signs 1 0xb195) = box30664_4_gram2_run0 :=
  box30664_4_gram2_run0_eq

private def box30664_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram2_run0 0 0 6 7 (67545793703079) false).map Grid.toRows)
private def box30664_4_gram2_left : Option (Grid 12) := box30664_4_gram2_leftRows.map Grid.ofRows
private theorem box30664_4_gram2_left_eq : splitChild? row30664Orientation.signs box30664_4_gram2_run0 0 0 6 7 (67545793703079) false = box30664_4_gram2_left := by decide +kernel

private def box30664_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram2_run0 0 0 6 7 (67545793703079) true).map Grid.toRows)
private def box30664_4_gram2_right : Option (Grid 12) := box30664_4_gram2_rightRows.map Grid.ofRows
private theorem box30664_4_gram2_right_eq : splitChild? row30664Orientation.signs box30664_4_gram2_run0 0 0 6 7 (67545793703079) true = box30664_4_gram2_right := by decide +kernel

private def box30664_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram2_left.bind (run row30664Orientation.signs 30 0x73212130321032b7319773b67386b37671a4a793a193719376b29731312063b732b7319797b673b67386b376b276719476b297baa7867386b2769762))).map Grid.toRows)
private def box30664_4_gram3_run0 : Option (Grid 12) := box30664_4_gram3_run0Rows.map Grid.ofRows
private theorem box30664_4_gram3_run0_eq : (box30664_4_gram2_left.bind (run row30664Orientation.signs 30 0x73212130321032b7319773b67386b37671a4a793a193719376b29731312063b732b7319797b673b67386b376b276719476b297baa7867386b2769762)) = box30664_4_gram3_run0 := by decide +kernel

private theorem box30664_4_gram3_run : box30664_4_gram2_left.bind (run row30664Orientation.signs 30 0x73212130321032b7319773b67386b37671a4a793a193719376b29731312063b732b7319797b673b67386b376b276719476b297baa7867386b2769762) = box30664_4_gram3_run0 :=
  box30664_4_gram3_run0_eq

def box30664_4_gram3 : Tree 12 := .close 30 0x73212130321032b7319773b67386b37671a4a793a193719376b29731312063b732b7319797b673b67386b376b276719476b297baa7867386b2769762
private theorem box30664_4_gram3_checked : box30664_4_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30664_4_gram3_run (by decide +kernel)

private def box30664_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram2_right.bind (run row30664Orientation.signs 3 0x7194719297b6))).map Grid.toRows)
private def box30664_4_gram4_run0 : Option (Grid 12) := box30664_4_gram4_run0Rows.map Grid.ofRows
private theorem box30664_4_gram4_run0_eq : (box30664_4_gram2_right.bind (run row30664Orientation.signs 3 0x7194719297b6)) = box30664_4_gram4_run0 := by decide +kernel

private theorem box30664_4_gram4_run : box30664_4_gram2_right.bind (run row30664Orientation.signs 3 0x7194719297b6) = box30664_4_gram4_run0 :=
  box30664_4_gram4_run0_eq

private def box30664_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram4_run0 0 0 9 11 (-180569020917301) false).map Grid.toRows)
private def box30664_4_gram4_left : Option (Grid 12) := box30664_4_gram4_leftRows.map Grid.ofRows
private theorem box30664_4_gram4_left_eq : splitChild? row30664Orientation.signs box30664_4_gram4_run0 0 0 9 11 (-180569020917301) false = box30664_4_gram4_left := by decide +kernel

private def box30664_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram4_run0 0 0 9 11 (-180569020917301) true).map Grid.toRows)
private def box30664_4_gram4_right : Option (Grid 12) := box30664_4_gram4_rightRows.map Grid.ofRows
private theorem box30664_4_gram4_right_eq : splitChild? row30664Orientation.signs box30664_4_gram4_run0 0 0 9 11 (-180569020917301) true = box30664_4_gram4_right := by decide +kernel

private def box30664_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram4_left.bind (run row30664Orientation.signs 10 0x639573b653b6639553b67194b3a997b675b6b596))).map Grid.toRows)
private def box30664_4_gram5_run0 : Option (Grid 12) := box30664_4_gram5_run0Rows.map Grid.ofRows
private theorem box30664_4_gram5_run0_eq : (box30664_4_gram4_left.bind (run row30664Orientation.signs 10 0x639573b653b6639553b67194b3a997b675b6b596)) = box30664_4_gram5_run0 := by decide +kernel

private theorem box30664_4_gram5_run : box30664_4_gram4_left.bind (run row30664Orientation.signs 10 0x639573b653b6639553b67194b3a997b675b6b596) = box30664_4_gram5_run0 :=
  box30664_4_gram5_run0_eq

private def box30664_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram5_run0 0 0 6 7 (90745389818228) false).map Grid.toRows)
private def box30664_4_gram5_left : Option (Grid 12) := box30664_4_gram5_leftRows.map Grid.ofRows
private theorem box30664_4_gram5_left_eq : splitChild? row30664Orientation.signs box30664_4_gram5_run0 0 0 6 7 (90745389818228) false = box30664_4_gram5_left := by decide +kernel

private def box30664_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram5_run0 0 0 6 7 (90745389818228) true).map Grid.toRows)
private def box30664_4_gram5_right : Option (Grid 12) := box30664_4_gram5_rightRows.map Grid.ofRows
private theorem box30664_4_gram5_right_eq : splitChild? row30664Orientation.signs box30664_4_gram5_run0 0 0 6 7 (90745389818228) true = box30664_4_gram5_right := by decide +kernel

private def box30664_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram5_left.bind (run row30664Orientation.signs 32 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b67596738631b5b8a58695639571a486b376b350b3a893a793a593a193b173b0739853b152b05253b1504197312130312053b863b797b673b652b632b67386b27631b571942194709486b376b3b173b863549270924092b1529731312063b773b692b652b632b67386b2767194219486b376b363b797b673b692b67386b2765276))).map Grid.toRows)
private def box30664_4_gram6_run0 : Option (Grid 12) := box30664_4_gram6_run0Rows.map Grid.ofRows
private theorem box30664_4_gram6_run0_eq : (box30664_4_gram5_left.bind (run row30664Orientation.signs 32 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b67596738631b5b8a58695639571a486b376b350b3a893a793a593a193b173b0739853b152b05253b1504197312130312053b863b797b673b652b632b67386b27631b571942194709486b376b3b173b863549270924092b1529731312063b773b692b652b632b67386b2767194219486b376b363b797b673b692b67386b2765276)) = box30664_4_gram6_run0 := by decide +kernel

private def box30664_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram6_run0.bind (run row30664Orientation.signs 32 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b67596738631b5b8a58695639571a486b376b350b3a893a793a593a193b173b0739853b152b05253b1504197312130312053b863b797b673b652b632b67386b276))).map Grid.toRows)
private def box30664_4_gram6_run32 : Option (Grid 12) := box30664_4_gram6_run32Rows.map Grid.ofRows
private theorem box30664_4_gram6_run32_eq : (box30664_4_gram6_run0.bind (run row30664Orientation.signs 32 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b67596738631b5b8a58695639571a486b376b350b3a893a793a593a193b173b0739853b152b05253b1504197312130312053b863b797b673b652b632b67386b276)) = box30664_4_gram6_run32 := by decide +kernel

private def box30664_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram6_run32.bind (run row30664Orientation.signs 23 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b6))).map Grid.toRows)
private def box30664_4_gram6_run64 : Option (Grid 12) := box30664_4_gram6_run64Rows.map Grid.ofRows
private theorem box30664_4_gram6_run64_eq : (box30664_4_gram6_run32.bind (run row30664Orientation.signs 23 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b6)) = box30664_4_gram6_run64 := by decide +kernel

private theorem box30664_4_gram6_run : box30664_4_gram5_left.bind (run row30664Orientation.signs 87 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b67596738631b5b8a58695639571a486b376b350b3a893a793a593a193b173b0739853b152b05253b1504197312130312053b863b797b673b652b632b67386b27631b571942194709486b376b3b173b863549270924092b1529731312063b773b692b652b632b67386b2767194219486b376b363b797b673b692b67386b2765276) = box30664_4_gram6_run64 :=
  run_from_eq row30664Orientation.signs 32 55 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b67596738631b5b8a58695639571a486b376b350b3a893a793a593a193b173b0739853b152b05253b1504197312130312053b863b797b673b652b632b67386b27631b571942194709486b376b3b173b863549270924092b1529731312063b773b692b652b632b67386b2767194219486b376b363b797b673b692b67386b2765276 box30664_4_gram6_run0_eq (run_from_eq row30664Orientation.signs 32 23 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b67596738631b5b8a58695639571a486b376b350b3a893a793a593a193b173b0739853b152b05253b1504197312130312053b863b797b673b652b632b67386b276 box30664_4_gram6_run32_eq (box30664_4_gram6_run64_eq))

def box30664_4_gram6 : Tree 12 := .close 87 0x716575a471a4a75476b361b3a793a593a193758353b197315421b13021303120541053b8219797b673b692b632b67596738631b5b8a58695639571a486b376b350b3a893a793a593a193b173b0739853b152b05253b1504197312130312053b863b797b673b652b632b67386b27631b571942194709486b376b3b173b863549270924092b1529731312063b773b692b652b632b67386b2767194219486b376b363b797b673b692b67386b2765276
private theorem box30664_4_gram6_checked : box30664_4_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box30664_4_gram6_run (by decide +kernel)

private def box30664_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram5_right.bind (run row30664Orientation.signs 32 0x10a4a154a054a0b3a593b0534053b0435492409294529052a14243514251534152415041543154214321402132402140a23043203120321054ba53b842b732b6a2b5a1b531b5a0b5b8a563952194b17450b3a593b0434092b052914253b15041b4313120431042b771942194b174b473549271924092b1522190312097b673b692b652b632b6b2765276))).map Grid.toRows)
private def box30664_4_gram7_run0 : Option (Grid 12) := box30664_4_gram7_run0Rows.map Grid.ofRows
private theorem box30664_4_gram7_run0_eq : (box30664_4_gram5_right.bind (run row30664Orientation.signs 32 0x10a4a154a054a0b3a593b0534053b0435492409294529052a14243514251534152415041543154214321402132402140a23043203120321054ba53b842b732b6a2b5a1b531b5a0b5b8a563952194b17450b3a593b0434092b052914253b15041b4313120431042b771942194b174b473549271924092b1522190312097b673b692b652b632b6b2765276)) = box30664_4_gram7_run0 := by decide +kernel

private def box30664_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram7_run0.bind (run row30664Orientation.signs 32 0x10a4a154a054a0b3a593b0534053b0435492409294529052a14243514251534152415041543154214321402132402140a23043203120321054ba53b842b732b6a2b5a1b531b5a0b5b8a5))).map Grid.toRows)
private def box30664_4_gram7_run32 : Option (Grid 12) := box30664_4_gram7_run32Rows.map Grid.ofRows
private theorem box30664_4_gram7_run32_eq : (box30664_4_gram7_run0.bind (run row30664Orientation.signs 32 0x10a4a154a054a0b3a593b0534053b0435492409294529052a14243514251534152415041543154214321402132402140a23043203120321054ba53b842b732b6a2b5a1b531b5a0b5b8a5)) = box30664_4_gram7_run32 := by decide +kernel

private def box30664_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram7_run32.bind (run row30664Orientation.signs 5 0x10a4a154a054a0b3a593))).map Grid.toRows)
private def box30664_4_gram7_run64 : Option (Grid 12) := box30664_4_gram7_run64Rows.map Grid.ofRows
private theorem box30664_4_gram7_run64_eq : (box30664_4_gram7_run32.bind (run row30664Orientation.signs 5 0x10a4a154a054a0b3a593)) = box30664_4_gram7_run64 := by decide +kernel

private theorem box30664_4_gram7_run : box30664_4_gram5_right.bind (run row30664Orientation.signs 69 0x10a4a154a054a0b3a593b0534053b0435492409294529052a14243514251534152415041543154214321402132402140a23043203120321054ba53b842b732b6a2b5a1b531b5a0b5b8a563952194b17450b3a593b0434092b052914253b15041b4313120431042b771942194b174b473549271924092b1522190312097b673b692b652b632b6b2765276) = box30664_4_gram7_run64 :=
  run_from_eq row30664Orientation.signs 32 37 0x10a4a154a054a0b3a593b0534053b0435492409294529052a14243514251534152415041543154214321402132402140a23043203120321054ba53b842b732b6a2b5a1b531b5a0b5b8a563952194b17450b3a593b0434092b052914253b15041b4313120431042b771942194b174b473549271924092b1522190312097b673b692b652b632b6b2765276 box30664_4_gram7_run0_eq (run_from_eq row30664Orientation.signs 32 5 0x10a4a154a054a0b3a593b0534053b0435492409294529052a14243514251534152415041543154214321402132402140a23043203120321054ba53b842b732b6a2b5a1b531b5a0b5b8a5 box30664_4_gram7_run32_eq (box30664_4_gram7_run64_eq))

def box30664_4_gram7 : Tree 12 := .close 69 0x10a4a154a054a0b3a593b0534053b0435492409294529052a14243514251534152415041543154214321402132402140a23043203120321054ba53b842b732b6a2b5a1b531b5a0b5b8a563952194b17450b3a593b0434092b052914253b15041b4313120431042b771942194b174b473549271924092b1522190312097b673b692b652b632b6b2765276
private theorem box30664_4_gram7_checked : box30664_4_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box30664_4_gram7_run (by decide +kernel)

def box30664_4_gram5 : Tree 12 := .split 10 0x639573b653b6639553b67194b3a997b675b6b596 6 7 (90745389818228) box30664_4_gram6 box30664_4_gram7
private theorem box30664_4_gram5_checked : box30664_4_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box30664_4_gram5_run box30664_4_gram5_left_eq box30664_4_gram5_right_eq box30664_4_gram6_checked box30664_4_gram7_checked

private def box30664_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram4_right.bind (run row30664Orientation.signs 30 0x20515241504152313120321054ba53b832b6b49631b5b1952194b1746492b19271924092974291424291219094bab3a9a5b853b864b792b6b596b492))).map Grid.toRows)
private def box30664_4_gram8_run0 : Option (Grid 12) := box30664_4_gram8_run0Rows.map Grid.ofRows
private theorem box30664_4_gram8_run0_eq : (box30664_4_gram4_right.bind (run row30664Orientation.signs 30 0x20515241504152313120321054ba53b832b6b49631b5b1952194b1746492b19271924092974291424291219094bab3a9a5b853b864b792b6b596b492)) = box30664_4_gram8_run0 := by decide +kernel

private theorem box30664_4_gram8_run : box30664_4_gram4_right.bind (run row30664Orientation.signs 30 0x20515241504152313120321054ba53b832b6b49631b5b1952194b1746492b19271924092974291424291219094bab3a9a5b853b864b792b6b596b492) = box30664_4_gram8_run0 :=
  box30664_4_gram8_run0_eq

def box30664_4_gram8 : Tree 12 := .close 30 0x20515241504152313120321054ba53b832b6b49631b5b1952194b1746492b19271924092974291424291219094bab3a9a5b853b864b792b6b596b492
private theorem box30664_4_gram8_checked : box30664_4_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30664_4_gram8_run (by decide +kernel)

def box30664_4_gram4 : Tree 12 := .split 3 0x7194719297b6 9 11 (-180569020917301) box30664_4_gram5 box30664_4_gram8
private theorem box30664_4_gram4_checked : box30664_4_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30664_4_gram4_run box30664_4_gram4_left_eq box30664_4_gram4_right_eq box30664_4_gram5_checked box30664_4_gram8_checked

def box30664_4_gram2 : Tree 12 := .split 1 0xb195 6 7 (67545793703079) box30664_4_gram3 box30664_4_gram4
private theorem box30664_4_gram2_checked : box30664_4_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30664_4_gram2_run box30664_4_gram2_left_eq box30664_4_gram2_right_eq box30664_4_gram3_checked box30664_4_gram4_checked

private def box30664_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram1_right.bind (run row30664Orientation.signs 21 0x92505230521053b892b632b6b596b8a5b3a5b985b29442915041219094ba54baa5b853b892b6b596b492))).map Grid.toRows)
private def box30664_4_gram9_run0 : Option (Grid 12) := box30664_4_gram9_run0Rows.map Grid.ofRows
private theorem box30664_4_gram9_run0_eq : (box30664_4_gram1_right.bind (run row30664Orientation.signs 21 0x92505230521053b892b632b6b596b8a5b3a5b985b29442915041219094ba54baa5b853b892b6b596b492)) = box30664_4_gram9_run0 := by decide +kernel

private theorem box30664_4_gram9_run : box30664_4_gram1_right.bind (run row30664Orientation.signs 21 0x92505230521053b892b632b6b596b8a5b3a5b985b29442915041219094ba54baa5b853b892b6b596b492) = box30664_4_gram9_run0 :=
  box30664_4_gram9_run0_eq

def box30664_4_gram9 : Tree 12 := .close 21 0x92505230521053b892b632b6b596b8a5b3a5b985b29442915041219094ba54baa5b853b892b6b596b492
private theorem box30664_4_gram9_checked : box30664_4_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_4_gram9_run (by decide +kernel)

def box30664_4_gram1 : Tree 12 := .split 1 0xb276 9 11 (-154394671440626) box30664_4_gram2 box30664_4_gram9
private theorem box30664_4_gram1_checked : box30664_4_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_4_gram1_run box30664_4_gram1_left_eq box30664_4_gram1_right_eq box30664_4_gram2_checked box30664_4_gram9_checked

private def box30664_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram0_right.bind (run row30664Orientation.signs 3 0xb47373b67162))).map Grid.toRows)
private def box30664_4_gram10_run0 : Option (Grid 12) := box30664_4_gram10_run0Rows.map Grid.ofRows
private theorem box30664_4_gram10_run0_eq : (box30664_4_gram0_right.bind (run row30664Orientation.signs 3 0xb47373b67162)) = box30664_4_gram10_run0 := by decide +kernel

private theorem box30664_4_gram10_run : box30664_4_gram0_right.bind (run row30664Orientation.signs 3 0xb47373b67162) = box30664_4_gram10_run0 :=
  box30664_4_gram10_run0_eq

private def box30664_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram10_run0 0 0 9 11 (-154394671440626) false).map Grid.toRows)
private def box30664_4_gram10_left : Option (Grid 12) := box30664_4_gram10_leftRows.map Grid.ofRows
private theorem box30664_4_gram10_left_eq : splitChild? row30664Orientation.signs box30664_4_gram10_run0 0 0 9 11 (-154394671440626) false = box30664_4_gram10_left := by decide +kernel

private def box30664_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram10_run0 0 0 9 11 (-154394671440626) true).map Grid.toRows)
private def box30664_4_gram10_right : Option (Grid 12) := box30664_4_gram10_rightRows.map Grid.ofRows
private theorem box30664_4_gram10_right_eq : splitChild? row30664Orientation.signs box30664_4_gram10_run0 0 0 9 11 (-154394671440626) true = box30664_4_gram10_right := by decide +kernel

private def box30664_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram10_left.bind (run row30664Orientation.signs 7 0x64ba7194709297b6b596b195b093))).map Grid.toRows)
private def box30664_4_gram11_run0 : Option (Grid 12) := box30664_4_gram11_run0Rows.map Grid.ofRows
private theorem box30664_4_gram11_run0_eq : (box30664_4_gram10_left.bind (run row30664Orientation.signs 7 0x64ba7194709297b6b596b195b093)) = box30664_4_gram11_run0 := by decide +kernel

private theorem box30664_4_gram11_run : box30664_4_gram10_left.bind (run row30664Orientation.signs 7 0x64ba7194709297b6b596b195b093) = box30664_4_gram11_run0 :=
  box30664_4_gram11_run0_eq

private def box30664_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram11_run0 0 0 6 7 (160344178163677) false).map Grid.toRows)
private def box30664_4_gram11_left : Option (Grid 12) := box30664_4_gram11_leftRows.map Grid.ofRows
private theorem box30664_4_gram11_left_eq : splitChild? row30664Orientation.signs box30664_4_gram11_run0 0 0 6 7 (160344178163677) false = box30664_4_gram11_left := by decide +kernel

private def box30664_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram11_run0 0 0 6 7 (160344178163677) true).map Grid.toRows)
private def box30664_4_gram11_right : Option (Grid 12) := box30664_4_gram11_rightRows.map Grid.ofRows
private theorem box30664_4_gram11_right_eq : splitChild? row30664Orientation.signs box30664_4_gram11_run0 0 0 6 7 (160344178163677) true = box30664_4_gram11_right := by decide +kernel

private def box30664_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram11_left.bind (run row30664Orientation.signs 6 0xb0727094a7b697b673b6b276))).map Grid.toRows)
private def box30664_4_gram12_run0 : Option (Grid 12) := box30664_4_gram12_run0Rows.map Grid.ofRows
private theorem box30664_4_gram12_run0_eq : (box30664_4_gram11_left.bind (run row30664Orientation.signs 6 0xb0727094a7b697b673b6b276)) = box30664_4_gram12_run0 := by decide +kernel

private theorem box30664_4_gram12_run : box30664_4_gram11_left.bind (run row30664Orientation.signs 6 0xb0727094a7b697b673b6b276) = box30664_4_gram12_run0 :=
  box30664_4_gram12_run0_eq

private def box30664_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram12_run0 0 0 9 11 (-180569020917301) false).map Grid.toRows)
private def box30664_4_gram12_left : Option (Grid 12) := box30664_4_gram12_leftRows.map Grid.ofRows
private theorem box30664_4_gram12_left_eq : splitChild? row30664Orientation.signs box30664_4_gram12_run0 0 0 9 11 (-180569020917301) false = box30664_4_gram12_left := by decide +kernel

private def box30664_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_4_gram12_run0 0 0 9 11 (-180569020917301) true).map Grid.toRows)
private def box30664_4_gram12_right : Option (Grid 12) := box30664_4_gram12_rightRows.map Grid.ofRows
private theorem box30664_4_gram12_right_eq : splitChild? row30664Orientation.signs box30664_4_gram12_run0 0 0 9 11 (-180569020917301) true = box30664_4_gram12_right := by decide +kernel

private def box30664_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram12_left.bind (run row30664Orientation.signs 32 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094b17450a3a593a093b0437062504171905260b43054ba409753b6b07663956095906550b3a593b043b192b0627062504154ba43ba53b8b4a753b6b8a563956095a065a76450b3a593b043b0726072504154ba43ba53b864b7b4a753b6a7b5b8a5639571947094a5937092a6b9b3a96497439797b675b653b652b6b596b195b093))).map Grid.toRows)
private def box30664_4_gram13_run0 : Option (Grid 12) := box30664_4_gram13_run0Rows.map Grid.ofRows
private theorem box30664_4_gram13_run0_eq : (box30664_4_gram12_left.bind (run row30664Orientation.signs 32 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094b17450a3a593a093b0437062504171905260b43054ba409753b6b07663956095906550b3a593b043b192b0627062504154ba43ba53b8b4a753b6b8a563956095a065a76450b3a593b043b0726072504154ba43ba53b864b7b4a753b6a7b5b8a5639571947094a5937092a6b9b3a96497439797b675b653b652b6b596b195b093)) = box30664_4_gram13_run0 := by decide +kernel

private def box30664_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram13_run0.bind (run row30664Orientation.signs 32 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094b17450a3a593a093b0437062504171905260b43054ba409753b6b07663956095906550b3a593b043b192b0627062504154ba43ba53b8b4a753b6b8a563956095))).map Grid.toRows)
private def box30664_4_gram13_run32 : Option (Grid 12) := box30664_4_gram13_run32Rows.map Grid.ofRows
private theorem box30664_4_gram13_run32_eq : (box30664_4_gram13_run0.bind (run row30664Orientation.signs 32 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094b17450a3a593a093b0437062504171905260b43054ba409753b6b07663956095906550b3a593b043b192b0627062504154ba43ba53b8b4a753b6b8a563956095)) = box30664_4_gram13_run32 := by decide +kernel

private def box30664_4_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram13_run32.bind (run row30664Orientation.signs 29 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094))).map Grid.toRows)
private def box30664_4_gram13_run64 : Option (Grid 12) := box30664_4_gram13_run64Rows.map Grid.ofRows
private theorem box30664_4_gram13_run64_eq : (box30664_4_gram13_run32.bind (run row30664Orientation.signs 29 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094)) = box30664_4_gram13_run64 := by decide +kernel

private theorem box30664_4_gram13_run : box30664_4_gram12_left.bind (run row30664Orientation.signs 93 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094b17450a3a593a093b0437062504171905260b43054ba409753b6b07663956095906550b3a593b043b192b0627062504154ba43ba53b8b4a753b6b8a563956095a065a76450b3a593b043b0726072504154ba43ba53b864b7b4a753b6a7b5b8a5639571947094a5937092a6b9b3a96497439797b675b653b652b6b596b195b093) = box30664_4_gram13_run64 :=
  run_from_eq row30664Orientation.signs 32 61 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094b17450a3a593a093b0437062504171905260b43054ba409753b6b07663956095906550b3a593b043b192b0627062504154ba43ba53b8b4a753b6b8a563956095a065a76450b3a593b043b0726072504154ba43ba53b864b7b4a753b6a7b5b8a5639571947094a5937092a6b9b3a96497439797b675b653b652b6b596b195b093 box30664_4_gram13_run0_eq (run_from_eq row30664Orientation.signs 32 29 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094b17450a3a593a093b0437062504171905260b43054ba409753b6b07663956095906550b3a593b043b192b0627062504154ba43ba53b8b4a753b6b8a563956095 box30664_4_gram13_run32_eq (box30664_4_gram13_run64_eq))

def box30664_4_gram13 : Tree 12 := .close 93 0x504154909470974054104097906550b3b04360727062b0524391504153b043b031b05290b19052609750b250b43054ba43ba4097b07660957094b17450a3a593a093b0437062504171905260b43054ba409753b6b07663956095906550b3a593b043b192b0627062504154ba43ba53b8b4a753b6b8a563956095a065a76450b3a593b043b0726072504154ba43ba53b864b7b4a753b6a7b5b8a5639571947094a5937092a6b9b3a96497439797b675b653b652b6b596b195b093
private theorem box30664_4_gram13_checked : box30664_4_gram13.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box30664_4_gram13_run (by decide +kernel)

private def box30664_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram12_right.bind (run row30664Orientation.signs 21 0xb08780b5b8a5b095b075709480b3b09380737092504194ba54bab3a9a5b897b675b692b6b596b294b492))).map Grid.toRows)
private def box30664_4_gram14_run0 : Option (Grid 12) := box30664_4_gram14_run0Rows.map Grid.ofRows
private theorem box30664_4_gram14_run0_eq : (box30664_4_gram12_right.bind (run row30664Orientation.signs 21 0xb08780b5b8a5b095b075709480b3b09380737092504194ba54bab3a9a5b897b675b692b6b596b294b492)) = box30664_4_gram14_run0 := by decide +kernel

private theorem box30664_4_gram14_run : box30664_4_gram12_right.bind (run row30664Orientation.signs 21 0xb08780b5b8a5b095b075709480b3b09380737092504194ba54bab3a9a5b897b675b692b6b596b294b492) = box30664_4_gram14_run0 :=
  box30664_4_gram14_run0_eq

def box30664_4_gram14 : Tree 12 := .close 21 0xb08780b5b8a5b095b075709480b3b09380737092504194ba54bab3a9a5b897b675b692b6b596b294b492
private theorem box30664_4_gram14_checked : box30664_4_gram14.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box30664_4_gram14_run (by decide +kernel)

def box30664_4_gram12 : Tree 12 := .split 6 0xb0727094a7b697b673b6b276 9 11 (-180569020917301) box30664_4_gram13 box30664_4_gram14
private theorem box30664_4_gram12_checked : box30664_4_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box30664_4_gram12_run box30664_4_gram12_left_eq box30664_4_gram12_right_eq box30664_4_gram13_checked box30664_4_gram14_checked

private def box30664_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram11_right.bind (run row30664Orientation.signs 32 0xb07440b3b0437062439131b094bab4a743a6a7b5b0a56095b075a075b1746473b19271927092b072504164b754b74397a7b697b675b673b6b496b27664736072))).map Grid.toRows)
private def box30664_4_gram15_run0 : Option (Grid 12) := box30664_4_gram15_run0Rows.map Grid.ofRows
private theorem box30664_4_gram15_run0_eq : (box30664_4_gram11_right.bind (run row30664Orientation.signs 32 0xb07440b3b0437062439131b094bab4a743a6a7b5b0a56095b075a075b1746473b19271927092b072504164b754b74397a7b697b675b673b6b496b27664736072)) = box30664_4_gram15_run0 := by decide +kernel

private theorem box30664_4_gram15_run : box30664_4_gram11_right.bind (run row30664Orientation.signs 32 0xb07440b3b0437062439131b094bab4a743a6a7b5b0a56095b075a075b1746473b19271927092b072504164b754b74397a7b697b675b673b6b496b27664736072) = box30664_4_gram15_run0 :=
  box30664_4_gram15_run0_eq

def box30664_4_gram15 : Tree 12 := .close 32 0xb07440b3b0437062439131b094bab4a743a6a7b5b0a56095b075a075b1746473b19271927092b072504164b754b74397a7b697b675b673b6b496b27664736072
private theorem box30664_4_gram15_checked : box30664_4_gram15.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box30664_4_gram15_run (by decide +kernel)

def box30664_4_gram11 : Tree 12 := .split 7 0x64ba7194709297b6b596b195b093 6 7 (160344178163677) box30664_4_gram12 box30664_4_gram15
private theorem box30664_4_gram11_checked : box30664_4_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box30664_4_gram11_run box30664_4_gram11_left_eq box30664_4_gram11_right_eq box30664_4_gram12_checked box30664_4_gram15_checked

private def box30664_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_4_gram10_right.bind (run row30664Orientation.signs 16 0x52905230521053b892b632b6b596b8a5b985b294504154bab3a9a5b8b596b492))).map Grid.toRows)
private def box30664_4_gram16_run0 : Option (Grid 12) := box30664_4_gram16_run0Rows.map Grid.ofRows
private theorem box30664_4_gram16_run0_eq : (box30664_4_gram10_right.bind (run row30664Orientation.signs 16 0x52905230521053b892b632b6b596b8a5b985b294504154bab3a9a5b8b596b492)) = box30664_4_gram16_run0 := by decide +kernel

private theorem box30664_4_gram16_run : box30664_4_gram10_right.bind (run row30664Orientation.signs 16 0x52905230521053b892b632b6b596b8a5b985b294504154bab3a9a5b8b596b492) = box30664_4_gram16_run0 :=
  box30664_4_gram16_run0_eq

def box30664_4_gram16 : Tree 12 := .close 16 0x52905230521053b892b632b6b596b8a5b985b294504154bab3a9a5b8b596b492
private theorem box30664_4_gram16_checked : box30664_4_gram16.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30664_4_gram16_run (by decide +kernel)

def box30664_4_gram10 : Tree 12 := .split 3 0xb47373b67162 9 11 (-154394671440626) box30664_4_gram11 box30664_4_gram16
private theorem box30664_4_gram10_checked : box30664_4_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_4_gram10_run box30664_4_gram10_left_eq box30664_4_gram10_right_eq box30664_4_gram11_checked box30664_4_gram16_checked

def box30664_4_gram0 : Tree 12 := .split 11 0xb9a69853a6b853b821947094a6b34092974240912190 6 7 (113944985933378) box30664_4_gram1 box30664_4_gram10
private theorem box30664_4_gram0_checked : box30664_4_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_4_start = true :=
  Tree.checkToFrom_split_eq box30664_4_gram0_run box30664_4_gram0_left_eq box30664_4_gram0_right_eq box30664_4_gram1_checked box30664_4_gram10_checked

def box30664_4 : CoherenceTree 12 := .box box30664_4_gram0

theorem box30664_4_checked : box30664_4.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30664_4_gram0)
    box30664_4_start_eq box30664_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
