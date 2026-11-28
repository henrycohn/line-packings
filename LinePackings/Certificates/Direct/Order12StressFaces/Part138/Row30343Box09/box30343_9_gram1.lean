module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box09.Bounds

/-! # Gram checks for row 30343 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_9_gram1_run : box30343_9_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_9_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_9_gram0_left

private def box30343_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram0_left 0 0 1 7 (-136040553696288) false).map Grid.toRows)
private def box30343_9_gram1_left : Option (Grid 12) := box30343_9_gram1_leftRows.map Grid.ofRows
private theorem box30343_9_gram1_left_eq : splitChild? row30343Orientation.signs box30343_9_gram0_left 0 0 1 7 (-136040553696288) false = box30343_9_gram1_left := by decide +kernel

private def box30343_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram0_left 0 0 1 7 (-136040553696288) true).map Grid.toRows)
private def box30343_9_gram1_right : Option (Grid 12) := box30343_9_gram1_rightRows.map Grid.ofRows
private theorem box30343_9_gram1_right_eq : splitChild? row30343Orientation.signs box30343_9_gram0_left 0 0 1 7 (-136040553696288) true = box30343_9_gram1_right := by decide +kernel

private theorem box30343_9_gram2_run : box30343_9_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_9_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_9_gram1_left

private def box30343_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram1_left 0 0 4 7 (-71862173013333) false).map Grid.toRows)
private def box30343_9_gram2_left : Option (Grid 12) := box30343_9_gram2_leftRows.map Grid.ofRows
private theorem box30343_9_gram2_left_eq : splitChild? row30343Orientation.signs box30343_9_gram1_left 0 0 4 7 (-71862173013333) false = box30343_9_gram2_left := by decide +kernel

private def box30343_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram1_left 0 0 4 7 (-71862173013333) true).map Grid.toRows)
private def box30343_9_gram2_right : Option (Grid 12) := box30343_9_gram2_rightRows.map Grid.ofRows
private theorem box30343_9_gram2_right_eq : splitChild? row30343Orientation.signs box30343_9_gram1_left 0 0 4 7 (-71862173013333) true = box30343_9_gram2_right := by decide +kernel

private def box30343_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram2_left.bind (run row30343Orientation.signs 32 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b875b4ba74))).map Grid.toRows)
private def box30343_9_gram3_run0 : Option (Grid 12) := box30343_9_gram3_run0Rows.map Grid.ofRows
private theorem box30343_9_gram3_run0_eq : (box30343_9_gram2_left.bind (run row30343Orientation.signs 32 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b875b4ba74)) = box30343_9_gram3_run0 := by decide +kernel

private def box30343_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram3_run0.bind (run row30343Orientation.signs 8 0x74ba91a4ba74a1747193547174ba93b8))).map Grid.toRows)
private def box30343_9_gram3_run32 : Option (Grid 12) := box30343_9_gram3_run32Rows.map Grid.ofRows
private theorem box30343_9_gram3_run32_eq : (box30343_9_gram3_run0.bind (run row30343Orientation.signs 8 0x74ba91a4ba74a1747193547174ba93b8)) = box30343_9_gram3_run32 := by decide +kernel

private theorem box30343_9_gram3_run : box30343_9_gram2_left.bind (run row30343Orientation.signs 40 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b875b4ba74) = box30343_9_gram3_run32 :=
  run_from_eq row30343Orientation.signs 32 8 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b875b4ba74 box30343_9_gram3_run0_eq (box30343_9_gram3_run32_eq)

private def box30343_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram3_run32 0 0 1 7 (-162308173328929) false).map Grid.toRows)
private def box30343_9_gram3_left : Option (Grid 12) := box30343_9_gram3_leftRows.map Grid.ofRows
private theorem box30343_9_gram3_left_eq : splitChild? row30343Orientation.signs box30343_9_gram3_run32 0 0 1 7 (-162308173328929) false = box30343_9_gram3_left := by decide +kernel

private def box30343_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram3_run32 0 0 1 7 (-162308173328929) true).map Grid.toRows)
private def box30343_9_gram3_right : Option (Grid 12) := box30343_9_gram3_rightRows.map Grid.ofRows
private theorem box30343_9_gram3_right_eq : splitChild? row30343Orientation.signs box30343_9_gram3_run32 0 0 1 7 (-162308173328929) true = box30343_9_gram3_right := by decide +kernel

private def box30343_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram3_left.bind (run row30343Orientation.signs 32 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b6429672b5b295a5b495b485b475b4a1b481b471b491a4a894b694b154b39175415341a041543181b964a993b843b853b7a1b73197b38792a6a9b497b487b475b4a1b491a4ba74b174b154719354714071754153419531543174ba93b843b8b6a864a853b7a1b73197b38797b487b475b4a1b491a4a894ba74a174b154719354717541))).map Grid.toRows)
private def box30343_9_gram4_run0 : Option (Grid 12) := box30343_9_gram4_run0Rows.map Grid.ofRows
private theorem box30343_9_gram4_run0_eq : (box30343_9_gram3_left.bind (run row30343Orientation.signs 32 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b6429672b5b295a5b495b485b475b4a1b481b471b491a4a894b694b154b39175415341a041543181b964a993b843b853b7a1b73197b38792a6a9b497b487b475b4a1b491a4ba74b174b154719354714071754153419531543174ba93b843b8b6a864a853b7a1b73197b38797b487b475b4a1b491a4a894ba74a174b154719354717541)) = box30343_9_gram4_run0 := by decide +kernel

private def box30343_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram4_run0.bind (run row30343Orientation.signs 32 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b6429672b5b295a5b495b485b475b4a1b481b471b491a4a894b694b154b39175415341a041543181b964a993b843b853b7a1b73197b38792a6a9b497b487b475b4a1b4))).map Grid.toRows)
private def box30343_9_gram4_run32 : Option (Grid 12) := box30343_9_gram4_run32Rows.map Grid.ofRows
private theorem box30343_9_gram4_run32_eq : (box30343_9_gram4_run0.bind (run row30343Orientation.signs 32 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b6429672b5b295a5b495b485b475b4a1b481b471b491a4a894b694b154b39175415341a041543181b964a993b843b853b7a1b73197b38792a6a9b497b487b475b4a1b4)) = box30343_9_gram4_run32 := by decide +kernel

private def box30343_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram4_run32.bind (run row30343Orientation.signs 32 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b64296))).map Grid.toRows)
private def box30343_9_gram4_run64 : Option (Grid 12) := box30343_9_gram4_run64Rows.map Grid.ofRows
private theorem box30343_9_gram4_run64_eq : (box30343_9_gram4_run32.bind (run row30343Orientation.signs 32 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b64296)) = box30343_9_gram4_run64 := by decide +kernel

private def box30343_9_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram4_run64.bind (run row30343Orientation.signs 28 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b73197))).map Grid.toRows)
private def box30343_9_gram4_run96 : Option (Grid 12) := box30343_9_gram4_run96Rows.map Grid.ofRows
private theorem box30343_9_gram4_run96_eq : (box30343_9_gram4_run64.bind (run row30343Orientation.signs 28 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b73197)) = box30343_9_gram4_run96 := by decide +kernel

private theorem box30343_9_gram4_run : box30343_9_gram3_left.bind (run row30343Orientation.signs 124 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b6429672b5b295a5b495b485b475b4a1b481b471b491a4a894b694b154b39175415341a041543181b964a993b843b853b7a1b73197b38792a6a9b497b487b475b4a1b491a4ba74b174b154719354714071754153419531543174ba93b843b8b6a864a853b7a1b73197b38797b487b475b4a1b491a4a894ba74a174b154719354717541) = box30343_9_gram4_run96 :=
  run_from_eq row30343Orientation.signs 32 92 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b6429672b5b295a5b495b485b475b4a1b481b471b491a4a894b694b154b39175415341a041543181b964a993b843b853b7a1b73197b38792a6a9b497b487b475b4a1b491a4ba74b174b154719354714071754153419531543174ba93b843b8b6a864a853b7a1b73197b38797b487b475b4a1b491a4a894ba74a174b154719354717541 box30343_9_gram4_run0_eq (run_from_eq row30343Orientation.signs 32 60 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b6429672b5b295a5b495b485b475b4a1b481b471b491a4a894b694b154b39175415341a041543181b964a993b843b853b7a1b73197b38792a6a9b497b487b475b4a1b4 box30343_9_gram4_run32_eq (run_from_eq row30343Orientation.signs 32 28 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b64296 box30343_9_gram4_run64_eq (box30343_9_gram4_run96_eq)))

def box30343_9_gram4 : Tree 12 := .close 124 0x812021ba82b9b2a8a1b7b1a792a6a296a285a9b4a5b485b4a1b481b4ba74b174b254b154547174514251754154319270823043b853b731978097908742b690a675b471b491a4b6949084b25472543254b1546052b3918071425175415341a04170415431403143b865a864a850a853b7a1b7319742b6429672b5b295a5b495b485b475b4a1b481b471b491a4a894b694b154b39175415341a041543181b964a993b843b853b7a1b73197b38792a6a9b497b487b475b4a1b491a4ba74b174b154719354714071754153419531543174ba93b843b8b6a864a853b7a1b73197b38797b487b475b4a1b491a4a894ba74a174b154719354717541
private theorem box30343_9_gram4_checked : box30343_9_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram4_run (by decide +kernel)

private def box30343_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram3_right.bind (run row30343Orientation.signs 32 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b1547083605254714251821065a850878076a5b485b475b4708380766052547165a8508742b6807621b5a5b485b475b481b4b2545471425142b675b4b254b1545471425175b46052547182b981b976a865a8508742b6a2964296b29587b4a5b495b475b4a894b694ba74b174b154547174ba64a9b6a892a675b49584ba7454717041))).map Grid.toRows)
private def box30343_9_gram5_run0 : Option (Grid 12) := box30343_9_gram5_run0Rows.map Grid.ofRows
private theorem box30343_9_gram5_run0_eq : (box30343_9_gram3_right.bind (run row30343Orientation.signs 32 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b1547083605254714251821065a850878076a5b485b475b4708380766052547165a8508742b6807621b5a5b485b475b481b4b2545471425142b675b4b254b1545471425175b46052547182b981b976a865a8508742b6a2964296b29587b4a5b495b475b4a894b694ba74b174b154547174ba64a9b6a892a675b49584ba7454717041)) = box30343_9_gram5_run0 := by decide +kernel

private def box30343_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram5_run0.bind (run row30343Orientation.signs 32 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b1547083605254714251821065a850878076a5b485b475b4708380766052547165a8508742b6807621b5a5b485b475b481b4b2545471425142b675b4b254b1545471))).map Grid.toRows)
private def box30343_9_gram5_run32 : Option (Grid 12) := box30343_9_gram5_run32Rows.map Grid.ofRows
private theorem box30343_9_gram5_run32_eq : (box30343_9_gram5_run0.bind (run row30343Orientation.signs 32 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b1547083605254714251821065a850878076a5b485b475b4708380766052547165a8508742b6807621b5a5b485b475b481b4b2545471425142b675b4b254b1545471)) = box30343_9_gram5_run32 := by decide +kernel

private def box30343_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram5_run32.bind (run row30343Orientation.signs 32 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b154))).map Grid.toRows)
private def box30343_9_gram5_run64 : Option (Grid 12) := box30343_9_gram5_run64Rows.map Grid.ofRows
private theorem box30343_9_gram5_run64_eq : (box30343_9_gram5_run32.bind (run row30343Orientation.signs 32 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b154)) = box30343_9_gram5_run64 := by decide +kernel

private def box30343_9_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram5_run64.bind (run row30343Orientation.signs 14 0x82ba21baa2868076b25470836052821042ba21ba5087a28680767083))).map Grid.toRows)
private def box30343_9_gram5_run96 : Option (Grid 12) := box30343_9_gram5_run96Rows.map Grid.ofRows
private theorem box30343_9_gram5_run96_eq : (box30343_9_gram5_run64.bind (run row30343Orientation.signs 14 0x82ba21baa2868076b25470836052821042ba21ba5087a28680767083)) = box30343_9_gram5_run96 := by decide +kernel

private theorem box30343_9_gram5_run : box30343_9_gram3_right.bind (run row30343Orientation.signs 110 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b1547083605254714251821065a850878076a5b485b475b4708380766052547165a8508742b6807621b5a5b485b475b481b4b2545471425142b675b4b254b1545471425175b46052547182b981b976a865a8508742b6a2964296b29587b4a5b495b475b4a894b694ba74b174b154547174ba64a9b6a892a675b49584ba7454717041) = box30343_9_gram5_run96 :=
  run_from_eq row30343Orientation.signs 32 78 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b1547083605254714251821065a850878076a5b485b475b4708380766052547165a8508742b6807621b5a5b485b475b481b4b2545471425142b675b4b254b1545471425175b46052547182b981b976a865a8508742b6a2964296b29587b4a5b495b475b4a894b694ba74b174b154547174ba64a9b6a892a675b49584ba7454717041 box30343_9_gram5_run0_eq (run_from_eq row30343Orientation.signs 32 46 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b1547083605254714251821065a850878076a5b485b475b4708380766052547165a8508742b6807621b5a5b485b475b481b4b2545471425142b675b4b254b1545471 box30343_9_gram5_run32_eq (run_from_eq row30343Orientation.signs 32 14 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b154 box30343_9_gram5_run64_eq (box30343_9_gram5_run96_eq)))

private def box30343_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram5_run96 0 0 4 7 (-87218312125363) false).map Grid.toRows)
private def box30343_9_gram5_left : Option (Grid 12) := box30343_9_gram5_leftRows.map Grid.ofRows
private theorem box30343_9_gram5_left_eq : splitChild? row30343Orientation.signs box30343_9_gram5_run96 0 0 4 7 (-87218312125363) false = box30343_9_gram5_left := by decide +kernel

private def box30343_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram5_run96 0 0 4 7 (-87218312125363) true).map Grid.toRows)
private def box30343_9_gram5_right : Option (Grid 12) := box30343_9_gram5_rightRows.map Grid.ofRows
private theorem box30343_9_gram5_right_eq : splitChild? row30343Orientation.signs box30343_9_gram5_run96 0 0 4 7 (-87218312125363) true = box30343_9_gram5_right := by decide +kernel

private def box30343_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram5_left.bind (run row30343Orientation.signs 12 0x429892a6a28682a5a2854285a9b4a5b485b4ba7454718210))).map Grid.toRows)
private def box30343_9_gram6_run0 : Option (Grid 12) := box30343_9_gram6_run0Rows.map Grid.ofRows
private theorem box30343_9_gram6_run0_eq : (box30343_9_gram5_left.bind (run row30343Orientation.signs 12 0x429892a6a28682a5a2854285a9b4a5b485b4ba7454718210)) = box30343_9_gram6_run0 := by decide +kernel

private theorem box30343_9_gram6_run : box30343_9_gram5_left.bind (run row30343Orientation.signs 12 0x429892a6a28682a5a2854285a9b4a5b485b4ba7454718210) = box30343_9_gram6_run0 :=
  box30343_9_gram6_run0_eq

def box30343_9_gram6 : Tree 12 := .close 12 0x429892a6a28682a5a2854285a9b4a5b485b4ba7454718210
private theorem box30343_9_gram6_checked : box30343_9_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram6_run (by decide +kernel)

private def box30343_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram5_right.bind (run row30343Orientation.signs 16 0x42b8429892a6a286b2a582a5a285a9b4a8b4a5b485b4ba74a582547175418210))).map Grid.toRows)
private def box30343_9_gram7_run0 : Option (Grid 12) := box30343_9_gram7_run0Rows.map Grid.ofRows
private theorem box30343_9_gram7_run0_eq : (box30343_9_gram5_right.bind (run row30343Orientation.signs 16 0x42b8429892a6a286b2a582a5a285a9b4a8b4a5b485b4ba74a582547175418210)) = box30343_9_gram7_run0 := by decide +kernel

private theorem box30343_9_gram7_run : box30343_9_gram5_right.bind (run row30343Orientation.signs 16 0x42b8429892a6a286b2a582a5a285a9b4a8b4a5b485b4ba74a582547175418210) = box30343_9_gram7_run0 :=
  box30343_9_gram7_run0_eq

def box30343_9_gram7 : Tree 12 := .close 16 0x42b8429892a6a286b2a582a5a285a9b4a8b4a5b485b4ba74a582547175418210
private theorem box30343_9_gram7_checked : box30343_9_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram7_run (by decide +kernel)

def box30343_9_gram5 : Tree 12 := .split 110 0x82ba21baa2868076b25470836052821042ba21ba5087a286807670836052821021ba65a85087a2868076a5b470836052821021ba5087a2868076708360525471821021ba65a8a1b75087a2868076a5b485b475b4a1b481b4b254b1547083605254714251821065a850878076a5b485b475b4708380766052547165a8508742b6807621b5a5b485b475b481b4b2545471425142b675b4b254b1545471425175b46052547182b981b976a865a8508742b6a2964296b29587b4a5b495b475b4a894b694ba74b174b154547174ba64a9b6a892a675b49584ba7454717041 4 7 (-87218312125363) box30343_9_gram6 box30343_9_gram7
private theorem box30343_9_gram5_checked : box30343_9_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram5_run box30343_9_gram5_left_eq box30343_9_gram5_right_eq box30343_9_gram6_checked box30343_9_gram7_checked

def box30343_9_gram3 : Tree 12 := .split 40 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b875b4ba74 1 7 (-162308173328929) box30343_9_gram4 box30343_9_gram5
private theorem box30343_9_gram3_checked : box30343_9_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram3_run box30343_9_gram3_left_eq box30343_9_gram3_right_eq box30343_9_gram4_checked box30343_9_gram5_checked

private def box30343_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram2_right.bind (run row30343Orientation.signs 6 0x75b454b17541b15454b1b174))).map Grid.toRows)
private def box30343_9_gram8_run0 : Option (Grid 12) := box30343_9_gram8_run0Rows.map Grid.ofRows
private theorem box30343_9_gram8_run0_eq : (box30343_9_gram2_right.bind (run row30343Orientation.signs 6 0x75b454b17541b15454b1b174)) = box30343_9_gram8_run0 := by decide +kernel

private theorem box30343_9_gram8_run : box30343_9_gram2_right.bind (run row30343Orientation.signs 6 0x75b454b17541b15454b1b174) = box30343_9_gram8_run0 :=
  box30343_9_gram8_run0_eq

private def box30343_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram8_run0 0 0 1 7 (-163852022660873) false).map Grid.toRows)
private def box30343_9_gram8_left : Option (Grid 12) := box30343_9_gram8_leftRows.map Grid.ofRows
private theorem box30343_9_gram8_left_eq : splitChild? row30343Orientation.signs box30343_9_gram8_run0 0 0 1 7 (-163852022660873) false = box30343_9_gram8_left := by decide +kernel

private def box30343_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram8_run0 0 0 1 7 (-163852022660873) true).map Grid.toRows)
private def box30343_9_gram8_right : Option (Grid 12) := box30343_9_gram8_rightRows.map Grid.ofRows
private theorem box30343_9_gram8_right_eq : splitChild? row30343Orientation.signs box30343_9_gram8_run0 0 0 1 7 (-163852022660873) true = box30343_9_gram8_right := by decide +kernel

private def box30343_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram8_left.bind (run row30343Orientation.signs 13 0x5341543143b854b753b731b7b397b38797b487b4879474517541))).map Grid.toRows)
private def box30343_9_gram9_run0 : Option (Grid 12) := box30343_9_gram9_run0Rows.map Grid.ofRows
private theorem box30343_9_gram9_run0_eq : (box30343_9_gram8_left.bind (run row30343Orientation.signs 13 0x5341543143b854b753b731b7b397b38797b487b4879474517541)) = box30343_9_gram9_run0 := by decide +kernel

private theorem box30343_9_gram9_run : box30343_9_gram8_left.bind (run row30343Orientation.signs 13 0x5341543143b854b753b731b7b397b38797b487b4879474517541) = box30343_9_gram9_run0 :=
  box30343_9_gram9_run0_eq

def box30343_9_gram9 : Tree 12 := .close 13 0x5341543143b854b753b731b7b397b38797b487b4879474517541
private theorem box30343_9_gram9_checked : box30343_9_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram9_run (by decide +kernel)

private def box30343_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram8_right.bind (run row30343Orientation.signs 10 0x754154b775b471b4b15454717451754175b45471))).map Grid.toRows)
private def box30343_9_gram10_run0 : Option (Grid 12) := box30343_9_gram10_run0Rows.map Grid.ofRows
private theorem box30343_9_gram10_run0_eq : (box30343_9_gram8_right.bind (run row30343Orientation.signs 10 0x754154b775b471b4b15454717451754175b45471)) = box30343_9_gram10_run0 := by decide +kernel

private theorem box30343_9_gram10_run : box30343_9_gram8_right.bind (run row30343Orientation.signs 10 0x754154b775b471b4b15454717451754175b45471) = box30343_9_gram10_run0 :=
  box30343_9_gram10_run0_eq

def box30343_9_gram10 : Tree 12 := .close 10 0x754154b775b471b4b15454717451754175b45471
private theorem box30343_9_gram10_checked : box30343_9_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram10_run (by decide +kernel)

def box30343_9_gram8 : Tree 12 := .split 6 0x75b454b17541b15454b1b174 1 7 (-163852022660873) box30343_9_gram9 box30343_9_gram10
private theorem box30343_9_gram8_checked : box30343_9_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram8_run box30343_9_gram8_left_eq box30343_9_gram8_right_eq box30343_9_gram9_checked box30343_9_gram10_checked

def box30343_9_gram2 : Tree 12 := .split 0 0x0 4 7 (-71862173013333) box30343_9_gram3 box30343_9_gram8
private theorem box30343_9_gram2_checked : box30343_9_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram2_run box30343_9_gram2_left_eq box30343_9_gram2_right_eq box30343_9_gram3_checked box30343_9_gram8_checked

private theorem box30343_9_gram11_run : box30343_9_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_9_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_9_gram1_right

private def box30343_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram1_right 0 0 4 7 (-71862173013333) false).map Grid.toRows)
private def box30343_9_gram11_left : Option (Grid 12) := box30343_9_gram11_leftRows.map Grid.ofRows
private theorem box30343_9_gram11_left_eq : splitChild? row30343Orientation.signs box30343_9_gram1_right 0 0 4 7 (-71862173013333) false = box30343_9_gram11_left := by decide +kernel

private def box30343_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram1_right 0 0 4 7 (-71862173013333) true).map Grid.toRows)
private def box30343_9_gram11_right : Option (Grid 12) := box30343_9_gram11_rightRows.map Grid.ofRows
private theorem box30343_9_gram11_right_eq : splitChild? row30343Orientation.signs box30343_9_gram1_right 0 0 4 7 (-71862173013333) true = box30343_9_gram11_right := by decide +kernel

private def box30343_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram11_left.bind (run row30343Orientation.signs 23 0x74baa9b4ba7474baba7474baba7474baba7474ba87947694ba7474ba64a9a9b497b4ba7474baa9b861a4ba74a174))).map Grid.toRows)
private def box30343_9_gram12_run0 : Option (Grid 12) := box30343_9_gram12_run0Rows.map Grid.ofRows
private theorem box30343_9_gram12_run0_eq : (box30343_9_gram11_left.bind (run row30343Orientation.signs 23 0x74baa9b4ba7474baba7474baba7474baba7474ba87947694ba7474ba64a9a9b497b4ba7474baa9b861a4ba74a174)) = box30343_9_gram12_run0 := by decide +kernel

private theorem box30343_9_gram12_run : box30343_9_gram11_left.bind (run row30343Orientation.signs 23 0x74baa9b4ba7474baba7474baba7474baba7474ba87947694ba7474ba64a9a9b497b4ba7474baa9b861a4ba74a174) = box30343_9_gram12_run0 :=
  box30343_9_gram12_run0_eq

private def box30343_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram12_run0 0 0 1 7 (-108229084731703) false).map Grid.toRows)
private def box30343_9_gram12_left : Option (Grid 12) := box30343_9_gram12_leftRows.map Grid.ofRows
private theorem box30343_9_gram12_left_eq : splitChild? row30343Orientation.signs box30343_9_gram12_run0 0 0 1 7 (-108229084731703) false = box30343_9_gram12_left := by decide +kernel

private def box30343_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram12_run0 0 0 1 7 (-108229084731703) true).map Grid.toRows)
private def box30343_9_gram12_right : Option (Grid 12) := box30343_9_gram12_rightRows.map Grid.ofRows
private theorem box30343_9_gram12_right_eq : splitChild? row30343Orientation.signs box30343_9_gram12_run0 0 0 1 7 (-108229084731703) true = box30343_9_gram12_right := by decide +kernel

private def box30343_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram12_left.bind (run row30343Orientation.signs 32 0x432121303120321042ba21baa29692b4b2543254b154425121303254534254714251213032105397319742b621b575b49184b254325454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4b694547175b49571547164a993b843b8b6a864a853b7b38792a697b487b475b491a481a4a894b174a1745471))).map Grid.toRows)
private def box30343_9_gram13_run0 : Option (Grid 12) := box30343_9_gram13_run0Rows.map Grid.ofRows
private theorem box30343_9_gram13_run0_eq : (box30343_9_gram12_left.bind (run row30343Orientation.signs 32 0x432121303120321042ba21baa29692b4b2543254b154425121303254534254714251213032105397319742b621b575b49184b254325454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4b694547175b49571547164a993b843b8b6a864a853b7b38792a697b487b475b491a481a4a894b174a1745471)) = box30343_9_gram13_run0 := by decide +kernel

private def box30343_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram13_run0.bind (run row30343Orientation.signs 32 0x432121303120321042ba21baa29692b4b2543254b154425121303254534254714251213032105397319742b621b575b49184b254325454714251539742b695b475b4))).map Grid.toRows)
private def box30343_9_gram13_run32 : Option (Grid 12) := box30343_9_gram13_run32Rows.map Grid.ofRows
private theorem box30343_9_gram13_run32_eq : (box30343_9_gram13_run0.bind (run row30343Orientation.signs 32 0x432121303120321042ba21baa29692b4b2543254b154425121303254534254714251213032105397319742b621b575b49184b254325454714251539742b695b475b4)) = box30343_9_gram13_run32 := by decide +kernel

private def box30343_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram13_run32.bind (run row30343Orientation.signs 1 0x4321))).map Grid.toRows)
private def box30343_9_gram13_run64 : Option (Grid 12) := box30343_9_gram13_run64Rows.map Grid.ofRows
private theorem box30343_9_gram13_run64_eq : (box30343_9_gram13_run32.bind (run row30343Orientation.signs 1 0x4321)) = box30343_9_gram13_run64 := by decide +kernel

private theorem box30343_9_gram13_run : box30343_9_gram12_left.bind (run row30343Orientation.signs 65 0x432121303120321042ba21baa29692b4b2543254b154425121303254534254714251213032105397319742b621b575b49184b254325454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4b694547175b49571547164a993b843b8b6a864a853b7b38792a697b487b475b491a481a4a894b174a1745471) = box30343_9_gram13_run64 :=
  run_from_eq row30343Orientation.signs 32 33 0x432121303120321042ba21baa29692b4b2543254b154425121303254534254714251213032105397319742b621b575b49184b254325454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4b694547175b49571547164a993b843b8b6a864a853b7b38792a697b487b475b491a481a4a894b174a1745471 box30343_9_gram13_run0_eq (run_from_eq row30343Orientation.signs 32 1 0x432121303120321042ba21baa29692b4b2543254b154425121303254534254714251213032105397319742b621b575b49184b254325454714251539742b695b475b4 box30343_9_gram13_run32_eq (box30343_9_gram13_run64_eq))

def box30343_9_gram13 : Tree 12 := .close 65 0x432121303120321042ba21baa29692b4b2543254b154425121303254534254714251213032105397319742b621b575b49184b254325454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4b694547175b49571547164a993b843b8b6a864a853b7b38792a697b487b475b491a481a4a894b174a1745471
private theorem box30343_9_gram13_checked : box30343_9_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram13_run (by decide +kernel)

private def box30343_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram12_right.bind (run row30343Orientation.signs 21 0xb694a07364a8a394b041403164a993b843b83197b387918454b174ba87b481b4b1a481a4a894ba74a174))).map Grid.toRows)
private def box30343_9_gram14_run0 : Option (Grid 12) := box30343_9_gram14_run0Rows.map Grid.ofRows
private theorem box30343_9_gram14_run0_eq : (box30343_9_gram12_right.bind (run row30343Orientation.signs 21 0xb694a07364a8a394b041403164a993b843b83197b387918454b174ba87b481b4b1a481a4a894ba74a174)) = box30343_9_gram14_run0 := by decide +kernel

private theorem box30343_9_gram14_run : box30343_9_gram12_right.bind (run row30343Orientation.signs 21 0xb694a07364a8a394b041403164a993b843b83197b387918454b174ba87b481b4b1a481a4a894ba74a174) = box30343_9_gram14_run0 :=
  box30343_9_gram14_run0_eq

private def box30343_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram14_run0 0 0 4 7 (-87218312125363) false).map Grid.toRows)
private def box30343_9_gram14_left : Option (Grid 12) := box30343_9_gram14_leftRows.map Grid.ofRows
private theorem box30343_9_gram14_left_eq : splitChild? row30343Orientation.signs box30343_9_gram14_run0 0 0 4 7 (-87218312125363) false = box30343_9_gram14_left := by decide +kernel

private def box30343_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram14_run0 0 0 4 7 (-87218312125363) true).map Grid.toRows)
private def box30343_9_gram14_right : Option (Grid 12) := box30343_9_gram14_rightRows.map Grid.ofRows
private theorem box30343_9_gram14_right_eq : splitChild? row30343Orientation.signs box30343_9_gram14_run0 0 0 4 7 (-87218312125363) true = box30343_9_gram14_right := by decide +kernel

private def box30343_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram14_left.bind (run row30343Orientation.signs 32 0xa961613063b8b6a831976097b38790a6a9b497b487b4a0b460b476a4a894b6949184ba74a174b043904370436052709190415041403174ba86b964a993b843b8b6a876a865a864a861a831a73197b387a387a9b4a8b497b487b4a5b481b4ba74b174a174))).map Grid.toRows)
private def box30343_9_gram15_run0 : Option (Grid 12) := box30343_9_gram15_run0Rows.map Grid.ofRows
private theorem box30343_9_gram15_run0_eq : (box30343_9_gram14_left.bind (run row30343Orientation.signs 32 0xa961613063b8b6a831976097b38790a6a9b497b487b4a0b460b476a4a894b6949184ba74a174b043904370436052709190415041403174ba86b964a993b843b8b6a876a865a864a861a831a73197b387a387a9b4a8b497b487b4a5b481b4ba74b174a174)) = box30343_9_gram15_run0 := by decide +kernel

private def box30343_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram15_run0.bind (run row30343Orientation.signs 18 0xa961613063b8b6a831976097b38790a6a9b497b487b4a0b460b476a4a894b6949184ba74))).map Grid.toRows)
private def box30343_9_gram15_run32 : Option (Grid 12) := box30343_9_gram15_run32Rows.map Grid.ofRows
private theorem box30343_9_gram15_run32_eq : (box30343_9_gram15_run0.bind (run row30343Orientation.signs 18 0xa961613063b8b6a831976097b38790a6a9b497b487b4a0b460b476a4a894b6949184ba74)) = box30343_9_gram15_run32 := by decide +kernel

private theorem box30343_9_gram15_run : box30343_9_gram14_left.bind (run row30343Orientation.signs 50 0xa961613063b8b6a831976097b38790a6a9b497b487b4a0b460b476a4a894b6949184ba74a174b043904370436052709190415041403174ba86b964a993b843b8b6a876a865a864a861a831a73197b387a387a9b4a8b497b487b4a5b481b4ba74b174a174) = box30343_9_gram15_run32 :=
  run_from_eq row30343Orientation.signs 32 18 0xa961613063b8b6a831976097b38790a6a9b497b487b4a0b460b476a4a894b6949184ba74a174b043904370436052709190415041403174ba86b964a993b843b8b6a876a865a864a861a831a73197b387a387a9b4a8b497b487b4a5b481b4ba74b174a174 box30343_9_gram15_run0_eq (box30343_9_gram15_run32_eq)

def box30343_9_gram15 : Tree 12 := .close 50 0xa961613063b8b6a831976097b38790a6a9b497b487b4a0b460b476a4a894b6949184ba74a174b043904370436052709190415041403174ba86b964a993b843b8b6a876a865a864a861a831a73197b387a387a9b4a8b497b487b4a5b481b4ba74b174a174
private theorem box30343_9_gram15_checked : box30343_9_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram15_run (by decide +kernel)

private def box30343_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram14_right.bind (run row30343Orientation.signs 31 0x6130631063b8b6a8319760b4b694639491846184b04360525041403164a993b843b865a864a831b73197b387a9b4a8b497b487b4a5b481b4ba74b1745471))).map Grid.toRows)
private def box30343_9_gram16_run0 : Option (Grid 12) := box30343_9_gram16_run0Rows.map Grid.ofRows
private theorem box30343_9_gram16_run0_eq : (box30343_9_gram14_right.bind (run row30343Orientation.signs 31 0x6130631063b8b6a8319760b4b694639491846184b04360525041403164a993b843b865a864a831b73197b387a9b4a8b497b487b4a5b481b4ba74b1745471)) = box30343_9_gram16_run0 := by decide +kernel

private theorem box30343_9_gram16_run : box30343_9_gram14_right.bind (run row30343Orientation.signs 31 0x6130631063b8b6a8319760b4b694639491846184b04360525041403164a993b843b865a864a831b73197b387a9b4a8b497b487b4a5b481b4ba74b1745471) = box30343_9_gram16_run0 :=
  box30343_9_gram16_run0_eq

def box30343_9_gram16 : Tree 12 := .close 31 0x6130631063b8b6a8319760b4b694639491846184b04360525041403164a993b843b865a864a831b73197b387a9b4a8b497b487b4a5b481b4ba74b1745471
private theorem box30343_9_gram16_checked : box30343_9_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram16_run (by decide +kernel)

def box30343_9_gram14 : Tree 12 := .split 21 0xb694a07364a8a394b041403164a993b843b83197b387918454b174ba87b481b4b1a481a4a894ba74a174 4 7 (-87218312125363) box30343_9_gram15 box30343_9_gram16
private theorem box30343_9_gram14_checked : box30343_9_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram14_run box30343_9_gram14_left_eq box30343_9_gram14_right_eq box30343_9_gram15_checked box30343_9_gram16_checked

def box30343_9_gram12 : Tree 12 := .split 23 0x74baa9b4ba7474baba7474baba7474baba7474ba87947694ba7474ba64a9a9b497b4ba7474baa9b861a4ba74a174 1 7 (-108229084731703) box30343_9_gram13 box30343_9_gram14
private theorem box30343_9_gram12_checked : box30343_9_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram12_run box30343_9_gram12_left_eq box30343_9_gram12_right_eq box30343_9_gram13_checked box30343_9_gram14_checked

private def box30343_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram11_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b4547175b4547175b4547175b48073547187b475b48794))).map Grid.toRows)
private def box30343_9_gram17_run0 : Option (Grid 12) := box30343_9_gram17_run0Rows.map Grid.ofRows
private theorem box30343_9_gram17_run0_eq : (box30343_9_gram11_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b4547175b4547175b4547175b48073547187b475b48794)) = box30343_9_gram17_run0 := by decide +kernel

private theorem box30343_9_gram17_run : box30343_9_gram11_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b4547175b4547175b4547175b48073547187b475b48794) = box30343_9_gram17_run0 :=
  box30343_9_gram17_run0_eq

private def box30343_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram17_run0 0 0 1 7 (-108229084731703) false).map Grid.toRows)
private def box30343_9_gram17_left : Option (Grid 12) := box30343_9_gram17_leftRows.map Grid.ofRows
private theorem box30343_9_gram17_left_eq : splitChild? row30343Orientation.signs box30343_9_gram17_run0 0 0 1 7 (-108229084731703) false = box30343_9_gram17_left := by decide +kernel

private def box30343_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram17_run0 0 0 1 7 (-108229084731703) true).map Grid.toRows)
private def box30343_9_gram17_right : Option (Grid 12) := box30343_9_gram17_rightRows.map Grid.ofRows
private theorem box30343_9_gram17_right_eq : splitChild? row30343Orientation.signs box30343_9_gram17_run0 0 0 1 7 (-108229084731703) true = box30343_9_gram17_right := by decide +kernel

private def box30343_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram17_left.bind (run row30343Orientation.signs 32 0x319797b487b49184745175b481b454717451754175b4b174a174b154408154717451754175b454717451754175b45471745175b481b454717451754181b975b491b4b1545471754175b4b1745471))).map Grid.toRows)
private def box30343_9_gram18_run0 : Option (Grid 12) := box30343_9_gram18_run0Rows.map Grid.ofRows
private theorem box30343_9_gram18_run0_eq : (box30343_9_gram17_left.bind (run row30343Orientation.signs 32 0x319797b487b49184745175b481b454717451754175b4b174a174b154408154717451754175b454717451754175b45471745175b481b454717451754181b975b491b4b1545471754175b4b1745471)) = box30343_9_gram18_run0 := by decide +kernel

private def box30343_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram18_run0.bind (run row30343Orientation.signs 7 0x319797b487b49184745175b481b4))).map Grid.toRows)
private def box30343_9_gram18_run32 : Option (Grid 12) := box30343_9_gram18_run32Rows.map Grid.ofRows
private theorem box30343_9_gram18_run32_eq : (box30343_9_gram18_run0.bind (run row30343Orientation.signs 7 0x319797b487b49184745175b481b4)) = box30343_9_gram18_run32 := by decide +kernel

private theorem box30343_9_gram18_run : box30343_9_gram17_left.bind (run row30343Orientation.signs 39 0x319797b487b49184745175b481b454717451754175b4b174a174b154408154717451754175b454717451754175b45471745175b481b454717451754181b975b491b4b1545471754175b4b1745471) = box30343_9_gram18_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0x319797b487b49184745175b481b454717451754175b4b174a174b154408154717451754175b454717451754175b45471745175b481b454717451754181b975b491b4b1545471754175b4b1745471 box30343_9_gram18_run0_eq (box30343_9_gram18_run32_eq)

private def box30343_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram18_run32 0 0 4 7 (-51908071052400) false).map Grid.toRows)
private def box30343_9_gram18_left : Option (Grid 12) := box30343_9_gram18_leftRows.map Grid.ofRows
private theorem box30343_9_gram18_left_eq : splitChild? row30343Orientation.signs box30343_9_gram18_run32 0 0 4 7 (-51908071052400) false = box30343_9_gram18_left := by decide +kernel

private def box30343_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram18_run32 0 0 4 7 (-51908071052400) true).map Grid.toRows)
private def box30343_9_gram18_right : Option (Grid 12) := box30343_9_gram18_rightRows.map Grid.ofRows
private theorem box30343_9_gram18_right_eq : splitChild? row30343Orientation.signs box30343_9_gram18_run32 0 0 4 7 (-51908071052400) true = box30343_9_gram18_right := by decide +kernel

private def box30343_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram18_left.bind (run row30343Orientation.signs 32 0x7054709390625062605260814081547140719041403161a993b843b865a861a831b73197b387508792a6a9b4a8b497b487b4a5b485b475b4a1b491b481b471b461a4ba74b174a174b1548073a971547170418031))).map Grid.toRows)
private def box30343_9_gram19_run0 : Option (Grid 12) := box30343_9_gram19_run0Rows.map Grid.ofRows
private theorem box30343_9_gram19_run0_eq : (box30343_9_gram18_left.bind (run row30343Orientation.signs 32 0x7054709390625062605260814081547140719041403161a993b843b865a861a831b73197b387508792a6a9b4a8b497b487b4a5b485b475b4a1b491b481b471b461a4ba74b174a174b1548073a971547170418031)) = box30343_9_gram19_run0 := by decide +kernel

private def box30343_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram19_run0.bind (run row30343Orientation.signs 10 0x7054709390625062605260814081547140719041))).map Grid.toRows)
private def box30343_9_gram19_run32 : Option (Grid 12) := box30343_9_gram19_run32Rows.map Grid.ofRows
private theorem box30343_9_gram19_run32_eq : (box30343_9_gram19_run0.bind (run row30343Orientation.signs 10 0x7054709390625062605260814081547140719041)) = box30343_9_gram19_run32 := by decide +kernel

private theorem box30343_9_gram19_run : box30343_9_gram18_left.bind (run row30343Orientation.signs 42 0x7054709390625062605260814081547140719041403161a993b843b865a861a831b73197b387508792a6a9b4a8b497b487b4a5b485b475b4a1b491b481b471b461a4ba74b174a174b1548073a971547170418031) = box30343_9_gram19_run32 :=
  run_from_eq row30343Orientation.signs 32 10 0x7054709390625062605260814081547140719041403161a993b843b865a861a831b73197b387508792a6a9b4a8b497b487b4a5b485b475b4a1b491b481b471b461a4ba74b174a174b1548073a971547170418031 box30343_9_gram19_run0_eq (box30343_9_gram19_run32_eq)

def box30343_9_gram19 : Tree 12 := .close 42 0x7054709390625062605260814081547140719041403161a993b843b865a861a831b73197b387508792a6a9b4a8b497b487b4a5b485b475b4a1b491b481b471b461a4ba74b174a174b1548073a971547170418031
private theorem box30343_9_gram19_checked : box30343_9_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram19_run (by decide +kernel)

private def box30343_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram18_right.bind (run row30343Orientation.signs 13 0x534143b854b753b731b7b397b387b17597b487b475b471b47541))).map Grid.toRows)
private def box30343_9_gram20_run0 : Option (Grid 12) := box30343_9_gram20_run0Rows.map Grid.ofRows
private theorem box30343_9_gram20_run0_eq : (box30343_9_gram18_right.bind (run row30343Orientation.signs 13 0x534143b854b753b731b7b397b387b17597b487b475b471b47541)) = box30343_9_gram20_run0 := by decide +kernel

private theorem box30343_9_gram20_run : box30343_9_gram18_right.bind (run row30343Orientation.signs 13 0x534143b854b753b731b7b397b387b17597b487b475b471b47541) = box30343_9_gram20_run0 :=
  box30343_9_gram20_run0_eq

def box30343_9_gram20 : Tree 12 := .close 13 0x534143b854b753b731b7b397b387b17597b487b475b471b47541
private theorem box30343_9_gram20_checked : box30343_9_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram20_run (by decide +kernel)

def box30343_9_gram18 : Tree 12 := .split 39 0x319797b487b49184745175b481b454717451754175b4b174a174b154408154717451754175b454717451754175b45471745175b481b454717451754181b975b491b4b1545471754175b4b1745471 4 7 (-51908071052400) box30343_9_gram19 box30343_9_gram20
private theorem box30343_9_gram18_checked : box30343_9_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram18_run box30343_9_gram18_left_eq box30343_9_gram18_right_eq box30343_9_gram19_checked box30343_9_gram20_checked

private def box30343_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram17_right.bind (run row30343Orientation.signs 18 0x918481b4b154547181b975b491b4b154547175b4547175b4547175b4547175b4b1745471))).map Grid.toRows)
private def box30343_9_gram21_run0 : Option (Grid 12) := box30343_9_gram21_run0Rows.map Grid.ofRows
private theorem box30343_9_gram21_run0_eq : (box30343_9_gram17_right.bind (run row30343Orientation.signs 18 0x918481b4b154547181b975b491b4b154547175b4547175b4547175b4547175b4b1745471)) = box30343_9_gram21_run0 := by decide +kernel

private theorem box30343_9_gram21_run : box30343_9_gram17_right.bind (run row30343Orientation.signs 18 0x918481b4b154547181b975b491b4b154547175b4547175b4547175b4547175b4b1745471) = box30343_9_gram21_run0 :=
  box30343_9_gram21_run0_eq

private def box30343_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram21_run0 0 0 4 7 (-47589789937624) false).map Grid.toRows)
private def box30343_9_gram21_left : Option (Grid 12) := box30343_9_gram21_leftRows.map Grid.ofRows
private theorem box30343_9_gram21_left_eq : splitChild? row30343Orientation.signs box30343_9_gram21_run0 0 0 4 7 (-47589789937624) false = box30343_9_gram21_left := by decide +kernel

private def box30343_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram21_run0 0 0 4 7 (-47589789937624) true).map Grid.toRows)
private def box30343_9_gram21_right : Option (Grid 12) := box30343_9_gram21_rightRows.map Grid.ofRows
private theorem box30343_9_gram21_right_eq : splitChild? row30343Orientation.signs box30343_9_gram21_run0 0 0 4 7 (-47589789937624) true = box30343_9_gram21_right := by decide +kernel

private def box30343_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram21_left.bind (run row30343Orientation.signs 26 0x10a6a0866085807350626052a0817051a0415041403143b865a861a83197b387a8b497b487b4a5b485b475b461a4ba74a1745471))).map Grid.toRows)
private def box30343_9_gram22_run0 : Option (Grid 12) := box30343_9_gram22_run0Rows.map Grid.ofRows
private theorem box30343_9_gram22_run0_eq : (box30343_9_gram21_left.bind (run row30343Orientation.signs 26 0x10a6a0866085807350626052a0817051a0415041403143b865a861a83197b387a8b497b487b4a5b485b475b461a4ba74a1745471)) = box30343_9_gram22_run0 := by decide +kernel

private theorem box30343_9_gram22_run : box30343_9_gram21_left.bind (run row30343Orientation.signs 26 0x10a6a0866085807350626052a0817051a0415041403143b865a861a83197b387a8b497b487b4a5b485b475b461a4ba74a1745471) = box30343_9_gram22_run0 :=
  box30343_9_gram22_run0_eq

def box30343_9_gram22 : Tree 12 := .close 26 0x10a6a0866085807350626052a0817051a0415041403143b865a861a83197b387a8b497b487b4a5b485b475b461a4ba74a1745471
private theorem box30343_9_gram22_checked : box30343_9_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram22_run (by decide +kernel)

private def box30343_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram21_right.bind (run row30343Orientation.signs 32 0x80a6a086a085a5b485b480736052a08154717051a04150418031403143b865a8b39743973197a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154547140717541))).map Grid.toRows)
private def box30343_9_gram23_run0 : Option (Grid 12) := box30343_9_gram23_run0Rows.map Grid.ofRows
private theorem box30343_9_gram23_run0_eq : (box30343_9_gram21_right.bind (run row30343Orientation.signs 32 0x80a6a086a085a5b485b480736052a08154717051a04150418031403143b865a8b39743973197a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154547140717541)) = box30343_9_gram23_run0 := by decide +kernel

private def box30343_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram23_run0.bind (run row30343Orientation.signs 4 0x80a6a086a085a5b4))).map Grid.toRows)
private def box30343_9_gram23_run32 : Option (Grid 12) := box30343_9_gram23_run32Rows.map Grid.ofRows
private theorem box30343_9_gram23_run32_eq : (box30343_9_gram23_run0.bind (run row30343Orientation.signs 4 0x80a6a086a085a5b4)) = box30343_9_gram23_run32 := by decide +kernel

private theorem box30343_9_gram23_run : box30343_9_gram21_right.bind (run row30343Orientation.signs 36 0x80a6a086a085a5b485b480736052a08154717051a04150418031403143b865a8b39743973197a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154547140717541) = box30343_9_gram23_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x80a6a086a085a5b485b480736052a08154717051a04150418031403143b865a8b39743973197a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154547140717541 box30343_9_gram23_run0_eq (box30343_9_gram23_run32_eq)

def box30343_9_gram23 : Tree 12 := .close 36 0x80a6a086a085a5b485b480736052a08154717051a04150418031403143b865a8b39743973197a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154547140717541
private theorem box30343_9_gram23_checked : box30343_9_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram23_run (by decide +kernel)

def box30343_9_gram21 : Tree 12 := .split 18 0x918481b4b154547181b975b491b4b154547175b4547175b4547175b4547175b4b1745471 4 7 (-47589789937624) box30343_9_gram22 box30343_9_gram23
private theorem box30343_9_gram21_checked : box30343_9_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram21_run box30343_9_gram21_left_eq box30343_9_gram21_right_eq box30343_9_gram22_checked box30343_9_gram23_checked

def box30343_9_gram17 : Tree 12 := .split 18 0x75b4547175b4547175b4547175b4547175b4547175b4547175b48073547187b475b48794 1 7 (-108229084731703) box30343_9_gram18 box30343_9_gram21
private theorem box30343_9_gram17_checked : box30343_9_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram17_run box30343_9_gram17_left_eq box30343_9_gram17_right_eq box30343_9_gram18_checked box30343_9_gram21_checked

def box30343_9_gram11 : Tree 12 := .split 0 0x0 4 7 (-71862173013333) box30343_9_gram12 box30343_9_gram17
private theorem box30343_9_gram11_checked : box30343_9_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram11_run box30343_9_gram11_left_eq box30343_9_gram11_right_eq box30343_9_gram12_checked box30343_9_gram17_checked

def box30343_9_gram1 : Tree 12 := .split 0 0x0 1 7 (-136040553696288) box30343_9_gram2 box30343_9_gram11
theorem box30343_9_gram1_checked : box30343_9_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram1_run box30343_9_gram1_left_eq box30343_9_gram1_right_eq box30343_9_gram2_checked box30343_9_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
