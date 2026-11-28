module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box06.Bounds

/-! # Gram checks for row 30343 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_6_gram1_run : box30343_6_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_6_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_6_gram0_left

private def box30343_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram0_left 0 0 1 7 (-135166649117030) false).map Grid.toRows)
private def box30343_6_gram1_left : Option (Grid 12) := box30343_6_gram1_leftRows.map Grid.ofRows
private theorem box30343_6_gram1_left_eq : splitChild? row30343Orientation.signs box30343_6_gram0_left 0 0 1 7 (-135166649117030) false = box30343_6_gram1_left := by decide +kernel

private def box30343_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram0_left 0 0 1 7 (-135166649117030) true).map Grid.toRows)
private def box30343_6_gram1_right : Option (Grid 12) := box30343_6_gram1_rightRows.map Grid.ofRows
private theorem box30343_6_gram1_right_eq : splitChild? row30343Orientation.signs box30343_6_gram0_left 0 0 1 7 (-135166649117030) true = box30343_6_gram1_right := by decide +kernel

private theorem box30343_6_gram2_run : box30343_6_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_6_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_6_gram1_left

private def box30343_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram1_left 0 0 4 7 (-70972074643024) false).map Grid.toRows)
private def box30343_6_gram2_left : Option (Grid 12) := box30343_6_gram2_leftRows.map Grid.ofRows
private theorem box30343_6_gram2_left_eq : splitChild? row30343Orientation.signs box30343_6_gram1_left 0 0 4 7 (-70972074643024) false = box30343_6_gram2_left := by decide +kernel

private def box30343_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram1_left 0 0 4 7 (-70972074643024) true).map Grid.toRows)
private def box30343_6_gram2_right : Option (Grid 12) := box30343_6_gram2_rightRows.map Grid.ofRows
private theorem box30343_6_gram2_right_eq : splitChild? row30343Orientation.signs box30343_6_gram1_left 0 0 4 7 (-70972074643024) true = box30343_6_gram2_right := by decide +kernel

private def box30343_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram2_left.bind (run row30343Orientation.signs 32 0x74ba93b8b38787b491a4ba74a174719354b174ba93b8b387a9b487b491a4ba74b174a174b154719354b174ba91a4ba74b174a174b154719354b174ba76a491a4ba74b17474ba64a964a8a8948794ba74a17474baa9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_6_gram3_run0 : Option (Grid 12) := box30343_6_gram3_run0Rows.map Grid.ofRows
private theorem box30343_6_gram3_run0_eq : (box30343_6_gram2_left.bind (run row30343Orientation.signs 32 0x74ba93b8b38787b491a4ba74a174719354b174ba93b8b387a9b487b491a4ba74b174a174b154719354b174ba91a4ba74b174a174b154719354b174ba76a491a4ba74b17474ba64a964a8a8948794ba74a17474baa9b497b4ba7474baa9b8ba74)) = box30343_6_gram3_run0 := by decide +kernel

private def box30343_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram3_run0.bind (run row30343Orientation.signs 16 0x74ba93b8b38787b491a4ba74a174719354b174ba93b8b387a9b487b491a4ba74))).map Grid.toRows)
private def box30343_6_gram3_run32 : Option (Grid 12) := box30343_6_gram3_run32Rows.map Grid.ofRows
private theorem box30343_6_gram3_run32_eq : (box30343_6_gram3_run0.bind (run row30343Orientation.signs 16 0x74ba93b8b38787b491a4ba74a174719354b174ba93b8b387a9b487b491a4ba74)) = box30343_6_gram3_run32 := by decide +kernel

private theorem box30343_6_gram3_run : box30343_6_gram2_left.bind (run row30343Orientation.signs 48 0x74ba93b8b38787b491a4ba74a174719354b174ba93b8b387a9b487b491a4ba74b174a174b154719354b174ba91a4ba74b174a174b154719354b174ba76a491a4ba74b17474ba64a964a8a8948794ba74a17474baa9b497b4ba7474baa9b8ba74) = box30343_6_gram3_run32 :=
  run_from_eq row30343Orientation.signs 32 16 0x74ba93b8b38787b491a4ba74a174719354b174ba93b8b387a9b487b491a4ba74b174a174b154719354b174ba91a4ba74b174a174b154719354b174ba76a491a4ba74b17474ba64a964a8a8948794ba74a17474baa9b497b4ba7474baa9b8ba74 box30343_6_gram3_run0_eq (box30343_6_gram3_run32_eq)

private def box30343_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram3_run32 0 0 1 7 (-163712445665715) false).map Grid.toRows)
private def box30343_6_gram3_left : Option (Grid 12) := box30343_6_gram3_leftRows.map Grid.ofRows
private theorem box30343_6_gram3_left_eq : splitChild? row30343Orientation.signs box30343_6_gram3_run32 0 0 1 7 (-163712445665715) false = box30343_6_gram3_left := by decide +kernel

private def box30343_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram3_run32 0 0 1 7 (-163712445665715) true).map Grid.toRows)
private def box30343_6_gram3_right : Option (Grid 12) := box30343_6_gram3_rightRows.map Grid.ofRows
private theorem box30343_6_gram3_right_eq : splitChild? row30343Orientation.signs box30343_6_gram3_run32 0 0 1 7 (-163712445665715) true = box30343_6_gram3_right := by decide +kernel

private def box30343_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram3_left.bind (run row30343Orientation.signs 32 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b15450626052b39154714071425175415341a041704154319031803165a853b7a1b73197b387508742b642a6b29587b4a5b495b485b475b4a1b471b491a4b694b174b154547140717541534170419531543174ba64a943b8b6a864a853b7a1b73197b38792a6a296a9b497b487b475b4a1b491a4a894ba74a174b154719354717541))).map Grid.toRows)
private def box30343_6_gram4_run0 : Option (Grid 12) := box30343_6_gram4_run0Rows.map Grid.ofRows
private theorem box30343_6_gram4_run0_eq : (box30343_6_gram3_left.bind (run row30343Orientation.signs 32 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b15450626052b39154714071425175415341a041704154319031803165a853b7a1b73197b387508742b642a6b29587b4a5b495b485b475b4a1b471b491a4b694b174b154547140717541534170419531543174ba64a943b8b6a864a853b7a1b73197b38792a6a296a9b497b487b475b4a1b491a4a894ba74a174b154719354717541)) = box30343_6_gram4_run0 := by decide +kernel

private def box30343_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram4_run0.bind (run row30343Orientation.signs 32 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b15450626052b39154714071425175415341a041704154319031803165a853b7a1b73197b387508742b642a6b29587b4a5b495b485b475b4a1b471b491a4b694b174))).map Grid.toRows)
private def box30343_6_gram4_run32 : Option (Grid 12) := box30343_6_gram4_run32Rows.map Grid.ofRows
private theorem box30343_6_gram4_run32_eq : (box30343_6_gram4_run0.bind (run row30343Orientation.signs 32 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b15450626052b39154714071425175415341a041704154319031803165a853b7a1b73197b387508742b642a6b29587b4a5b495b485b475b4a1b471b491a4b694b174)) = box30343_6_gram4_run32 := by decide +kernel

private def box30343_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram4_run32.bind (run row30343Orientation.signs 32 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b154))).map Grid.toRows)
private def box30343_6_gram4_run64 : Option (Grid 12) := box30343_6_gram4_run64Rows.map Grid.ofRows
private theorem box30343_6_gram4_run64_eq : (box30343_6_gram4_run32.bind (run row30343Orientation.signs 32 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b154)) = box30343_6_gram4_run64 := by decide +kernel

private def box30343_6_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram4_run64.bind (run row30343Orientation.signs 19 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b25482547254))).map Grid.toRows)
private def box30343_6_gram4_run96 : Option (Grid 12) := box30343_6_gram4_run96Rows.map Grid.ofRows
private theorem box30343_6_gram4_run96_eq : (box30343_6_gram4_run64.bind (run row30343Orientation.signs 19 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b25482547254)) = box30343_6_gram4_run96 := by decide +kernel

private theorem box30343_6_gram4_run : box30343_6_gram3_left.bind (run row30343Orientation.signs 115 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b15450626052b39154714071425175415341a041704154319031803165a853b7a1b73197b387508742b642a6b29587b4a5b495b485b475b4a1b471b491a4b694b174b154547140717541534170419531543174ba64a943b8b6a864a853b7a1b73197b38792a6a296a9b497b487b475b4a1b491a4a894ba74a174b154719354717541) = box30343_6_gram4_run96 :=
  run_from_eq row30343Orientation.signs 32 83 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b15450626052b39154714071425175415341a041704154319031803165a853b7a1b73197b387508742b642a6b29587b4a5b495b485b475b4a1b471b491a4b694b174b154547140717541534170419531543174ba64a943b8b6a864a853b7a1b73197b38792a6a296a9b497b487b475b4a1b491a4a894ba74a174b154719354717541 box30343_6_gram4_run0_eq (run_from_eq row30343Orientation.signs 32 51 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b15450626052b39154714071425175415341a041704154319031803165a853b7a1b73197b387508742b642a6b29587b4a5b495b485b475b4a1b471b491a4b694b174 box30343_6_gram4_run32_eq (run_from_eq row30343Orientation.signs 32 19 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b154 box30343_6_gram4_run64_eq (box30343_6_gram4_run96_eq)))

def box30343_6_gram4 : Tree 12 := .close 115 0x2097908792a690a680a6a286a2857285a9b497b487b4a5b485b475b482b4ba74b254825472546052a0915471745142517541a041704154314031823082ba82b943b865a8a5b753b7a1b731978097508742b690a6a5b485b475b4a1b471b491a4b2543254b15450626052b39154714071425175415341a041704154319031803165a853b7a1b73197b387508742b642a6b29587b4a5b495b485b475b4a1b471b491a4b694b174b154547140717541534170419531543174ba64a943b8b6a864a853b7a1b73197b38792a6a296a9b497b487b475b4a1b491a4a894ba74a174b154719354717541
private theorem box30343_6_gram4_checked : box30343_6_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram4_run (by decide +kernel)

private def box30343_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram3_right.bind (run row30343Orientation.signs 32 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052821082ba21ba5087a286807691a4b2547254b1547083605254714251821082b965a8a1b7508742b6807621b5a5b485b475b4a1b481b4b254b154506260525471425181b964a965a8508742b6a296429672b5b295a9b487b4a5b495b485b475b4b694b174b154547164a9b6a876a892a675b4a8949584ba748073547175417041))).map Grid.toRows)
private def box30343_6_gram5_run0 : Option (Grid 12) := box30343_6_gram5_run0Rows.map Grid.ofRows
private theorem box30343_6_gram5_run0_eq : (box30343_6_gram3_right.bind (run row30343Orientation.signs 32 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052821082ba21ba5087a286807691a4b2547254b1547083605254714251821082b965a8a1b7508742b6807621b5a5b485b475b4a1b481b4b254b154506260525471425181b964a965a8508742b6a296429672b5b295a9b487b4a5b495b485b475b4b694b174b154547164a9b6a876a892a675b4a8949584ba748073547175417041)) = box30343_6_gram5_run0 := by decide +kernel

private def box30343_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram5_run0.bind (run row30343Orientation.signs 32 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052821082ba21ba5087a286807691a4b2547254b1547083605254714251821082b965a8a1b7508742b6807621b5a5b485b475b4a1b481b4b254b154506260525471))).map Grid.toRows)
private def box30343_6_gram5_run32 : Option (Grid 12) := box30343_6_gram5_run32Rows.map Grid.ofRows
private theorem box30343_6_gram5_run32_eq : (box30343_6_gram5_run0.bind (run row30343Orientation.signs 32 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052821082ba21ba5087a286807691a4b2547254b1547083605254714251821082b965a8a1b7508742b6807621b5a5b485b475b4a1b481b4b254b154506260525471)) = box30343_6_gram5_run32 := by decide +kernel

private def box30343_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram5_run32.bind (run row30343Orientation.signs 17 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052))).map Grid.toRows)
private def box30343_6_gram5_run64 : Option (Grid 12) := box30343_6_gram5_run64Rows.map Grid.ofRows
private theorem box30343_6_gram5_run64_eq : (box30343_6_gram5_run32.bind (run row30343Orientation.signs 17 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052)) = box30343_6_gram5_run64 := by decide +kernel

private theorem box30343_6_gram5_run : box30343_6_gram3_right.bind (run row30343Orientation.signs 81 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052821082ba21ba5087a286807691a4b2547254b1547083605254714251821082b965a8a1b7508742b6807621b5a5b485b475b4a1b481b4b254b154506260525471425181b964a965a8508742b6a296429672b5b295a9b487b4a5b495b485b475b4b694b174b154547164a9b6a876a892a675b4a8949584ba748073547175417041) = box30343_6_gram5_run64 :=
  run_from_eq row30343Orientation.signs 32 49 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052821082ba21ba5087a286807691a4b2547254b1547083605254714251821082b965a8a1b7508742b6807621b5a5b485b475b4a1b481b4b254b154506260525471425181b964a965a8508742b6a296429672b5b295a9b487b4a5b495b485b475b4b694b174b154547164a9b6a876a892a675b4a8949584ba748073547175417041 box30343_6_gram5_run0_eq (run_from_eq row30343Orientation.signs 32 17 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052821082ba21ba5087a286807691a4b2547254b1547083605254714251821082b965a8a1b7508742b6807621b5a5b485b475b4a1b481b4b254b154506260525471 box30343_6_gram5_run32_eq (box30343_6_gram5_run64_eq))

def box30343_6_gram5 : Tree 12 := .close 81 0x8230321082b921b992a8b298329792a682a6a2868076a2857285a5b485b475b46052821082ba21ba5087a286807691a4b2547254b1547083605254714251821082b965a8a1b7508742b6807621b5a5b485b475b4a1b481b4b254b154506260525471425181b964a965a8508742b6a296429672b5b295a9b487b4a5b495b485b475b4b694b174b154547164a9b6a876a892a675b4a8949584ba748073547175417041
private theorem box30343_6_gram5_checked : box30343_6_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram5_run (by decide +kernel)

def box30343_6_gram3 : Tree 12 := .split 48 0x74ba93b8b38787b491a4ba74a174719354b174ba93b8b387a9b487b491a4ba74b174a174b154719354b174ba91a4ba74b174a174b154719354b174ba76a491a4ba74b17474ba64a964a8a8948794ba74a17474baa9b497b4ba7474baa9b8ba74 1 7 (-163712445665715) box30343_6_gram4 box30343_6_gram5
private theorem box30343_6_gram3_checked : box30343_6_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_6_gram3_run box30343_6_gram3_left_eq box30343_6_gram3_right_eq box30343_6_gram4_checked box30343_6_gram5_checked

private def box30343_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram2_right.bind (run row30343Orientation.signs 13 0x745154b77451754154b7754154b7754154b175b4b15454b1b174))).map Grid.toRows)
private def box30343_6_gram6_run0 : Option (Grid 12) := box30343_6_gram6_run0Rows.map Grid.ofRows
private theorem box30343_6_gram6_run0_eq : (box30343_6_gram2_right.bind (run row30343Orientation.signs 13 0x745154b77451754154b7754154b7754154b175b4b15454b1b174)) = box30343_6_gram6_run0 := by decide +kernel

private theorem box30343_6_gram6_run : box30343_6_gram2_right.bind (run row30343Orientation.signs 13 0x745154b77451754154b7754154b7754154b175b4b15454b1b174) = box30343_6_gram6_run0 :=
  box30343_6_gram6_run0_eq

def box30343_6_gram6 : Tree 12 := .close 13 0x745154b77451754154b7754154b7754154b175b4b15454b1b174
private theorem box30343_6_gram6_checked : box30343_6_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram6_run (by decide +kernel)

def box30343_6_gram2 : Tree 12 := .split 0 0x0 4 7 (-70972074643024) box30343_6_gram3 box30343_6_gram6
private theorem box30343_6_gram2_checked : box30343_6_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_6_gram2_run box30343_6_gram2_left_eq box30343_6_gram2_right_eq box30343_6_gram3_checked box30343_6_gram6_checked

private theorem box30343_6_gram7_run : box30343_6_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_6_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_6_gram1_right

private def box30343_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram1_right 0 0 4 7 (-70972074643024) false).map Grid.toRows)
private def box30343_6_gram7_left : Option (Grid 12) := box30343_6_gram7_leftRows.map Grid.ofRows
private theorem box30343_6_gram7_left_eq : splitChild? row30343Orientation.signs box30343_6_gram1_right 0 0 4 7 (-70972074643024) false = box30343_6_gram7_left := by decide +kernel

private def box30343_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram1_right 0 0 4 7 (-70972074643024) true).map Grid.toRows)
private def box30343_6_gram7_right : Option (Grid 12) := box30343_6_gram7_rightRows.map Grid.ofRows
private theorem box30343_6_gram7_right_eq : splitChild? row30343Orientation.signs box30343_6_gram1_right 0 0 4 7 (-70972074643024) true = box30343_6_gram7_right := by decide +kernel

private def box30343_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram7_left.bind (run row30343Orientation.signs 14 0x76a474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_6_gram8_run0 : Option (Grid 12) := box30343_6_gram8_run0Rows.map Grid.ofRows
private theorem box30343_6_gram8_run0_eq : (box30343_6_gram7_left.bind (run row30343Orientation.signs 14 0x76a474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74)) = box30343_6_gram8_run0 := by decide +kernel

private theorem box30343_6_gram8_run : box30343_6_gram7_left.bind (run row30343Orientation.signs 14 0x76a474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74) = box30343_6_gram8_run0 :=
  box30343_6_gram8_run0_eq

private def box30343_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram8_run0 0 0 1 7 (-105377332282788) false).map Grid.toRows)
private def box30343_6_gram8_left : Option (Grid 12) := box30343_6_gram8_leftRows.map Grid.ofRows
private theorem box30343_6_gram8_left_eq : splitChild? row30343Orientation.signs box30343_6_gram8_run0 0 0 1 7 (-105377332282788) false = box30343_6_gram8_left := by decide +kernel

private def box30343_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram8_run0 0 0 1 7 (-105377332282788) true).map Grid.toRows)
private def box30343_6_gram8_right : Option (Grid 12) := box30343_6_gram8_rightRows.map Grid.ofRows
private theorem box30343_6_gram8_right_eq : splitChild? row30343Orientation.signs box30343_6_gram8_run0 0 0 1 7 (-105377332282788) true = box30343_6_gram8_right := by decide +kernel

private def box30343_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram8_left.bind (run row30343Orientation.signs 32 0x321021ba3297319792a6a296a2b492b472b49184b2547254547142512130319742b675b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b4b6949584547174ba64a993b843b8b6a853b7b38792a6a9b497b487b475b481a4ba74b174a1745471))).map Grid.toRows)
private def box30343_6_gram9_run0 : Option (Grid 12) := box30343_6_gram9_run0Rows.map Grid.ofRows
private theorem box30343_6_gram9_run0_eq : (box30343_6_gram8_left.bind (run row30343Orientation.signs 32 0x321021ba3297319792a6a296a2b492b472b49184b2547254547142512130319742b675b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b4b6949584547174ba64a993b843b8b6a853b7b38792a6a9b497b487b475b481a4ba74b174a1745471)) = box30343_6_gram9_run0 := by decide +kernel

private def box30343_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram9_run0.bind (run row30343Orientation.signs 24 0x321021ba3297319792a6a296a2b492b472b49184b2547254547142512130319742b675b481b49184b2543254b1545471))).map Grid.toRows)
private def box30343_6_gram9_run32 : Option (Grid 12) := box30343_6_gram9_run32Rows.map Grid.ofRows
private theorem box30343_6_gram9_run32_eq : (box30343_6_gram9_run0.bind (run row30343Orientation.signs 24 0x321021ba3297319792a6a296a2b492b472b49184b2547254547142512130319742b675b481b49184b2543254b1545471)) = box30343_6_gram9_run32 := by decide +kernel

private theorem box30343_6_gram9_run : box30343_6_gram8_left.bind (run row30343Orientation.signs 56 0x321021ba3297319792a6a296a2b492b472b49184b2547254547142512130319742b675b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b4b6949584547174ba64a993b843b8b6a853b7b38792a6a9b497b487b475b481a4ba74b174a1745471) = box30343_6_gram9_run32 :=
  run_from_eq row30343Orientation.signs 32 24 0x321021ba3297319792a6a296a2b492b472b49184b2547254547142512130319742b675b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b4b6949584547174ba64a993b843b8b6a853b7b38792a6a9b497b487b475b481a4ba74b174a1745471 box30343_6_gram9_run0_eq (box30343_6_gram9_run32_eq)

def box30343_6_gram9 : Tree 12 := .close 56 0x321021ba3297319792a6a296a2b492b472b49184b2547254547142512130319742b675b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b4b6949584547174ba64a993b843b8b6a853b7b38792a6a9b497b487b475b481a4ba74b174a1745471
private theorem box30343_6_gram9_checked : box30343_6_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram9_run (by decide +kernel)

private def box30343_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram8_right.bind (run row30343Orientation.signs 6 0x918454b181b4b1a481a4a174))).map Grid.toRows)
private def box30343_6_gram10_run0 : Option (Grid 12) := box30343_6_gram10_run0Rows.map Grid.ofRows
private theorem box30343_6_gram10_run0_eq : (box30343_6_gram8_right.bind (run row30343Orientation.signs 6 0x918454b181b4b1a481a4a174)) = box30343_6_gram10_run0 := by decide +kernel

private theorem box30343_6_gram10_run : box30343_6_gram8_right.bind (run row30343Orientation.signs 6 0x918454b181b4b1a481a4a174) = box30343_6_gram10_run0 :=
  box30343_6_gram10_run0_eq

private def box30343_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram10_run0 0 0 4 7 (-87661222553487) false).map Grid.toRows)
private def box30343_6_gram10_left : Option (Grid 12) := box30343_6_gram10_leftRows.map Grid.ofRows
private theorem box30343_6_gram10_left_eq : splitChild? row30343Orientation.signs box30343_6_gram10_run0 0 0 4 7 (-87661222553487) false = box30343_6_gram10_left := by decide +kernel

private def box30343_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram10_run0 0 0 4 7 (-87661222553487) true).map Grid.toRows)
private def box30343_6_gram10_right : Option (Grid 12) := box30343_6_gram10_rightRows.map Grid.ofRows
private theorem box30343_6_gram10_right_eq : splitChild? row30343Orientation.signs box30343_6_gram10_run0 0 0 4 7 (-87661222553487) true = box30343_6_gram10_right := by decide +kernel

private def box30343_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram10_left.bind (run row30343Orientation.signs 32 0x10977096907697b460b476a4b694b04390437043906260527091b04190415041403174ba64a993b843b876a865a864a83197b38792a6a9b4a8b497b487b4a5b4ba74))).map Grid.toRows)
private def box30343_6_gram11_run0 : Option (Grid 12) := box30343_6_gram11_run0Rows.map Grid.ofRows
private theorem box30343_6_gram11_run0_eq : (box30343_6_gram10_left.bind (run row30343Orientation.signs 32 0x10977096907697b460b476a4b694b04390437043906260527091b04190415041403174ba64a993b843b876a865a864a83197b38792a6a9b4a8b497b487b4a5b4ba74)) = box30343_6_gram11_run0 := by decide +kernel

private def box30343_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram11_run0.bind (run row30343Orientation.signs 1 0x1097))).map Grid.toRows)
private def box30343_6_gram11_run32 : Option (Grid 12) := box30343_6_gram11_run32Rows.map Grid.ofRows
private theorem box30343_6_gram11_run32_eq : (box30343_6_gram11_run0.bind (run row30343Orientation.signs 1 0x1097)) = box30343_6_gram11_run32 := by decide +kernel

private theorem box30343_6_gram11_run : box30343_6_gram10_left.bind (run row30343Orientation.signs 33 0x10977096907697b460b476a4b694b04390437043906260527091b04190415041403174ba64a993b843b876a865a864a83197b38792a6a9b4a8b497b487b4a5b4ba74) = box30343_6_gram11_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x10977096907697b460b476a4b694b04390437043906260527091b04190415041403174ba64a993b843b876a865a864a83197b38792a6a9b4a8b497b487b4a5b4ba74 box30343_6_gram11_run0_eq (box30343_6_gram11_run32_eq)

def box30343_6_gram11 : Tree 12 := .close 33 0x10977096907697b460b476a4b694b04390437043906260527091b04190415041403174ba64a993b843b876a865a864a83197b38792a6a9b4a8b497b487b4a5b4ba74
private theorem box30343_6_gram11_checked : box30343_6_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram11_run (by decide +kernel)

private def box30343_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram10_right.bind (run row30343Orientation.signs 27 0x709660747064709390439062605290415041403164a993b843b876a865a83197b387938792a6a9b4a8b497b487b4a5b4ba7491745471))).map Grid.toRows)
private def box30343_6_gram12_run0 : Option (Grid 12) := box30343_6_gram12_run0Rows.map Grid.ofRows
private theorem box30343_6_gram12_run0_eq : (box30343_6_gram10_right.bind (run row30343Orientation.signs 27 0x709660747064709390439062605290415041403164a993b843b876a865a83197b387938792a6a9b4a8b497b487b4a5b4ba7491745471)) = box30343_6_gram12_run0 := by decide +kernel

private theorem box30343_6_gram12_run : box30343_6_gram10_right.bind (run row30343Orientation.signs 27 0x709660747064709390439062605290415041403164a993b843b876a865a83197b387938792a6a9b4a8b497b487b4a5b4ba7491745471) = box30343_6_gram12_run0 :=
  box30343_6_gram12_run0_eq

def box30343_6_gram12 : Tree 12 := .close 27 0x709660747064709390439062605290415041403164a993b843b876a865a83197b387938792a6a9b4a8b497b487b4a5b4ba7491745471
private theorem box30343_6_gram12_checked : box30343_6_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram12_run (by decide +kernel)

def box30343_6_gram10 : Tree 12 := .split 6 0x918454b181b4b1a481a4a174 4 7 (-87661222553487) box30343_6_gram11 box30343_6_gram12
private theorem box30343_6_gram10_checked : box30343_6_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box30343_6_gram10_run box30343_6_gram10_left_eq box30343_6_gram10_right_eq box30343_6_gram11_checked box30343_6_gram12_checked

def box30343_6_gram8 : Tree 12 := .split 14 0x76a474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74 1 7 (-105377332282788) box30343_6_gram9 box30343_6_gram10
private theorem box30343_6_gram8_checked : box30343_6_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box30343_6_gram8_run box30343_6_gram8_left_eq box30343_6_gram8_right_eq box30343_6_gram9_checked box30343_6_gram10_checked

private def box30343_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547153b775b480735471b397b38797b487b475b48794ba74))).map Grid.toRows)
private def box30343_6_gram13_run0 : Option (Grid 12) := box30343_6_gram13_run0Rows.map Grid.ofRows
private theorem box30343_6_gram13_run0_eq : (box30343_6_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547153b775b480735471b397b38797b487b475b48794ba74)) = box30343_6_gram13_run0 := by decide +kernel

private theorem box30343_6_gram13_run : box30343_6_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547153b775b480735471b397b38797b487b475b48794ba74) = box30343_6_gram13_run0 :=
  box30343_6_gram13_run0_eq

private def box30343_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram13_run0 0 0 1 7 (-105377332282788) false).map Grid.toRows)
private def box30343_6_gram13_left : Option (Grid 12) := box30343_6_gram13_leftRows.map Grid.ofRows
private theorem box30343_6_gram13_left_eq : splitChild? row30343Orientation.signs box30343_6_gram13_run0 0 0 1 7 (-105377332282788) false = box30343_6_gram13_left := by decide +kernel

private def box30343_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram13_run0 0 0 1 7 (-105377332282788) true).map Grid.toRows)
private def box30343_6_gram13_right : Option (Grid 12) := box30343_6_gram13_rightRows.map Grid.ofRows
private theorem box30343_6_gram13_right_eq : splitChild? row30343Orientation.signs box30343_6_gram13_run0 0 0 1 7 (-105377332282788) true = box30343_6_gram13_right := by decide +kernel

private def box30343_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram13_left.bind (run row30343Orientation.signs 32 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093906250626052a0b17691408154717451b0517541b041a0419041504193b865a861a8b397b38792a6a9b4a8b497b487b4a5b485b475b4a1b481b471b49184ba74b174b15480734081a971547140717451754197b487b475b4a1b481b471b4ba74b174a174b15454717451754181b975b491b461a49584b174a174b15454717541))).map Grid.toRows)
private def box30343_6_gram14_run0 : Option (Grid 12) := box30343_6_gram14_run0Rows.map Grid.ofRows
private theorem box30343_6_gram14_run0_eq : (box30343_6_gram13_left.bind (run row30343Orientation.signs 32 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093906250626052a0b17691408154717451b0517541b041a0419041504193b865a861a8b397b38792a6a9b4a8b497b487b4a5b485b475b4a1b481b471b49184ba74b174b15480734081a971547140717451754197b487b475b4a1b481b471b4ba74b174a174b15454717451754181b975b491b461a49584b174a174b15454717541)) = box30343_6_gram14_run0 := by decide +kernel

private def box30343_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram14_run0.bind (run row30343Orientation.signs 32 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093906250626052a0b17691408154717451b0517541b041a0419041504193b865a861a8b397b38792a6a9b4a8b497b487b4a5b485b475b4a1b481b471b49184ba74))).map Grid.toRows)
private def box30343_6_gram14_run32 : Option (Grid 12) := box30343_6_gram14_run32Rows.map Grid.ofRows
private theorem box30343_6_gram14_run32_eq : (box30343_6_gram14_run0.bind (run row30343Orientation.signs 32 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093906250626052a0b17691408154717451b0517541b041a0419041504193b865a861a8b397b38792a6a9b4a8b497b487b4a5b485b475b4a1b481b471b49184ba74)) = box30343_6_gram14_run32 := by decide +kernel

private def box30343_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram14_run32.bind (run row30343Orientation.signs 13 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093))).map Grid.toRows)
private def box30343_6_gram14_run64 : Option (Grid 12) := box30343_6_gram14_run64Rows.map Grid.ofRows
private theorem box30343_6_gram14_run64_eq : (box30343_6_gram14_run32.bind (run row30343Orientation.signs 13 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093)) = box30343_6_gram14_run64 := by decide +kernel

private theorem box30343_6_gram14_run : box30343_6_gram13_left.bind (run row30343Orientation.signs 77 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093906250626052a0b17691408154717451b0517541b041a0419041504193b865a861a8b397b38792a6a9b4a8b497b487b4a5b485b475b4a1b481b471b49184ba74b174b15480734081a971547140717451754197b487b475b4a1b481b471b4ba74b174a174b15454717451754181b975b491b461a49584b174a174b15454717541) = box30343_6_gram14_run64 :=
  run_from_eq row30343Orientation.signs 32 45 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093906250626052a0b17691408154717451b0517541b041a0419041504193b865a861a8b397b38792a6a9b4a8b497b487b4a5b485b475b4a1b481b471b49184ba74b174b15480734081a971547140717451754197b487b475b4a1b481b471b4ba74b174a174b15454717451754181b975b491b461a49584b174a174b15454717541 box30343_6_gram14_run0_eq (run_from_eq row30343Orientation.signs 32 13 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093906250626052a0b17691408154717451b0517541b041a0419041504193b865a861a8b397b38792a6a9b4a8b497b487b4a5b485b475b4a1b481b471b49184ba74 box30343_6_gram14_run32_eq (box30343_6_gram14_run64_eq))

def box30343_6_gram14 : Tree 12 := .close 77 0x70a6a0967695a9b497b495b475b4a0b4ba74b0749074b0547093906250626052a0b17691408154717451b0517541b041a0419041504193b865a861a8b397b38792a6a9b4a8b497b487b4a5b485b475b4a1b481b471b49184ba74b174b15480734081a971547140717451754197b487b475b4a1b481b471b4ba74b174a174b15454717451754181b975b491b461a49584b174a174b15454717541
private theorem box30343_6_gram14_checked : box30343_6_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram14_run (by decide +kernel)

private def box30343_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram13_right.bind (run row30343Orientation.signs 32 0x90a6a086a085a0b4b084ba7480544083b073a0739073807360527091705197b874b893b8508643859084b374b354a3548073875360525471b0517051531065a85043403143855310504153973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b154547175b49584b1745471))).map Grid.toRows)
private def box30343_6_gram15_run0 : Option (Grid 12) := box30343_6_gram15_run0Rows.map Grid.ofRows
private theorem box30343_6_gram15_run0_eq : (box30343_6_gram13_right.bind (run row30343Orientation.signs 32 0x90a6a086a085a0b4b084ba7480544083b073a0739073807360527091705197b874b893b8508643859084b374b354a3548073875360525471b0517051531065a85043403143855310504153973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b154547175b49584b1745471)) = box30343_6_gram15_run0 := by decide +kernel

private def box30343_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram15_run0.bind (run row30343Orientation.signs 27 0x90a6a086a085a0b4b084ba7480544083b073a0739073807360527091705197b874b893b8508643859084b374b354a354807387536052))).map Grid.toRows)
private def box30343_6_gram15_run32 : Option (Grid 12) := box30343_6_gram15_run32Rows.map Grid.ofRows
private theorem box30343_6_gram15_run32_eq : (box30343_6_gram15_run0.bind (run row30343Orientation.signs 27 0x90a6a086a085a0b4b084ba7480544083b073a0739073807360527091705197b874b893b8508643859084b374b354a354807387536052)) = box30343_6_gram15_run32 := by decide +kernel

private theorem box30343_6_gram15_run : box30343_6_gram13_right.bind (run row30343Orientation.signs 59 0x90a6a086a085a0b4b084ba7480544083b073a0739073807360527091705197b874b893b8508643859084b374b354a3548073875360525471b0517051531065a85043403143855310504153973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b154547175b49584b1745471) = box30343_6_gram15_run32 :=
  run_from_eq row30343Orientation.signs 32 27 0x90a6a086a085a0b4b084ba7480544083b073a0739073807360527091705197b874b893b8508643859084b374b354a3548073875360525471b0517051531065a85043403143855310504153973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b154547175b49584b1745471 box30343_6_gram15_run0_eq (box30343_6_gram15_run32_eq)

def box30343_6_gram15 : Tree 12 := .close 59 0x90a6a086a085a0b4b084ba7480544083b073a0739073807360527091705197b874b893b8508643859084b374b354a3548073875360525471b0517051531065a85043403143855310504153973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b154547175b49584b1745471
private theorem box30343_6_gram15_checked : box30343_6_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram15_run (by decide +kernel)

def box30343_6_gram13 : Tree 12 := .split 17 0x75b4547175b4547175b4547153b775b480735471b397b38797b487b475b48794ba74 1 7 (-105377332282788) box30343_6_gram14 box30343_6_gram15
private theorem box30343_6_gram13_checked : box30343_6_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box30343_6_gram13_run box30343_6_gram13_left_eq box30343_6_gram13_right_eq box30343_6_gram14_checked box30343_6_gram15_checked

def box30343_6_gram7 : Tree 12 := .split 0 0x0 4 7 (-70972074643024) box30343_6_gram8 box30343_6_gram13
private theorem box30343_6_gram7_checked : box30343_6_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_6_gram7_run box30343_6_gram7_left_eq box30343_6_gram7_right_eq box30343_6_gram8_checked box30343_6_gram13_checked

def box30343_6_gram1 : Tree 12 := .split 0 0x0 1 7 (-135166649117030) box30343_6_gram2 box30343_6_gram7
theorem box30343_6_gram1_checked : box30343_6_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_6_gram1_run box30343_6_gram1_left_eq box30343_6_gram1_right_eq box30343_6_gram2_checked box30343_6_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
