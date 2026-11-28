module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box05.Bounds

/-! # Gram checks for row 30343 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_5_gram1_run : box30343_5_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_5_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_5_gram0_left

private def box30343_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram0_left 0 0 1 7 (-134888347311009) false).map Grid.toRows)
private def box30343_5_gram1_left : Option (Grid 12) := box30343_5_gram1_leftRows.map Grid.ofRows
private theorem box30343_5_gram1_left_eq : splitChild? row30343Orientation.signs box30343_5_gram0_left 0 0 1 7 (-134888347311009) false = box30343_5_gram1_left := by decide +kernel

private def box30343_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram0_left 0 0 1 7 (-134888347311009) true).map Grid.toRows)
private def box30343_5_gram1_right : Option (Grid 12) := box30343_5_gram1_rightRows.map Grid.ofRows
private theorem box30343_5_gram1_right_eq : splitChild? row30343Orientation.signs box30343_5_gram0_left 0 0 1 7 (-134888347311009) true = box30343_5_gram1_right := by decide +kernel

private theorem box30343_5_gram2_run : box30343_5_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_5_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_5_gram1_left

private def box30343_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram1_left 0 0 4 7 (-70656887134918) false).map Grid.toRows)
private def box30343_5_gram2_left : Option (Grid 12) := box30343_5_gram2_leftRows.map Grid.ofRows
private theorem box30343_5_gram2_left_eq : splitChild? row30343Orientation.signs box30343_5_gram1_left 0 0 4 7 (-70656887134918) false = box30343_5_gram2_left := by decide +kernel

private def box30343_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram1_left 0 0 4 7 (-70656887134918) true).map Grid.toRows)
private def box30343_5_gram2_right : Option (Grid 12) := box30343_5_gram2_rightRows.map Grid.ofRows
private theorem box30343_5_gram2_right_eq : splitChild? row30343Orientation.signs box30343_5_gram1_left 0 0 4 7 (-70656887134918) true = box30343_5_gram2_right := by decide +kernel

private def box30343_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram2_left.bind (run row30343Orientation.signs 19 0x719374ba76a491a4ba74a17474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_5_gram3_run0 : Option (Grid 12) := box30343_5_gram3_run0Rows.map Grid.ofRows
private theorem box30343_5_gram3_run0_eq : (box30343_5_gram2_left.bind (run row30343Orientation.signs 19 0x719374ba76a491a4ba74a17474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74)) = box30343_5_gram3_run0 := by decide +kernel

private theorem box30343_5_gram3_run : box30343_5_gram2_left.bind (run row30343Orientation.signs 19 0x719374ba76a491a4ba74a17474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74) = box30343_5_gram3_run0 :=
  box30343_5_gram3_run0_eq

private def box30343_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram3_run0 0 0 1 7 (-164364851849661) false).map Grid.toRows)
private def box30343_5_gram3_left : Option (Grid 12) := box30343_5_gram3_leftRows.map Grid.ofRows
private theorem box30343_5_gram3_left_eq : splitChild? row30343Orientation.signs box30343_5_gram3_run0 0 0 1 7 (-164364851849661) false = box30343_5_gram3_left := by decide +kernel

private def box30343_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram3_run0 0 0 1 7 (-164364851849661) true).map Grid.toRows)
private def box30343_5_gram3_right : Option (Grid 12) := box30343_5_gram3_rightRows.map Grid.ofRows
private theorem box30343_5_gram3_right_eq : splitChild? row30343Orientation.signs box30343_5_gram3_run0 0 0 1 7 (-164364851849661) true = box30343_5_gram3_right := by decide +kernel

private def box30343_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram3_left.bind (run row30343Orientation.signs 21 0x71b4b15454717451754174ba75b471b4ba74b15454717451754175b471b4b1545471754175b454717541))).map Grid.toRows)
private def box30343_5_gram4_run0 : Option (Grid 12) := box30343_5_gram4_run0Rows.map Grid.ofRows
private theorem box30343_5_gram4_run0_eq : (box30343_5_gram3_left.bind (run row30343Orientation.signs 21 0x71b4b15454717451754174ba75b471b4ba74b15454717451754175b471b4b1545471754175b454717541)) = box30343_5_gram4_run0 := by decide +kernel

private theorem box30343_5_gram4_run : box30343_5_gram3_left.bind (run row30343Orientation.signs 21 0x71b4b15454717451754174ba75b471b4ba74b15454717451754175b471b4b1545471754175b454717541) = box30343_5_gram4_run0 :=
  box30343_5_gram4_run0_eq

def box30343_5_gram4 : Tree 12 := .close 21 0x71b4b15454717451754174ba75b471b4ba74b15454717451754175b471b4b1545471754175b454717541
private theorem box30343_5_gram4_checked : box30343_5_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram4_run (by decide +kernel)

private def box30343_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram3_right.bind (run row30343Orientation.signs 32 0xa865a5b465828652821082ba21baa2868076a1b4b254b1547083605254714251821065a8508742b6807682b521b5a5b485b475b481b4b254b154506260525471425181b965a8508742b64296b295a5b495b485b475b491a4a894b694b154547164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041))).map Grid.toRows)
private def box30343_5_gram5_run0 : Option (Grid 12) := box30343_5_gram5_run0Rows.map Grid.ofRows
private theorem box30343_5_gram5_run0_eq : (box30343_5_gram3_right.bind (run row30343Orientation.signs 32 0xa865a5b465828652821082ba21baa2868076a1b4b254b1547083605254714251821065a8508742b6807682b521b5a5b485b475b481b4b254b154506260525471425181b965a8508742b64296b295a5b495b485b475b491a4a894b694b154547164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041)) = box30343_5_gram5_run0 := by decide +kernel

private def box30343_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram5_run0.bind (run row30343Orientation.signs 31 0xa865a5b465828652821082ba21baa2868076a1b4b254b1547083605254714251821065a8508742b6807682b521b5a5b485b475b481b4b254b15450626052))).map Grid.toRows)
private def box30343_5_gram5_run32 : Option (Grid 12) := box30343_5_gram5_run32Rows.map Grid.ofRows
private theorem box30343_5_gram5_run32_eq : (box30343_5_gram5_run0.bind (run row30343Orientation.signs 31 0xa865a5b465828652821082ba21baa2868076a1b4b254b1547083605254714251821065a8508742b6807682b521b5a5b485b475b481b4b254b15450626052)) = box30343_5_gram5_run32 := by decide +kernel

private theorem box30343_5_gram5_run : box30343_5_gram3_right.bind (run row30343Orientation.signs 63 0xa865a5b465828652821082ba21baa2868076a1b4b254b1547083605254714251821065a8508742b6807682b521b5a5b485b475b481b4b254b154506260525471425181b965a8508742b64296b295a5b495b485b475b491a4a894b694b154547164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041) = box30343_5_gram5_run32 :=
  run_from_eq row30343Orientation.signs 32 31 0xa865a5b465828652821082ba21baa2868076a1b4b254b1547083605254714251821065a8508742b6807682b521b5a5b485b475b481b4b254b154506260525471425181b965a8508742b64296b295a5b495b485b475b491a4a894b694b154547164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041 box30343_5_gram5_run0_eq (box30343_5_gram5_run32_eq)

def box30343_5_gram5 : Tree 12 := .close 63 0xa865a5b465828652821082ba21baa2868076a1b4b254b1547083605254714251821065a8508742b6807682b521b5a5b485b475b481b4b254b154506260525471425181b965a8508742b64296b295a5b495b485b475b491a4a894b694b154547164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041
private theorem box30343_5_gram5_checked : box30343_5_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_5_gram5_run (by decide +kernel)

def box30343_5_gram3 : Tree 12 := .split 19 0x719374ba76a491a4ba74a17474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74 1 7 (-164364851849661) box30343_5_gram4 box30343_5_gram5
private theorem box30343_5_gram3_checked : box30343_5_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_5_gram3_run box30343_5_gram3_left_eq box30343_5_gram3_right_eq box30343_5_gram4_checked box30343_5_gram5_checked

private def box30343_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram2_right.bind (run row30343Orientation.signs 9 0x745154b775b454b1754154b775b4b1747541))).map Grid.toRows)
private def box30343_5_gram6_run0 : Option (Grid 12) := box30343_5_gram6_run0Rows.map Grid.ofRows
private theorem box30343_5_gram6_run0_eq : (box30343_5_gram2_right.bind (run row30343Orientation.signs 9 0x745154b775b454b1754154b775b4b1747541)) = box30343_5_gram6_run0 := by decide +kernel

private theorem box30343_5_gram6_run : box30343_5_gram2_right.bind (run row30343Orientation.signs 9 0x745154b775b454b1754154b775b4b1747541) = box30343_5_gram6_run0 :=
  box30343_5_gram6_run0_eq

def box30343_5_gram6 : Tree 12 := .close 9 0x745154b775b454b1754154b775b4b1747541
private theorem box30343_5_gram6_checked : box30343_5_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box30343_5_gram6_run (by decide +kernel)

def box30343_5_gram2 : Tree 12 := .split 0 0x0 4 7 (-70656887134918) box30343_5_gram3 box30343_5_gram6
private theorem box30343_5_gram2_checked : box30343_5_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_5_gram2_run box30343_5_gram2_left_eq box30343_5_gram2_right_eq box30343_5_gram3_checked box30343_5_gram6_checked

private theorem box30343_5_gram7_run : box30343_5_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_5_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_5_gram1_right

private def box30343_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram1_right 0 0 4 7 (-70656887134918) false).map Grid.toRows)
private def box30343_5_gram7_left : Option (Grid 12) := box30343_5_gram7_leftRows.map Grid.ofRows
private theorem box30343_5_gram7_left_eq : splitChild? row30343Orientation.signs box30343_5_gram1_right 0 0 4 7 (-70656887134918) false = box30343_5_gram7_left := by decide +kernel

private def box30343_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram1_right 0 0 4 7 (-70656887134918) true).map Grid.toRows)
private def box30343_5_gram7_right : Option (Grid 12) := box30343_5_gram7_rightRows.map Grid.ofRows
private theorem box30343_5_gram7_right_eq : splitChild? row30343Orientation.signs box30343_5_gram1_right 0 0 4 7 (-70656887134918) true = box30343_5_gram7_right := by decide +kernel

private def box30343_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram7_left.bind (run row30343Orientation.signs 16 0x74baba7474ba64a8a89487947694ba7474ba64a9a9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_5_gram8_run0 : Option (Grid 12) := box30343_5_gram8_run0Rows.map Grid.ofRows
private theorem box30343_5_gram8_run0_eq : (box30343_5_gram7_left.bind (run row30343Orientation.signs 16 0x74baba7474ba64a8a89487947694ba7474ba64a9a9b497b4ba7474baa9b8ba74)) = box30343_5_gram8_run0 := by decide +kernel

private theorem box30343_5_gram8_run : box30343_5_gram7_left.bind (run row30343Orientation.signs 16 0x74baba7474ba64a8a89487947694ba7474ba64a9a9b497b4ba7474baa9b8ba74) = box30343_5_gram8_run0 :=
  box30343_5_gram8_run0_eq

private def box30343_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram8_run0 0 0 1 7 (-104458759899332) false).map Grid.toRows)
private def box30343_5_gram8_left : Option (Grid 12) := box30343_5_gram8_leftRows.map Grid.ofRows
private theorem box30343_5_gram8_left_eq : splitChild? row30343Orientation.signs box30343_5_gram8_run0 0 0 1 7 (-104458759899332) false = box30343_5_gram8_left := by decide +kernel

private def box30343_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram8_run0 0 0 1 7 (-104458759899332) true).map Grid.toRows)
private def box30343_5_gram8_right : Option (Grid 12) := box30343_5_gram8_rightRows.map Grid.ofRows
private theorem box30343_5_gram8_right_eq : splitChild? row30343Orientation.signs box30343_5_gram8_run0 0 0 1 7 (-104458759899332) true = box30343_5_gram8_right := by decide +kernel

private def box30343_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram8_left.bind (run row30343Orientation.signs 32 0xb284b2548254827342517241324121303210319742b621b572b49184b25472543254b1545471425182b9539742b695b475b481b4b254b1545471425142b6429672b5b29595b475b4b6949584547164a993b843b8b6a853b7b38792a6a296a9b497b487b475b481a4ba74b174a1745471))).map Grid.toRows)
private def box30343_5_gram9_run0 : Option (Grid 12) := box30343_5_gram9_run0Rows.map Grid.ofRows
private theorem box30343_5_gram9_run0_eq : (box30343_5_gram8_left.bind (run row30343Orientation.signs 32 0xb284b2548254827342517241324121303210319742b621b572b49184b25472543254b1545471425182b9539742b695b475b481b4b254b1545471425142b6429672b5b29595b475b4b6949584547164a993b843b8b6a853b7b38792a6a296a9b497b487b475b481a4ba74b174a1745471)) = box30343_5_gram9_run0 := by decide +kernel

private def box30343_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram9_run0.bind (run row30343Orientation.signs 24 0xb284b2548254827342517241324121303210319742b621b572b49184b25472543254b1545471425182b9539742b695b4))).map Grid.toRows)
private def box30343_5_gram9_run32 : Option (Grid 12) := box30343_5_gram9_run32Rows.map Grid.ofRows
private theorem box30343_5_gram9_run32_eq : (box30343_5_gram9_run0.bind (run row30343Orientation.signs 24 0xb284b2548254827342517241324121303210319742b621b572b49184b25472543254b1545471425182b9539742b695b4)) = box30343_5_gram9_run32 := by decide +kernel

private theorem box30343_5_gram9_run : box30343_5_gram8_left.bind (run row30343Orientation.signs 56 0xb284b2548254827342517241324121303210319742b621b572b49184b25472543254b1545471425182b9539742b695b475b481b4b254b1545471425142b6429672b5b29595b475b4b6949584547164a993b843b8b6a853b7b38792a6a296a9b497b487b475b481a4ba74b174a1745471) = box30343_5_gram9_run32 :=
  run_from_eq row30343Orientation.signs 32 24 0xb284b2548254827342517241324121303210319742b621b572b49184b25472543254b1545471425182b9539742b695b475b481b4b254b1545471425142b6429672b5b29595b475b4b6949584547164a993b843b8b6a853b7b38792a6a296a9b497b487b475b481a4ba74b174a1745471 box30343_5_gram9_run0_eq (box30343_5_gram9_run32_eq)

def box30343_5_gram9 : Tree 12 := .close 56 0xb284b2548254827342517241324121303210319742b621b572b49184b25472543254b1545471425182b9539742b695b475b481b4b254b1545471425142b6429672b5b29595b475b4b6949584547164a993b843b8b6a853b7b38792a6a296a9b497b487b475b481a4ba74b174a1745471
private theorem box30343_5_gram9_checked : box30343_5_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram9_run (by decide +kernel)

private def box30343_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram8_right.bind (run row30343Orientation.signs 12 0xb694918454b164a993b8b387a9b487b481b4b1a481a4a174))).map Grid.toRows)
private def box30343_5_gram10_run0 : Option (Grid 12) := box30343_5_gram10_run0Rows.map Grid.ofRows
private theorem box30343_5_gram10_run0_eq : (box30343_5_gram8_right.bind (run row30343Orientation.signs 12 0xb694918454b164a993b8b387a9b487b481b4b1a481a4a174)) = box30343_5_gram10_run0 := by decide +kernel

private theorem box30343_5_gram10_run : box30343_5_gram8_right.bind (run row30343Orientation.signs 12 0xb694918454b164a993b8b387a9b487b481b4b1a481a4a174) = box30343_5_gram10_run0 :=
  box30343_5_gram10_run0_eq

private def box30343_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram10_run0 0 0 4 7 (-87792777027595) false).map Grid.toRows)
private def box30343_5_gram10_left : Option (Grid 12) := box30343_5_gram10_leftRows.map Grid.ofRows
private theorem box30343_5_gram10_left_eq : splitChild? row30343Orientation.signs box30343_5_gram10_run0 0 0 4 7 (-87792777027595) false = box30343_5_gram10_left := by decide +kernel

private def box30343_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram10_run0 0 0 4 7 (-87792777027595) true).map Grid.toRows)
private def box30343_5_gram10_right : Option (Grid 12) := box30343_5_gram10_rightRows.map Grid.ofRows
private theorem box30343_5_gram10_right_eq : splitChild? row30343Orientation.signs box30343_5_gram10_run0 0 0 4 7 (-87792777027595) true = box30343_5_gram10_right := by decide +kernel

private def box30343_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram10_left.bind (run row30343Orientation.signs 28 0x7096907697b4607470647093904390626052709190415041403174ba64b993b843b8b6a876a865a83197b38792a6a8b497b487b4a5b4ba74))).map Grid.toRows)
private def box30343_5_gram11_run0 : Option (Grid 12) := box30343_5_gram11_run0Rows.map Grid.ofRows
private theorem box30343_5_gram11_run0_eq : (box30343_5_gram10_left.bind (run row30343Orientation.signs 28 0x7096907697b4607470647093904390626052709190415041403174ba64b993b843b8b6a876a865a83197b38792a6a8b497b487b4a5b4ba74)) = box30343_5_gram11_run0 := by decide +kernel

private theorem box30343_5_gram11_run : box30343_5_gram10_left.bind (run row30343Orientation.signs 28 0x7096907697b4607470647093904390626052709190415041403174ba64b993b843b8b6a876a865a83197b38792a6a8b497b487b4a5b4ba74) = box30343_5_gram11_run0 :=
  box30343_5_gram11_run0_eq

def box30343_5_gram11 : Tree 12 := .close 28 0x7096907697b4607470647093904390626052709190415041403174ba64b993b843b8b6a876a865a83197b38792a6a8b497b487b4a5b4ba74
private theorem box30343_5_gram11_checked : box30343_5_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram11_run (by decide +kernel)

private def box30343_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram10_right.bind (run row30343Orientation.signs 31 0x407640b570b450b476a4b064b043504360525471b051b0415041403164a943b865a853b73197b3879387a9b4a8b497b487b4a5b475b4ba74b17491745471))).map Grid.toRows)
private def box30343_5_gram12_run0 : Option (Grid 12) := box30343_5_gram12_run0Rows.map Grid.ofRows
private theorem box30343_5_gram12_run0_eq : (box30343_5_gram10_right.bind (run row30343Orientation.signs 31 0x407640b570b450b476a4b064b043504360525471b051b0415041403164a943b865a853b73197b3879387a9b4a8b497b487b4a5b475b4ba74b17491745471)) = box30343_5_gram12_run0 := by decide +kernel

private theorem box30343_5_gram12_run : box30343_5_gram10_right.bind (run row30343Orientation.signs 31 0x407640b570b450b476a4b064b043504360525471b051b0415041403164a943b865a853b73197b3879387a9b4a8b497b487b4a5b475b4ba74b17491745471) = box30343_5_gram12_run0 :=
  box30343_5_gram12_run0_eq

def box30343_5_gram12 : Tree 12 := .close 31 0x407640b570b450b476a4b064b043504360525471b051b0415041403164a943b865a853b73197b3879387a9b4a8b497b487b4a5b475b4ba74b17491745471
private theorem box30343_5_gram12_checked : box30343_5_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30343_5_gram12_run (by decide +kernel)

def box30343_5_gram10 : Tree 12 := .split 12 0xb694918454b164a993b8b387a9b487b481b4b1a481a4a174 4 7 (-87792777027595) box30343_5_gram11 box30343_5_gram12
private theorem box30343_5_gram10_checked : box30343_5_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box30343_5_gram10_run box30343_5_gram10_left_eq box30343_5_gram10_right_eq box30343_5_gram11_checked box30343_5_gram12_checked

def box30343_5_gram8 : Tree 12 := .split 16 0x74baba7474ba64a8a89487947694ba7474ba64a9a9b497b4ba7474baa9b8ba74 1 7 (-104458759899332) box30343_5_gram9 box30343_5_gram10
private theorem box30343_5_gram8_checked : box30343_5_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box30343_5_gram8_run box30343_5_gram8_left_eq box30343_5_gram8_right_eq box30343_5_gram9_checked box30343_5_gram10_checked

private def box30343_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547153b775b480735471b397b38797b487b475b48794ba74))).map Grid.toRows)
private def box30343_5_gram13_run0 : Option (Grid 12) := box30343_5_gram13_run0Rows.map Grid.ofRows
private theorem box30343_5_gram13_run0_eq : (box30343_5_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547153b775b480735471b397b38797b487b475b48794ba74)) = box30343_5_gram13_run0 := by decide +kernel

private theorem box30343_5_gram13_run : box30343_5_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547153b775b480735471b397b38797b487b475b48794ba74) = box30343_5_gram13_run0 :=
  box30343_5_gram13_run0_eq

private def box30343_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram13_run0 0 0 1 7 (-104458759899332) false).map Grid.toRows)
private def box30343_5_gram13_left : Option (Grid 12) := box30343_5_gram13_leftRows.map Grid.ofRows
private theorem box30343_5_gram13_left_eq : splitChild? row30343Orientation.signs box30343_5_gram13_run0 0 0 1 7 (-104458759899332) false = box30343_5_gram13_left := by decide +kernel

private def box30343_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram13_run0 0 0 1 7 (-104458759899332) true).map Grid.toRows)
private def box30343_5_gram13_right : Option (Grid 12) := box30343_5_gram13_rightRows.map Grid.ofRows
private theorem box30343_5_gram13_right_eq : splitChild? row30343Orientation.signs box30343_5_gram13_run0 0 0 1 7 (-104458759899332) true = box30343_5_gram13_right := by decide +kernel

private def box30343_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram13_left.bind (run row30343Orientation.signs 32 0x50626052608150418031403165a861a83197438597b4a5b485b4a1b491b481b471b4ba74b174a174b15454717451754153106198539731975087a8b497b487b485b475b481b471b4ba74b154547174517541704181b975b491b471b4b174b15454717541))).map Grid.toRows)
private def box30343_5_gram14_run0 : Option (Grid 12) := box30343_5_gram14_run0Rows.map Grid.ofRows
private theorem box30343_5_gram14_run0_eq : (box30343_5_gram13_left.bind (run row30343Orientation.signs 32 0x50626052608150418031403165a861a83197438597b4a5b485b4a1b491b481b471b4ba74b174a174b15454717451754153106198539731975087a8b497b487b485b475b481b471b4ba74b154547174517541704181b975b491b471b4b174b15454717541)) = box30343_5_gram14_run0 := by decide +kernel

private def box30343_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram14_run0.bind (run row30343Orientation.signs 18 0x50626052608150418031403165a861a83197438597b4a5b485b4a1b491b481b471b4ba74))).map Grid.toRows)
private def box30343_5_gram14_run32 : Option (Grid 12) := box30343_5_gram14_run32Rows.map Grid.ofRows
private theorem box30343_5_gram14_run32_eq : (box30343_5_gram14_run0.bind (run row30343Orientation.signs 18 0x50626052608150418031403165a861a83197438597b4a5b485b4a1b491b481b471b4ba74)) = box30343_5_gram14_run32 := by decide +kernel

private theorem box30343_5_gram14_run : box30343_5_gram13_left.bind (run row30343Orientation.signs 50 0x50626052608150418031403165a861a83197438597b4a5b485b4a1b491b481b471b4ba74b174a174b15454717451754153106198539731975087a8b497b487b485b475b481b471b4ba74b154547174517541704181b975b491b471b4b174b15454717541) = box30343_5_gram14_run32 :=
  run_from_eq row30343Orientation.signs 32 18 0x50626052608150418031403165a861a83197438597b4a5b485b4a1b491b481b471b4ba74b174a174b15454717451754153106198539731975087a8b497b487b485b475b481b471b4ba74b154547174517541704181b975b491b471b4b174b15454717541 box30343_5_gram14_run0_eq (box30343_5_gram14_run32_eq)

def box30343_5_gram14 : Tree 12 := .close 50 0x50626052608150418031403165a861a83197438597b4a5b485b4a1b491b481b471b4ba74b174a174b15454717451754153106198539731975087a8b497b487b485b475b481b471b4ba74b154547174517541704181b975b491b471b4b174b15454717541
private theorem box30343_5_gram14_checked : box30343_5_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram14_run (by decide +kernel)

private def box30343_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram13_right.bind (run row30343Orientation.signs 32 0x405350435062408154716580531074b843b853b731b73197b38743855084b3548054758340838573807387535043605240817051531093b843b8b374b35480735043705150414031531065a853974385a5b485b475b45471504153105397319795b475b481b49184b15440815471504175b481b4b1544081547175b481b4b154547181b975b491b4b174b1545471))).map Grid.toRows)
private def box30343_5_gram15_run0 : Option (Grid 12) := box30343_5_gram15_run0Rows.map Grid.ofRows
private theorem box30343_5_gram15_run0_eq : (box30343_5_gram13_right.bind (run row30343Orientation.signs 32 0x405350435062408154716580531074b843b853b731b73197b38743855084b3548054758340838573807387535043605240817051531093b843b8b374b35480735043705150414031531065a853974385a5b485b475b45471504153105397319795b475b481b49184b15440815471504175b481b4b1544081547175b481b4b154547181b975b491b4b174b1545471)) = box30343_5_gram15_run0 := by decide +kernel

private def box30343_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram15_run0.bind (run row30343Orientation.signs 32 0x405350435062408154716580531074b843b853b731b73197b38743855084b3548054758340838573807387535043605240817051531093b843b8b374b35480735043705150414031531065a85397))).map Grid.toRows)
private def box30343_5_gram15_run32 : Option (Grid 12) := box30343_5_gram15_run32Rows.map Grid.ofRows
private theorem box30343_5_gram15_run32_eq : (box30343_5_gram15_run0.bind (run row30343Orientation.signs 32 0x405350435062408154716580531074b843b853b731b73197b38743855084b3548054758340838573807387535043605240817051531093b843b8b374b35480735043705150414031531065a85397)) = box30343_5_gram15_run32 := by decide +kernel

private def box30343_5_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram15_run32.bind (run row30343Orientation.signs 7 0x4053504350624081547165805310))).map Grid.toRows)
private def box30343_5_gram15_run64 : Option (Grid 12) := box30343_5_gram15_run64Rows.map Grid.ofRows
private theorem box30343_5_gram15_run64_eq : (box30343_5_gram15_run32.bind (run row30343Orientation.signs 7 0x4053504350624081547165805310)) = box30343_5_gram15_run64 := by decide +kernel

private theorem box30343_5_gram15_run : box30343_5_gram13_right.bind (run row30343Orientation.signs 71 0x405350435062408154716580531074b843b853b731b73197b38743855084b3548054758340838573807387535043605240817051531093b843b8b374b35480735043705150414031531065a853974385a5b485b475b45471504153105397319795b475b481b49184b15440815471504175b481b4b1544081547175b481b4b154547181b975b491b4b174b1545471) = box30343_5_gram15_run64 :=
  run_from_eq row30343Orientation.signs 32 39 0x405350435062408154716580531074b843b853b731b73197b38743855084b3548054758340838573807387535043605240817051531093b843b8b374b35480735043705150414031531065a853974385a5b485b475b45471504153105397319795b475b481b49184b15440815471504175b481b4b1544081547175b481b4b154547181b975b491b4b174b1545471 box30343_5_gram15_run0_eq (run_from_eq row30343Orientation.signs 32 7 0x405350435062408154716580531074b843b853b731b73197b38743855084b3548054758340838573807387535043605240817051531093b843b8b374b35480735043705150414031531065a85397 box30343_5_gram15_run32_eq (box30343_5_gram15_run64_eq))

def box30343_5_gram15 : Tree 12 := .close 71 0x405350435062408154716580531074b843b853b731b73197b38743855084b3548054758340838573807387535043605240817051531093b843b8b374b35480735043705150414031531065a853974385a5b485b475b45471504153105397319795b475b481b49184b15440815471504175b481b4b1544081547175b481b4b154547181b975b491b4b174b1545471
private theorem box30343_5_gram15_checked : box30343_5_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box30343_5_gram15_run (by decide +kernel)

def box30343_5_gram13 : Tree 12 := .split 17 0x75b4547175b4547175b4547153b775b480735471b397b38797b487b475b48794ba74 1 7 (-104458759899332) box30343_5_gram14 box30343_5_gram15
private theorem box30343_5_gram13_checked : box30343_5_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box30343_5_gram13_run box30343_5_gram13_left_eq box30343_5_gram13_right_eq box30343_5_gram14_checked box30343_5_gram15_checked

def box30343_5_gram7 : Tree 12 := .split 0 0x0 4 7 (-70656887134918) box30343_5_gram8 box30343_5_gram13
private theorem box30343_5_gram7_checked : box30343_5_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_5_gram7_run box30343_5_gram7_left_eq box30343_5_gram7_right_eq box30343_5_gram8_checked box30343_5_gram13_checked

def box30343_5_gram1 : Tree 12 := .split 0 0x0 1 7 (-134888347311009) box30343_5_gram2 box30343_5_gram7
theorem box30343_5_gram1_checked : box30343_5_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_5_gram1_run box30343_5_gram1_left_eq box30343_5_gram1_right_eq box30343_5_gram2_checked box30343_5_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
