module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box03.Bounds

/-! # Gram checks for row 30343 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_3_gram1_run : box30343_3_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_3_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_3_gram0_left

private def box30343_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram0_left 0 0 1 7 (-136142077273250) false).map Grid.toRows)
private def box30343_3_gram1_left : Option (Grid 12) := box30343_3_gram1_leftRows.map Grid.ofRows
private theorem box30343_3_gram1_left_eq : splitChild? row30343Orientation.signs box30343_3_gram0_left 0 0 1 7 (-136142077273250) false = box30343_3_gram1_left := by decide +kernel

private def box30343_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram0_left 0 0 1 7 (-136142077273250) true).map Grid.toRows)
private def box30343_3_gram1_right : Option (Grid 12) := box30343_3_gram1_rightRows.map Grid.ofRows
private theorem box30343_3_gram1_right_eq : splitChild? row30343Orientation.signs box30343_3_gram0_left 0 0 1 7 (-136142077273250) true = box30343_3_gram1_right := by decide +kernel

private theorem box30343_3_gram2_run : box30343_3_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_3_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_3_gram1_left

private def box30343_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram1_left 0 0 4 7 (-69999892331680) false).map Grid.toRows)
private def box30343_3_gram2_left : Option (Grid 12) := box30343_3_gram2_leftRows.map Grid.ofRows
private theorem box30343_3_gram2_left_eq : splitChild? row30343Orientation.signs box30343_3_gram1_left 0 0 4 7 (-69999892331680) false = box30343_3_gram2_left := by decide +kernel

private def box30343_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram1_left 0 0 4 7 (-69999892331680) true).map Grid.toRows)
private def box30343_3_gram2_right : Option (Grid 12) := box30343_3_gram2_rightRows.map Grid.ofRows
private theorem box30343_3_gram2_right_eq : splitChild? row30343Orientation.signs box30343_3_gram1_left 0 0 4 7 (-69999892331680) true = box30343_3_gram2_right := by decide +kernel

private def box30343_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram2_left.bind (run row30343Orientation.signs 27 0x719354b174ba76a891a4a894ba74b174a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b487b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_3_gram3_run0 : Option (Grid 12) := box30343_3_gram3_run0Rows.map Grid.ofRows
private theorem box30343_3_gram3_run0_eq : (box30343_3_gram2_left.bind (run row30343Orientation.signs 27 0x719354b174ba76a891a4a894ba74b174a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b487b4ba7474baa9b8ba74)) = box30343_3_gram3_run0 := by decide +kernel

private theorem box30343_3_gram3_run : box30343_3_gram2_left.bind (run row30343Orientation.signs 27 0x719354b174ba76a891a4a894ba74b174a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b487b4ba7474baa9b8ba74) = box30343_3_gram3_run0 :=
  box30343_3_gram3_run0_eq

private def box30343_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram3_run0 0 0 1 7 (-166335539910823) false).map Grid.toRows)
private def box30343_3_gram3_left : Option (Grid 12) := box30343_3_gram3_leftRows.map Grid.ofRows
private theorem box30343_3_gram3_left_eq : splitChild? row30343Orientation.signs box30343_3_gram3_run0 0 0 1 7 (-166335539910823) false = box30343_3_gram3_left := by decide +kernel

private def box30343_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram3_run0 0 0 1 7 (-166335539910823) true).map Grid.toRows)
private def box30343_3_gram3_right : Option (Grid 12) := box30343_3_gram3_rightRows.map Grid.ofRows
private theorem box30343_3_gram3_right_eq : splitChild? row30343Orientation.signs box30343_3_gram3_run0 0 0 1 7 (-166335539910823) true = box30343_3_gram3_right := by decide +kernel

private def box30343_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram3_left.bind (run row30343Orientation.signs 27 0xba74ba54a57154717451a541754154b7a1b775b4a1b471b4b15454717541543143b853b73197b38797b487b475b471b4b15454717541))).map Grid.toRows)
private def box30343_3_gram4_run0 : Option (Grid 12) := box30343_3_gram4_run0Rows.map Grid.ofRows
private theorem box30343_3_gram4_run0_eq : (box30343_3_gram3_left.bind (run row30343Orientation.signs 27 0xba74ba54a57154717451a541754154b7a1b775b4a1b471b4b15454717541543143b853b73197b38797b487b475b471b4b15454717541)) = box30343_3_gram4_run0 := by decide +kernel

private theorem box30343_3_gram4_run : box30343_3_gram3_left.bind (run row30343Orientation.signs 27 0xba74ba54a57154717451a541754154b7a1b775b4a1b471b4b15454717541543143b853b73197b38797b487b475b471b4b15454717541) = box30343_3_gram4_run0 :=
  box30343_3_gram4_run0_eq

def box30343_3_gram4 : Tree 12 := .close 27 0xba74ba54a57154717451a541754154b7a1b775b4a1b471b4b15454717541543143b853b73197b38797b487b475b471b4b15454717541
private theorem box30343_3_gram4_checked : box30343_3_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram4_run (by decide +kernel)

private def box30343_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram3_right.bind (run row30343Orientation.signs 32 0x821082b921b992a680a6a285a5b485b4b2546052a08154714251a051823065a8a1b7508742b6a5868076a5b485b475b4a1b481b4b2543254b154a0735062605254714251531081b965a853973197508742b64296b295a5b495b485b475b491a4a394b1545062547164a943b8b6a865a853b7b38792a6a296a9b497b487b4a5b475b49584b174a174547175417041))).map Grid.toRows)
private def box30343_3_gram5_run0 : Option (Grid 12) := box30343_3_gram5_run0Rows.map Grid.ofRows
private theorem box30343_3_gram5_run0_eq : (box30343_3_gram3_right.bind (run row30343Orientation.signs 32 0x821082b921b992a680a6a285a5b485b4b2546052a08154714251a051823065a8a1b7508742b6a5868076a5b485b475b4a1b481b4b2543254b154a0735062605254714251531081b965a853973197508742b64296b295a5b495b485b475b491a4a394b1545062547164a943b8b6a865a853b7b38792a6a296a9b497b487b4a5b475b49584b174a174547175417041)) = box30343_3_gram5_run0 := by decide +kernel

private def box30343_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram5_run0.bind (run row30343Orientation.signs 32 0x821082b921b992a680a6a285a5b485b4b2546052a08154714251a051823065a8a1b7508742b6a5868076a5b485b475b4a1b481b4b2543254b154a0735062605254714251531081b965a853973197))).map Grid.toRows)
private def box30343_3_gram5_run32 : Option (Grid 12) := box30343_3_gram5_run32Rows.map Grid.ofRows
private theorem box30343_3_gram5_run32_eq : (box30343_3_gram5_run0.bind (run row30343Orientation.signs 32 0x821082b921b992a680a6a285a5b485b4b2546052a08154714251a051823065a8a1b7508742b6a5868076a5b485b475b4a1b481b4b2543254b154a0735062605254714251531081b965a853973197)) = box30343_3_gram5_run32 := by decide +kernel

private def box30343_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram5_run32.bind (run row30343Orientation.signs 7 0x821082b921b992a680a6a285a5b4))).map Grid.toRows)
private def box30343_3_gram5_run64 : Option (Grid 12) := box30343_3_gram5_run64Rows.map Grid.ofRows
private theorem box30343_3_gram5_run64_eq : (box30343_3_gram5_run32.bind (run row30343Orientation.signs 7 0x821082b921b992a680a6a285a5b4)) = box30343_3_gram5_run64 := by decide +kernel

private theorem box30343_3_gram5_run : box30343_3_gram3_right.bind (run row30343Orientation.signs 71 0x821082b921b992a680a6a285a5b485b4b2546052a08154714251a051823065a8a1b7508742b6a5868076a5b485b475b4a1b481b4b2543254b154a0735062605254714251531081b965a853973197508742b64296b295a5b495b485b475b491a4a394b1545062547164a943b8b6a865a853b7b38792a6a296a9b497b487b4a5b475b49584b174a174547175417041) = box30343_3_gram5_run64 :=
  run_from_eq row30343Orientation.signs 32 39 0x821082b921b992a680a6a285a5b485b4b2546052a08154714251a051823065a8a1b7508742b6a5868076a5b485b475b4a1b481b4b2543254b154a0735062605254714251531081b965a853973197508742b64296b295a5b495b485b475b491a4a394b1545062547164a943b8b6a865a853b7b38792a6a296a9b497b487b4a5b475b49584b174a174547175417041 box30343_3_gram5_run0_eq (run_from_eq row30343Orientation.signs 32 7 0x821082b921b992a680a6a285a5b485b4b2546052a08154714251a051823065a8a1b7508742b6a5868076a5b485b475b4a1b481b4b2543254b154a0735062605254714251531081b965a853973197 box30343_3_gram5_run32_eq (box30343_3_gram5_run64_eq))

def box30343_3_gram5 : Tree 12 := .close 71 0x821082b921b992a680a6a285a5b485b4b2546052a08154714251a051823065a8a1b7508742b6a5868076a5b485b475b4a1b481b4b2543254b154a0735062605254714251531081b965a853973197508742b64296b295a5b495b485b475b491a4a394b1545062547164a943b8b6a865a853b7b38792a6a296a9b497b487b4a5b475b49584b174a174547175417041
private theorem box30343_3_gram5_checked : box30343_3_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_3_gram5_run (by decide +kernel)

def box30343_3_gram3 : Tree 12 := .split 27 0x719354b174ba76a891a4a894ba74b174a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b487b4ba7474baa9b8ba74 1 7 (-166335539910823) box30343_3_gram4 box30343_3_gram5
private theorem box30343_3_gram3_checked : box30343_3_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_3_gram3_run box30343_3_gram3_left_eq box30343_3_gram3_right_eq box30343_3_gram4_checked box30343_3_gram5_checked

private def box30343_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram2_right.bind (run row30343Orientation.signs 13 0xb17575b471b4b1a4ba74a174b15454717451754154b775b47541))).map Grid.toRows)
private def box30343_3_gram6_run0 : Option (Grid 12) := box30343_3_gram6_run0Rows.map Grid.ofRows
private theorem box30343_3_gram6_run0_eq : (box30343_3_gram2_right.bind (run row30343Orientation.signs 13 0xb17575b471b4b1a4ba74a174b15454717451754154b775b47541)) = box30343_3_gram6_run0 := by decide +kernel

private theorem box30343_3_gram6_run : box30343_3_gram2_right.bind (run row30343Orientation.signs 13 0xb17575b471b4b1a4ba74a174b15454717451754154b775b47541) = box30343_3_gram6_run0 :=
  box30343_3_gram6_run0_eq

def box30343_3_gram6 : Tree 12 := .close 13 0xb17575b471b4b1a4ba74a174b15454717451754154b775b47541
private theorem box30343_3_gram6_checked : box30343_3_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30343_3_gram6_run (by decide +kernel)

def box30343_3_gram2 : Tree 12 := .split 0 0x0 4 7 (-69999892331680) box30343_3_gram3 box30343_3_gram6
private theorem box30343_3_gram2_checked : box30343_3_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_3_gram2_run box30343_3_gram2_left_eq box30343_3_gram2_right_eq box30343_3_gram3_checked box30343_3_gram6_checked

private theorem box30343_3_gram7_run : box30343_3_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_3_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_3_gram1_right

private def box30343_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram1_right 0 0 4 7 (-69999892331680) false).map Grid.toRows)
private def box30343_3_gram7_left : Option (Grid 12) := box30343_3_gram7_leftRows.map Grid.ofRows
private theorem box30343_3_gram7_left_eq : splitChild? row30343Orientation.signs box30343_3_gram1_right 0 0 4 7 (-69999892331680) false = box30343_3_gram7_left := by decide +kernel

private def box30343_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram1_right 0 0 4 7 (-69999892331680) true).map Grid.toRows)
private def box30343_3_gram7_right : Option (Grid 12) := box30343_3_gram7_rightRows.map Grid.ofRows
private theorem box30343_3_gram7_right_eq : splitChild? row30343Orientation.signs box30343_3_gram1_right 0 0 4 7 (-69999892331680) true = box30343_3_gram7_right := by decide +kernel

private def box30343_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram7_left.bind (run row30343Orientation.signs 26 0x74ba64a976a864a8a9b487b476a481a4a894ba74a17474ba64a964a892a6a9b4a8948794ba7474baa9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_3_gram8_run0 : Option (Grid 12) := box30343_3_gram8_run0Rows.map Grid.ofRows
private theorem box30343_3_gram8_run0_eq : (box30343_3_gram7_left.bind (run row30343Orientation.signs 26 0x74ba64a976a864a8a9b487b476a481a4a894ba74a17474ba64a964a892a6a9b4a8948794ba7474baa9b497b4ba7474baa9b8ba74)) = box30343_3_gram8_run0 := by decide +kernel

private theorem box30343_3_gram8_run : box30343_3_gram7_left.bind (run row30343Orientation.signs 26 0x74ba64a976a864a8a9b487b476a481a4a894ba74a17474ba64a964a892a6a9b4a8948794ba7474baa9b497b4ba7474baa9b8ba74) = box30343_3_gram8_run0 :=
  box30343_3_gram8_run0_eq

private def box30343_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram8_run0 0 0 1 7 (-105355928967523) false).map Grid.toRows)
private def box30343_3_gram8_left : Option (Grid 12) := box30343_3_gram8_leftRows.map Grid.ofRows
private theorem box30343_3_gram8_left_eq : splitChild? row30343Orientation.signs box30343_3_gram8_run0 0 0 1 7 (-105355928967523) false = box30343_3_gram8_left := by decide +kernel

private def box30343_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram8_run0 0 0 1 7 (-105355928967523) true).map Grid.toRows)
private def box30343_3_gram8_right : Option (Grid 12) := box30343_3_gram8_rightRows.map Grid.ofRows
private theorem box30343_3_gram8_right_eq : splitChild? row30343Orientation.signs box30343_3_gram8_run0 0 0 1 7 (-105355928967523) true = box30343_3_gram8_right := by decide +kernel

private def box30343_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram8_left.bind (run row30343Orientation.signs 32 0x7286728585b475b482b48694b25475838573827387536452534232915471425172412130321021ba82b965a85397319742b695b485b475b49184b25472543254b15454714251539742b6429672b5b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b497b487b475b4b694ba74b174a1745471))).map Grid.toRows)
private def box30343_3_gram9_run0 : Option (Grid 12) := box30343_3_gram9_run0Rows.map Grid.ofRows
private theorem box30343_3_gram9_run0_eq : (box30343_3_gram8_left.bind (run row30343Orientation.signs 32 0x7286728585b475b482b48694b25475838573827387536452534232915471425172412130321021ba82b965a85397319742b695b485b475b49184b25472543254b15454714251539742b6429672b5b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b497b487b475b4b694ba74b174a1745471)) = box30343_3_gram9_run0 := by decide +kernel

private def box30343_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram9_run0.bind (run row30343Orientation.signs 31 0x7286728585b475b482b48694b25475838573827387536452534232915471425172412130321021ba82b965a85397319742b695b485b475b49184b2547254))).map Grid.toRows)
private def box30343_3_gram9_run32 : Option (Grid 12) := box30343_3_gram9_run32Rows.map Grid.ofRows
private theorem box30343_3_gram9_run32_eq : (box30343_3_gram9_run0.bind (run row30343Orientation.signs 31 0x7286728585b475b482b48694b25475838573827387536452534232915471425172412130321021ba82b965a85397319742b695b485b475b49184b2547254)) = box30343_3_gram9_run32 := by decide +kernel

private theorem box30343_3_gram9_run : box30343_3_gram8_left.bind (run row30343Orientation.signs 63 0x7286728585b475b482b48694b25475838573827387536452534232915471425172412130321021ba82b965a85397319742b695b485b475b49184b25472543254b15454714251539742b6429672b5b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b497b487b475b4b694ba74b174a1745471) = box30343_3_gram9_run32 :=
  run_from_eq row30343Orientation.signs 32 31 0x7286728585b475b482b48694b25475838573827387536452534232915471425172412130321021ba82b965a85397319742b695b485b475b49184b25472543254b15454714251539742b6429672b5b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b497b487b475b4b694ba74b174a1745471 box30343_3_gram9_run0_eq (box30343_3_gram9_run32_eq)

def box30343_3_gram9 : Tree 12 := .close 63 0x7286728585b475b482b48694b25475838573827387536452534232915471425172412130321021ba82b965a85397319742b695b485b475b49184b25472543254b15454714251539742b6429672b5b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b497b487b475b4b694ba74b174a1745471
private theorem box30343_3_gram9_checked : box30343_3_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram9_run (by decide +kernel)

private def box30343_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram8_right.bind (run row30343Orientation.signs 5 0x918481b481a4a1745471))).map Grid.toRows)
private def box30343_3_gram10_run0 : Option (Grid 12) := box30343_3_gram10_run0Rows.map Grid.ofRows
private theorem box30343_3_gram10_run0_eq : (box30343_3_gram8_right.bind (run row30343Orientation.signs 5 0x918481b481a4a1745471)) = box30343_3_gram10_run0 := by decide +kernel

private theorem box30343_3_gram10_run : box30343_3_gram8_right.bind (run row30343Orientation.signs 5 0x918481b481a4a1745471) = box30343_3_gram10_run0 :=
  box30343_3_gram10_run0_eq

private def box30343_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram10_run0 0 0 4 7 (-88032546486594) false).map Grid.toRows)
private def box30343_3_gram10_left : Option (Grid 12) := box30343_3_gram10_leftRows.map Grid.ofRows
private theorem box30343_3_gram10_left_eq : splitChild? row30343Orientation.signs box30343_3_gram10_run0 0 0 4 7 (-88032546486594) false = box30343_3_gram10_left := by decide +kernel

private def box30343_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram10_run0 0 0 4 7 (-88032546486594) true).map Grid.toRows)
private def box30343_3_gram10_right : Option (Grid 12) := box30343_3_gram10_rightRows.map Grid.ofRows
private theorem box30343_3_gram10_right_eq : splitChild? row30343Orientation.signs box30343_3_gram10_run0 0 0 4 7 (-88032546486594) true = box30343_3_gram10_right := by decide +kernel

private def box30343_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram10_left.bind (run row30343Orientation.signs 26 0x907697b4607470647093904390626052709190415041403174ba64b993b843b8b6a876a865a83197b387a8b497b487b4a5b4ba74))).map Grid.toRows)
private def box30343_3_gram11_run0 : Option (Grid 12) := box30343_3_gram11_run0Rows.map Grid.ofRows
private theorem box30343_3_gram11_run0_eq : (box30343_3_gram10_left.bind (run row30343Orientation.signs 26 0x907697b4607470647093904390626052709190415041403174ba64b993b843b8b6a876a865a83197b387a8b497b487b4a5b4ba74)) = box30343_3_gram11_run0 := by decide +kernel

private theorem box30343_3_gram11_run : box30343_3_gram10_left.bind (run row30343Orientation.signs 26 0x907697b4607470647093904390626052709190415041403174ba64b993b843b8b6a876a865a83197b387a8b497b487b4a5b4ba74) = box30343_3_gram11_run0 :=
  box30343_3_gram11_run0_eq

def box30343_3_gram11 : Tree 12 := .close 26 0x907697b4607470647093904390626052709190415041403174ba64b993b843b8b6a876a865a83197b387a8b497b487b4a5b4ba74
private theorem box30343_3_gram11_checked : box30343_3_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram11_run (by decide +kernel)

private def box30343_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram10_right.bind (run row30343Orientation.signs 20 0x706470939062605290415041403164b993b843b8b6a876a865a83197b38797b487b4a5b4ba745471))).map Grid.toRows)
private def box30343_3_gram12_run0 : Option (Grid 12) := box30343_3_gram12_run0Rows.map Grid.ofRows
private theorem box30343_3_gram12_run0_eq : (box30343_3_gram10_right.bind (run row30343Orientation.signs 20 0x706470939062605290415041403164b993b843b8b6a876a865a83197b38797b487b4a5b4ba745471)) = box30343_3_gram12_run0 := by decide +kernel

private theorem box30343_3_gram12_run : box30343_3_gram10_right.bind (run row30343Orientation.signs 20 0x706470939062605290415041403164b993b843b8b6a876a865a83197b38797b487b4a5b4ba745471) = box30343_3_gram12_run0 :=
  box30343_3_gram12_run0_eq

def box30343_3_gram12 : Tree 12 := .close 20 0x706470939062605290415041403164b993b843b8b6a876a865a83197b38797b487b4a5b4ba745471
private theorem box30343_3_gram12_checked : box30343_3_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30343_3_gram12_run (by decide +kernel)

def box30343_3_gram10 : Tree 12 := .split 5 0x918481b481a4a1745471 4 7 (-88032546486594) box30343_3_gram11 box30343_3_gram12
private theorem box30343_3_gram10_checked : box30343_3_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box30343_3_gram10_run box30343_3_gram10_left_eq box30343_3_gram10_right_eq box30343_3_gram11_checked box30343_3_gram12_checked

def box30343_3_gram8 : Tree 12 := .split 26 0x74ba64a976a864a8a9b487b476a481a4a894ba74a17474ba64a964a892a6a9b4a8948794ba7474baa9b497b4ba7474baa9b8ba74 1 7 (-105355928967523) box30343_3_gram9 box30343_3_gram10
private theorem box30343_3_gram8_checked : box30343_3_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box30343_3_gram8_run box30343_3_gram8_left_eq box30343_3_gram8_right_eq box30343_3_gram9_checked box30343_3_gram10_checked

private def box30343_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram7_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b49584547175b48073547153b7b38787b475b48794ba74))).map Grid.toRows)
private def box30343_3_gram13_run0 : Option (Grid 12) := box30343_3_gram13_run0Rows.map Grid.ofRows
private theorem box30343_3_gram13_run0_eq : (box30343_3_gram7_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b49584547175b48073547153b7b38787b475b48794ba74)) = box30343_3_gram13_run0 := by decide +kernel

private theorem box30343_3_gram13_run : box30343_3_gram7_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b49584547175b48073547153b7b38787b475b48794ba74) = box30343_3_gram13_run0 :=
  box30343_3_gram13_run0_eq

private def box30343_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram13_run0 0 0 1 7 (-105355928967523) false).map Grid.toRows)
private def box30343_3_gram13_left : Option (Grid 12) := box30343_3_gram13_leftRows.map Grid.ofRows
private theorem box30343_3_gram13_left_eq : splitChild? row30343Orientation.signs box30343_3_gram13_run0 0 0 1 7 (-105355928967523) false = box30343_3_gram13_left := by decide +kernel

private def box30343_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram13_run0 0 0 1 7 (-105355928967523) true).map Grid.toRows)
private def box30343_3_gram13_right : Option (Grid 12) := box30343_3_gram13_rightRows.map Grid.ofRows
private theorem box30343_3_gram13_right_eq : splitChild? row30343Orientation.signs box30343_3_gram13_run0 0 0 1 7 (-105355928967523) true = box30343_3_gram13_right := by decide +kernel

private def box30343_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram13_left.bind (run row30343Orientation.signs 32 0x3251321021ba539731975387a29692b5b295a9b497b487b495b485b475b4a1b491b471b4ba74b174b154a97154717451754175b491b471b4b174a174b154547174517541))).map Grid.toRows)
private def box30343_3_gram14_run0 : Option (Grid 12) := box30343_3_gram14_run0Rows.map Grid.ofRows
private theorem box30343_3_gram14_run0_eq : (box30343_3_gram13_left.bind (run row30343Orientation.signs 32 0x3251321021ba539731975387a29692b5b295a9b497b487b495b485b475b4a1b491b471b4ba74b174b154a97154717451754175b491b471b4b174a174b154547174517541)) = box30343_3_gram14_run0 := by decide +kernel

private def box30343_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram14_run0.bind (run row30343Orientation.signs 2 0x32513210))).map Grid.toRows)
private def box30343_3_gram14_run32 : Option (Grid 12) := box30343_3_gram14_run32Rows.map Grid.ofRows
private theorem box30343_3_gram14_run32_eq : (box30343_3_gram14_run0.bind (run row30343Orientation.signs 2 0x32513210)) = box30343_3_gram14_run32 := by decide +kernel

private theorem box30343_3_gram14_run : box30343_3_gram13_left.bind (run row30343Orientation.signs 34 0x3251321021ba539731975387a29692b5b295a9b497b487b495b485b475b4a1b491b471b4ba74b174b154a97154717451754175b491b471b4b174a174b154547174517541) = box30343_3_gram14_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0x3251321021ba539731975387a29692b5b295a9b497b487b495b485b475b4a1b491b471b4ba74b174b154a97154717451754175b491b471b4b174a174b154547174517541 box30343_3_gram14_run0_eq (box30343_3_gram14_run32_eq)

def box30343_3_gram14 : Tree 12 := .close 34 0x3251321021ba539731975387a29692b5b295a9b497b487b495b485b475b4a1b491b471b4ba74b174b154a97154717451754175b491b471b4b174a174b154547174517541
private theorem box30343_3_gram14_checked : box30343_3_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram14_run (by decide +kernel)

private def box30343_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram13_right.bind (run row30343Orientation.signs 32 0x40b6b086b085608540855084805485738073875360524081b051705153105086807360527051504165a853973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b174b1545471))).map Grid.toRows)
private def box30343_3_gram15_run0 : Option (Grid 12) := box30343_3_gram15_run0Rows.map Grid.ofRows
private theorem box30343_3_gram15_run0_eq : (box30343_3_gram13_right.bind (run row30343Orientation.signs 32 0x40b6b086b085608540855084805485738073875360524081b051705153105086807360527051504165a853973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b174b1545471)) = box30343_3_gram15_run0 := by decide +kernel

private def box30343_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram15_run0.bind (run row30343Orientation.signs 8 0x40b6b086b08560854085508480548573))).map Grid.toRows)
private def box30343_3_gram15_run32 : Option (Grid 12) := box30343_3_gram15_run32Rows.map Grid.ofRows
private theorem box30343_3_gram15_run32_eq : (box30343_3_gram15_run0.bind (run row30343Orientation.signs 8 0x40b6b086b08560854085508480548573)) = box30343_3_gram15_run32 := by decide +kernel

private theorem box30343_3_gram15_run : box30343_3_gram13_right.bind (run row30343Orientation.signs 40 0x40b6b086b085608540855084805485738073875360524081b051705153105086807360527051504165a853973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b174b1545471) = box30343_3_gram15_run32 :=
  run_from_eq row30343Orientation.signs 32 8 0x40b6b086b085608540855084805485738073875360524081b051705153105086807360527051504165a853973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b174b1545471 box30343_3_gram15_run0_eq (box30343_3_gram15_run32_eq)

def box30343_3_gram15 : Tree 12 := .close 40 0x40b6b086b085608540855084805485738073875360524081b051705153105086807360527051504165a853973197a5b495b485b475b491844081547175b481b4b154547181b975b491b4b174b1545471
private theorem box30343_3_gram15_checked : box30343_3_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box30343_3_gram15_run (by decide +kernel)

def box30343_3_gram13 : Tree 12 := .split 18 0x75b4547175b4547175b4547175b49584547175b48073547153b7b38787b475b48794ba74 1 7 (-105355928967523) box30343_3_gram14 box30343_3_gram15
private theorem box30343_3_gram13_checked : box30343_3_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box30343_3_gram13_run box30343_3_gram13_left_eq box30343_3_gram13_right_eq box30343_3_gram14_checked box30343_3_gram15_checked

def box30343_3_gram7 : Tree 12 := .split 0 0x0 4 7 (-69999892331680) box30343_3_gram8 box30343_3_gram13
private theorem box30343_3_gram7_checked : box30343_3_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_3_gram7_run box30343_3_gram7_left_eq box30343_3_gram7_right_eq box30343_3_gram8_checked box30343_3_gram13_checked

def box30343_3_gram1 : Tree 12 := .split 0 0x0 1 7 (-136142077273250) box30343_3_gram2 box30343_3_gram7
theorem box30343_3_gram1_checked : box30343_3_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_3_gram1_run box30343_3_gram1_left_eq box30343_3_gram1_right_eq box30343_3_gram2_checked box30343_3_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
