module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35034 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35034_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35034Pattern row35034Cuts (199805979788291, 200235844854287)))).map Grid.toRows)
private def box35034_13_start : Option (Grid 11) := box35034_13_startRows.map Grid.ofRows
private theorem box35034_13_start_eq : (some (angleStart row35034Pattern row35034Cuts (199805979788291, 200235844854287))) = box35034_13_start := by decide +kernel

private def box35034_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_start.bind (run row35034Orientation.signs 7 0x3210a4815021a152439021509140))).map Grid.toRows)
private def box35034_13_gram0_run0 : Option (Grid 11) := box35034_13_gram0_run0Rows.map Grid.ofRows
private theorem box35034_13_gram0_run0_eq : (box35034_13_start.bind (run row35034Orientation.signs 7 0x3210a4815021a152439021509140)) = box35034_13_gram0_run0 := by decide +kernel

private theorem box35034_13_gram0_run : box35034_13_start.bind (run row35034Orientation.signs 7 0x3210a4815021a152439021509140) = box35034_13_gram0_run0 :=
  box35034_13_gram0_run0_eq

private def box35034_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram0_run0 0 0 1 7 (-101213395657589) false).map Grid.toRows)
private def box35034_13_gram0_left : Option (Grid 11) := box35034_13_gram0_leftRows.map Grid.ofRows
private theorem box35034_13_gram0_left_eq : splitChild? row35034Orientation.signs box35034_13_gram0_run0 0 0 1 7 (-101213395657589) false = box35034_13_gram0_left := by decide +kernel

private def box35034_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram0_run0 0 0 1 7 (-101213395657589) true).map Grid.toRows)
private def box35034_13_gram0_right : Option (Grid 11) := box35034_13_gram0_rightRows.map Grid.ofRows
private theorem box35034_13_gram0_right_eq : splitChild? row35034Orientation.signs box35034_13_gram0_run0 0 0 1 7 (-101213395657589) true = box35034_13_gram0_right := by decide +kernel

private def box35034_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram0_left.bind (run row35034Orientation.signs 3 0x9174a7818271))).map Grid.toRows)
private def box35034_13_gram1_run0 : Option (Grid 11) := box35034_13_gram1_run0Rows.map Grid.ofRows
private theorem box35034_13_gram1_run0_eq : (box35034_13_gram0_left.bind (run row35034Orientation.signs 3 0x9174a7818271)) = box35034_13_gram1_run0 := by decide +kernel

private theorem box35034_13_gram1_run : box35034_13_gram0_left.bind (run row35034Orientation.signs 3 0x9174a7818271) = box35034_13_gram1_run0 :=
  box35034_13_gram1_run0_eq

private def box35034_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram1_run0 0 0 3 7 (83391465329545) false).map Grid.toRows)
private def box35034_13_gram1_left : Option (Grid 11) := box35034_13_gram1_leftRows.map Grid.ofRows
private theorem box35034_13_gram1_left_eq : splitChild? row35034Orientation.signs box35034_13_gram1_run0 0 0 3 7 (83391465329545) false = box35034_13_gram1_left := by decide +kernel

private def box35034_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram1_run0 0 0 3 7 (83391465329545) true).map Grid.toRows)
private def box35034_13_gram1_right : Option (Grid 11) := box35034_13_gram1_rightRows.map Grid.ofRows
private theorem box35034_13_gram1_right_eq : splitChild? row35034Orientation.signs box35034_13_gram1_run0 0 0 3 7 (83391465329545) true = box35034_13_gram1_right := by decide +kernel

private theorem box35034_13_gram2_run : box35034_13_gram1_left.bind (run row35034Orientation.signs 0 0x0) = box35034_13_gram1_left :=
  run_from_zero row35034Orientation.signs 0 box35034_13_gram1_left

private def box35034_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram1_left 0 0 1 7 (-150724620255938) false).map Grid.toRows)
private def box35034_13_gram2_left : Option (Grid 11) := box35034_13_gram2_leftRows.map Grid.ofRows
private theorem box35034_13_gram2_left_eq : splitChild? row35034Orientation.signs box35034_13_gram1_left 0 0 1 7 (-150724620255938) false = box35034_13_gram2_left := by decide +kernel

private def box35034_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram1_left 0 0 1 7 (-150724620255938) true).map Grid.toRows)
private def box35034_13_gram2_right : Option (Grid 11) := box35034_13_gram2_rightRows.map Grid.ofRows
private theorem box35034_13_gram2_right_eq : splitChild? row35034Orientation.signs box35034_13_gram1_left 0 0 1 7 (-150724620255938) true = box35034_13_gram2_right := by decide +kernel

private def box35034_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram2_left.bind (run row35034Orientation.signs 8 0x5021974021303210213032102130321021303210a45195412130a175a7815471827132717041))).map Grid.toRows)
private def box35034_13_gram3_run0 : Option (Grid 11) := box35034_13_gram3_run0Rows.map Grid.ofRows
private theorem box35034_13_gram3_run0_eq : (box35034_13_gram2_left.bind (run row35034Orientation.signs 8 0x5021974021303210213032102130321021303210a45195412130a175a7815471827132717041)) = box35034_13_gram3_run0 := by decide +kernel

private def box35034_13_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram3_run0.bind (run row35034Orientation.signs 8 0x5021974021303210213032102130321021303210a451))).map Grid.toRows)
private def box35034_13_gram3_run8 : Option (Grid 11) := box35034_13_gram3_run8Rows.map Grid.ofRows
private theorem box35034_13_gram3_run8_eq : (box35034_13_gram3_run0.bind (run row35034Orientation.signs 8 0x5021974021303210213032102130321021303210a451)) = box35034_13_gram3_run8 := by decide +kernel

private def box35034_13_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram3_run8.bind (run row35034Orientation.signs 3 0x502197402130))).map Grid.toRows)
private def box35034_13_gram3_run16 : Option (Grid 11) := box35034_13_gram3_run16Rows.map Grid.ofRows
private theorem box35034_13_gram3_run16_eq : (box35034_13_gram3_run8.bind (run row35034Orientation.signs 3 0x502197402130)) = box35034_13_gram3_run16 := by decide +kernel

private theorem box35034_13_gram3_run : box35034_13_gram2_left.bind (run row35034Orientation.signs 19 0x5021974021303210213032102130321021303210a45195412130a175a7815471827132717041) = box35034_13_gram3_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0x5021974021303210213032102130321021303210a45195412130a175a7815471827132717041 box35034_13_gram3_run0_eq (run_from_eq row35034Orientation.signs 8 3 0x5021974021303210213032102130321021303210a451 box35034_13_gram3_run8_eq (box35034_13_gram3_run16_eq))

private def box35034_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram3_run16 0 0 3 7 (39640362608947) false).map Grid.toRows)
private def box35034_13_gram3_left : Option (Grid 11) := box35034_13_gram3_leftRows.map Grid.ofRows
private theorem box35034_13_gram3_left_eq : splitChild? row35034Orientation.signs box35034_13_gram3_run16 0 0 3 7 (39640362608947) false = box35034_13_gram3_left := by decide +kernel

private def box35034_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram3_run16 0 0 3 7 (39640362608947) true).map Grid.toRows)
private def box35034_13_gram3_right : Option (Grid 11) := box35034_13_gram3_rightRows.map Grid.ofRows
private theorem box35034_13_gram3_right_eq : splitChild? row35034Orientation.signs box35034_13_gram3_run16 0 0 3 7 (39640362608947) true = box35034_13_gram3_right := by decide +kernel

private def box35034_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram3_left.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a7519740a175917452739073a281a75153219740a1759273527391739073a7517031))).map Grid.toRows)
private def box35034_13_gram4_run0 : Option (Grid 11) := box35034_13_gram4_run0Rows.map Grid.ofRows
private theorem box35034_13_gram4_run0_eq : (box35034_13_gram3_left.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a7519740a175917452739073a281a75153219740a1759273527391739073a7517031)) = box35034_13_gram4_run0 := by decide +kernel

private def box35034_13_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram4_run0.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a7519740a175917452739073a281a7515321))).map Grid.toRows)
private def box35034_13_gram4_run8 : Option (Grid 11) := box35034_13_gram4_run8Rows.map Grid.ofRows
private theorem box35034_13_gram4_run8_eq : (box35034_13_gram4_run0.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a7519740a175917452739073a281a7515321)) = box35034_13_gram4_run8 := by decide +kernel

private def box35034_13_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram4_run8.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a751))).map Grid.toRows)
private def box35034_13_gram4_run16 : Option (Grid 11) := box35034_13_gram4_run16Rows.map Grid.ofRows
private theorem box35034_13_gram4_run16_eq : (box35034_13_gram4_run8.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a751)) = box35034_13_gram4_run16 := by decide +kernel

private def box35034_13_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram4_run16.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a17591747193))).map Grid.toRows)
private def box35034_13_gram4_run24 : Option (Grid 11) := box35034_13_gram4_run24Rows.map Grid.ofRows
private theorem box35034_13_gram4_run24_eq : (box35034_13_gram4_run16.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a17591747193)) = box35034_13_gram4_run24 := by decide +kernel

private def box35034_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram4_run24.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a17571935273907392536352))).map Grid.toRows)
private def box35034_13_gram4_run32 : Option (Grid 11) := box35034_13_gram4_run32Rows.map Grid.ofRows
private theorem box35034_13_gram4_run32_eq : (box35034_13_gram4_run24.bind (run row35034Orientation.signs 8 0xa296a175a75142514051a9219740a17571935273907392536352)) = box35034_13_gram4_run32 := by decide +kernel

private def box35034_13_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram4_run32.bind (run row35034Orientation.signs 5 0xa296a175a75142514051))).map Grid.toRows)
private def box35034_13_gram4_run40 : Option (Grid 11) := box35034_13_gram4_run40Rows.map Grid.ofRows
private theorem box35034_13_gram4_run40_eq : (box35034_13_gram4_run32.bind (run row35034Orientation.signs 5 0xa296a175a75142514051)) = box35034_13_gram4_run40 := by decide +kernel

private theorem box35034_13_gram4_run : box35034_13_gram3_left.bind (run row35034Orientation.signs 45 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a7519740a175917452739073a281a75153219740a1759273527391739073a7517031) = box35034_13_gram4_run40 :=
  run_from_eq row35034Orientation.signs 8 37 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a7519740a175917452739073a281a75153219740a1759273527391739073a7517031 box35034_13_gram4_run0_eq (run_from_eq row35034Orientation.signs 8 29 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a7519740a175917452739073a281a7515321 box35034_13_gram4_run8_eq (run_from_eq row35034Orientation.signs 8 21 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a751 box35034_13_gram4_run16_eq (run_from_eq row35034Orientation.signs 8 13 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a17591747193 box35034_13_gram4_run24_eq (run_from_eq row35034Orientation.signs 8 5 0xa296a175a75142514051a9219740a17571935273907392536352 box35034_13_gram4_run32_eq (box35034_13_gram4_run40_eq)))))

private def box35034_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram4_run40 0 0 1 7 (-174007589348293) false).map Grid.toRows)
private def box35034_13_gram4_left : Option (Grid 11) := box35034_13_gram4_leftRows.map Grid.ofRows
private theorem box35034_13_gram4_left_eq : splitChild? row35034Orientation.signs box35034_13_gram4_run40 0 0 1 7 (-174007589348293) false = box35034_13_gram4_left := by decide +kernel

private def box35034_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram4_run40 0 0 1 7 (-174007589348293) true).map Grid.toRows)
private def box35034_13_gram4_right : Option (Grid 11) := box35034_13_gram4_rightRows.map Grid.ofRows
private theorem box35034_13_gram4_right_eq : splitChild? row35034Orientation.signs box35034_13_gram4_run40 0 0 1 7 (-174007589348293) true = box35034_13_gram4_right := by decide +kernel

private def box35034_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram4_left.bind (run row35034Orientation.signs 8 0xa094a0839073a452a352a0528032a28142815471827170317321))).map Grid.toRows)
private def box35034_13_gram5_run0 : Option (Grid 11) := box35034_13_gram5_run0Rows.map Grid.ofRows
private theorem box35034_13_gram5_run0_eq : (box35034_13_gram4_left.bind (run row35034Orientation.signs 8 0xa094a0839073a452a352a0528032a28142815471827170317321)) = box35034_13_gram5_run0 := by decide +kernel

private def box35034_13_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram5_run0.bind (run row35034Orientation.signs 5 0xa094a0839073a452a352))).map Grid.toRows)
private def box35034_13_gram5_run8 : Option (Grid 11) := box35034_13_gram5_run8Rows.map Grid.ofRows
private theorem box35034_13_gram5_run8_eq : (box35034_13_gram5_run0.bind (run row35034Orientation.signs 5 0xa094a0839073a452a352)) = box35034_13_gram5_run8 := by decide +kernel

private theorem box35034_13_gram5_run : box35034_13_gram4_left.bind (run row35034Orientation.signs 13 0xa094a0839073a452a352a0528032a28142815471827170317321) = box35034_13_gram5_run8 :=
  run_from_eq row35034Orientation.signs 8 5 0xa094a0839073a452a352a0528032a28142815471827170317321 box35034_13_gram5_run0_eq (box35034_13_gram5_run8_eq)

def box35034_13_gram5 : Tree 11 := .close 13 0xa094a0839073a452a352a0528032a28142815471827170317321
private theorem box35034_13_gram5_checked : box35034_13_gram5.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram5_run (by decide +kernel)

private def box35034_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram4_right.bind (run row35034Orientation.signs 8 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253769292a1a971a751405197409540a296a1759073507392a15471a7517031a921))).map Grid.toRows)
private def box35034_13_gram6_run0 : Option (Grid 11) := box35034_13_gram6_run0Rows.map Grid.ofRows
private theorem box35034_13_gram6_run0_eq : (box35034_13_gram4_right.bind (run row35034Orientation.signs 8 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253769292a1a971a751405197409540a296a1759073507392a15471a7517031a921)) = box35034_13_gram6_run0 := by decide +kernel

private def box35034_13_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram6_run0.bind (run row35034Orientation.signs 8 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253769292a1a971a751405197409540a296))).map Grid.toRows)
private def box35034_13_gram6_run8 : Option (Grid 11) := box35034_13_gram6_run8Rows.map Grid.ofRows
private theorem box35034_13_gram6_run8_eq : (box35034_13_gram6_run0.bind (run row35034Orientation.signs 8 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253769292a1a971a751405197409540a296)) = box35034_13_gram6_run8 := by decide +kernel

private def box35034_13_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram6_run8.bind (run row35034Orientation.signs 8 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253))).map Grid.toRows)
private def box35034_13_gram6_run16 : Option (Grid 11) := box35034_13_gram6_run16Rows.map Grid.ofRows
private theorem box35034_13_gram6_run16_eq : (box35034_13_gram6_run8.bind (run row35034Orientation.signs 8 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253)) = box35034_13_gram6_run16 := by decide +kernel

private def box35034_13_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram6_run16.bind (run row35034Orientation.signs 8 0x52a995a692a6a2965296927692a56573765365a2))).map Grid.toRows)
private def box35034_13_gram6_run24 : Option (Grid 11) := box35034_13_gram6_run24Rows.map Grid.ofRows
private theorem box35034_13_gram6_run24_eq : (box35034_13_gram6_run16.bind (run row35034Orientation.signs 8 0x52a995a692a6a2965296927692a56573765365a2)) = box35034_13_gram6_run24 := by decide +kernel

private def box35034_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram6_run24.bind (run row35034Orientation.signs 2 0x52a995a6))).map Grid.toRows)
private def box35034_13_gram6_run32 : Option (Grid 11) := box35034_13_gram6_run32Rows.map Grid.ofRows
private theorem box35034_13_gram6_run32_eq : (box35034_13_gram6_run24.bind (run row35034Orientation.signs 2 0x52a995a6)) = box35034_13_gram6_run32 := by decide +kernel

private theorem box35034_13_gram6_run : box35034_13_gram4_right.bind (run row35034Orientation.signs 34 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253769292a1a971a751405197409540a296a1759073507392a15471a7517031a921) = box35034_13_gram6_run32 :=
  run_from_eq row35034Orientation.signs 8 26 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253769292a1a971a751405197409540a296a1759073507392a15471a7517031a921 box35034_13_gram6_run0_eq (run_from_eq row35034Orientation.signs 8 18 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253769292a1a971a751405197409540a296 box35034_13_gram6_run8_eq (run_from_eq row35034Orientation.signs 8 10 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253 box35034_13_gram6_run16_eq (run_from_eq row35034Orientation.signs 8 2 0x52a995a692a6a2965296927692a56573765365a2 box35034_13_gram6_run24_eq (box35034_13_gram6_run32_eq))))

def box35034_13_gram6 : Tree 11 := .close 34 0x52a995a692a6a2965296927692a56573765365a27692a95295406397a29692a590739253769292a1a971a751405197409540a296a1759073507392a15471a7517031a921
private theorem box35034_13_gram6_checked : box35034_13_gram6.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram6_run (by decide +kernel)

def box35034_13_gram4 : Tree 11 := .split 45 0xa296a175a75142514051a9219740a1757193527390739253635292a15471a75170315321a1759174719395735273a75153219740a1759073a7519740a175917452739073a281a75153219740a1759273527391739073a7517031 1 7 (-174007589348293) box35034_13_gram5 box35034_13_gram6
private theorem box35034_13_gram4_checked : box35034_13_gram4.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram4_run box35034_13_gram4_left_eq box35034_13_gram4_right_eq box35034_13_gram5_checked box35034_13_gram6_checked

private def box35034_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box35034_13_gram7_run0 : Option (Grid 11) := box35034_13_gram7_run0Rows.map Grid.ofRows
private theorem box35034_13_gram7_run0_eq : (box35034_13_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271)) = box35034_13_gram7_run0 := by decide +kernel

private theorem box35034_13_gram7_run : box35034_13_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271) = box35034_13_gram7_run0 :=
  box35034_13_gram7_run0_eq

def box35034_13_gram7 : Tree 11 := .close 3 0x321021733271
private theorem box35034_13_gram7_checked : box35034_13_gram7.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram7_run (by decide +kernel)

def box35034_13_gram3 : Tree 11 := .split 19 0x5021974021303210213032102130321021303210a45195412130a175a7815471827132717041 3 7 (39640362608947) box35034_13_gram4 box35034_13_gram7
private theorem box35034_13_gram3_checked : box35034_13_gram3.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram3_run box35034_13_gram3_left_eq box35034_13_gram3_right_eq box35034_13_gram4_checked box35034_13_gram7_checked

private def box35034_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram2_right.bind (run row35034Orientation.signs 4 0xa175957454719741))).map Grid.toRows)
private def box35034_13_gram8_run0 : Option (Grid 11) := box35034_13_gram8_run0Rows.map Grid.ofRows
private theorem box35034_13_gram8_run0_eq : (box35034_13_gram2_right.bind (run row35034Orientation.signs 4 0xa175957454719741)) = box35034_13_gram8_run0 := by decide +kernel

private theorem box35034_13_gram8_run : box35034_13_gram2_right.bind (run row35034Orientation.signs 4 0xa175957454719741) = box35034_13_gram8_run0 :=
  box35034_13_gram8_run0_eq

private def box35034_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram8_run0 0 0 3 7 (42791205895217) false).map Grid.toRows)
private def box35034_13_gram8_left : Option (Grid 11) := box35034_13_gram8_leftRows.map Grid.ofRows
private theorem box35034_13_gram8_left_eq : splitChild? row35034Orientation.signs box35034_13_gram8_run0 0 0 3 7 (42791205895217) false = box35034_13_gram8_left := by decide +kernel

private def box35034_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram8_run0 0 0 3 7 (42791205895217) true).map Grid.toRows)
private def box35034_13_gram8_right : Option (Grid 11) := box35034_13_gram8_rightRows.map Grid.ofRows
private theorem box35034_13_gram8_right_eq : splitChild? row35034Orientation.signs box35034_13_gram8_run0 0 0 3 7 (42791205895217) true = box35034_13_gram8_right := by decide +kernel

private theorem box35034_13_gram9_run : box35034_13_gram8_left.bind (run row35034Orientation.signs 0 0x0) = box35034_13_gram8_left :=
  run_from_zero row35034Orientation.signs 0 box35034_13_gram8_left

private def box35034_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram8_left 0 0 1 7 (-125969007956764) false).map Grid.toRows)
private def box35034_13_gram9_left : Option (Grid 11) := box35034_13_gram9_leftRows.map Grid.ofRows
private theorem box35034_13_gram9_left_eq : splitChild? row35034Orientation.signs box35034_13_gram8_left 0 0 1 7 (-125969007956764) false = box35034_13_gram9_left := by decide +kernel

private def box35034_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram8_left 0 0 1 7 (-125969007956764) true).map Grid.toRows)
private def box35034_13_gram9_right : Option (Grid 11) := box35034_13_gram9_rightRows.map Grid.ofRows
private theorem box35034_13_gram9_right_eq : splitChild? row35034Orientation.signs box35034_13_gram8_left 0 0 1 7 (-125969007956764) true = box35034_13_gram9_right := by decide +kernel

private def box35034_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram9_left.bind (run row35034Orientation.signs 5 0xa4754375a175a7815471))).map Grid.toRows)
private def box35034_13_gram10_run0 : Option (Grid 11) := box35034_13_gram10_run0Rows.map Grid.ofRows
private theorem box35034_13_gram10_run0_eq : (box35034_13_gram9_left.bind (run row35034Orientation.signs 5 0xa4754375a175a7815471)) = box35034_13_gram10_run0 := by decide +kernel

private theorem box35034_13_gram10_run : box35034_13_gram9_left.bind (run row35034Orientation.signs 5 0xa4754375a175a7815471) = box35034_13_gram10_run0 :=
  box35034_13_gram10_run0_eq

private def box35034_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram10_run0 0 0 3 7 (22491076178053) false).map Grid.toRows)
private def box35034_13_gram10_left : Option (Grid 11) := box35034_13_gram10_leftRows.map Grid.ofRows
private theorem box35034_13_gram10_left_eq : splitChild? row35034Orientation.signs box35034_13_gram10_run0 0 0 3 7 (22491076178053) false = box35034_13_gram10_left := by decide +kernel

private def box35034_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram10_run0 0 0 3 7 (22491076178053) true).map Grid.toRows)
private def box35034_13_gram10_right : Option (Grid 11) := box35034_13_gram10_rightRows.map Grid.ofRows
private theorem box35034_13_gram10_right_eq : splitChild? row35034Orientation.signs box35034_13_gram10_run0 0 0 3 7 (22491076178053) true = box35034_13_gram10_right := by decide +kernel

private def box35034_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram10_left.bind (run row35034Orientation.signs 7 0x9740907340313270974043717031))).map Grid.toRows)
private def box35034_13_gram11_run0 : Option (Grid 11) := box35034_13_gram11_run0Rows.map Grid.ofRows
private theorem box35034_13_gram11_run0_eq : (box35034_13_gram10_left.bind (run row35034Orientation.signs 7 0x9740907340313270974043717031)) = box35034_13_gram11_run0 := by decide +kernel

private theorem box35034_13_gram11_run : box35034_13_gram10_left.bind (run row35034Orientation.signs 7 0x9740907340313270974043717031) = box35034_13_gram11_run0 :=
  box35034_13_gram11_run0_eq

private def box35034_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram11_run0 0 0 1 7 (-138346814106351) false).map Grid.toRows)
private def box35034_13_gram11_left : Option (Grid 11) := box35034_13_gram11_leftRows.map Grid.ofRows
private theorem box35034_13_gram11_left_eq : splitChild? row35034Orientation.signs box35034_13_gram11_run0 0 0 1 7 (-138346814106351) false = box35034_13_gram11_left := by decide +kernel

private def box35034_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram11_run0 0 0 1 7 (-138346814106351) true).map Grid.toRows)
private def box35034_13_gram11_right : Option (Grid 11) := box35034_13_gram11_rightRows.map Grid.ofRows
private theorem box35034_13_gram11_right_eq : splitChild? row35034Orientation.signs box35034_13_gram11_run0 0 0 1 7 (-138346814106351) true = box35034_13_gram11_right := by decide +kernel

private def box35034_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram11_left.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a751425153414031927032709740a17552739173907380735073a781547153714371a7517031))).map Grid.toRows)
private def box35034_13_gram12_run0 : Option (Grid 11) := box35034_13_gram12_run0Rows.map Grid.ofRows
private theorem box35034_13_gram12_run0_eq : (box35034_13_gram11_left.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a751425153414031927032709740a17552739173907380735073a781547153714371a7517031)) = box35034_13_gram12_run0 := by decide +kernel

private def box35034_13_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram12_run0.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a751425153414031927032709740a175527391739073))).map Grid.toRows)
private def box35034_13_gram12_run8 : Option (Grid 11) := box35034_13_gram12_run8Rows.map Grid.ofRows
private theorem box35034_13_gram12_run8_eq : (box35034_13_gram12_run0.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a751425153414031927032709740a175527391739073)) = box35034_13_gram12_run8 := by decide +kernel

private def box35034_13_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram12_run8.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a75142515341))).map Grid.toRows)
private def box35034_13_gram12_run16 : Option (Grid 11) := box35034_13_gram12_run16Rows.map Grid.ofRows
private theorem box35034_13_gram12_run16_eq : (box35034_13_gram12_run8.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a75142515341)) = box35034_13_gram12_run16 := by decide +kernel

private def box35034_13_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram12_run16.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a0845273917321739073))).map Grid.toRows)
private def box35034_13_gram12_run24 : Option (Grid 11) := box35034_13_gram12_run24Rows.map Grid.ofRows
private theorem box35034_13_gram12_run24_eq : (box35034_13_gram12_run16.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a0845273917321739073)) = box35034_13_gram12_run24 := by decide +kernel

private def box35034_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram12_run24.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540))).map Grid.toRows)
private def box35034_13_gram12_run32 : Option (Grid 11) := box35034_13_gram12_run32Rows.map Grid.ofRows
private theorem box35034_13_gram12_run32_eq : (box35034_13_gram12_run24.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540)) = box35034_13_gram12_run32 := by decide +kernel

private def box35034_13_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram12_run32.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a1))).map Grid.toRows)
private def box35034_13_gram12_run40 : Option (Grid 11) := box35034_13_gram12_run40Rows.map Grid.ofRows
private theorem box35034_13_gram12_run40_eq : (box35034_13_gram12_run32.bind (run row35034Orientation.signs 8 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a1)) = box35034_13_gram12_run40 := by decide +kernel

private def box35034_13_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram12_run40.bind (run row35034Orientation.signs 5 0x52a995a692a6a29692a5))).map Grid.toRows)
private def box35034_13_gram12_run48 : Option (Grid 11) := box35034_13_gram12_run48Rows.map Grid.ofRows
private theorem box35034_13_gram12_run48_eq : (box35034_13_gram12_run40.bind (run row35034Orientation.signs 5 0x52a995a692a6a29692a5)) = box35034_13_gram12_run48 := by decide +kernel

private theorem box35034_13_gram12_run : box35034_13_gram11_left.bind (run row35034Orientation.signs 53 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a751425153414031927032709740a17552739173907380735073a781547153714371a7517031) = box35034_13_gram12_run48 :=
  run_from_eq row35034Orientation.signs 8 45 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a751425153414031927032709740a17552739173907380735073a781547153714371a7517031 box35034_13_gram12_run0_eq (run_from_eq row35034Orientation.signs 8 37 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a751425153414031927032709740a175527391739073 box35034_13_gram12_run8_eq (run_from_eq row35034Orientation.signs 8 29 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a75142515341 box35034_13_gram12_run16_eq (run_from_eq row35034Orientation.signs 8 21 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a0845273917321739073 box35034_13_gram12_run24_eq (run_from_eq row35034Orientation.signs 8 13 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540 box35034_13_gram12_run32_eq (run_from_eq row35034Orientation.signs 8 5 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a1 box35034_13_gram12_run40_eq (box35034_13_gram12_run48_eq))))))

def box35034_13_gram12 : Tree 11 := .close 53 0x52a995a692a6a29692a5a254a973657365a27692a452a35292a142a1a781a271a741a341a49063909540609792a6a175a08452739173217390737692a052a791a481a971a751425153414031927032709740a17552739173907380735073a781547153714371a7517031
private theorem box35034_13_gram12_checked : box35034_13_gram12.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram12_run (by decide +kernel)

private def box35034_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram11_right.bind (run row35034Orientation.signs 8 0x9174915454939173975395a2a952954092a6a296957392735273a9715341504140313270974091739073a78154714371a7517031))).map Grid.toRows)
private def box35034_13_gram13_run0 : Option (Grid 11) := box35034_13_gram13_run0Rows.map Grid.ofRows
private theorem box35034_13_gram13_run0_eq : (box35034_13_gram11_right.bind (run row35034Orientation.signs 8 0x9174915454939173975395a2a952954092a6a296957392735273a9715341504140313270974091739073a78154714371a7517031)) = box35034_13_gram13_run0 := by decide +kernel

private def box35034_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram13_run0.bind (run row35034Orientation.signs 8 0x9174915454939173975395a2a952954092a6a296957392735273a9715341504140313270))).map Grid.toRows)
private def box35034_13_gram13_run8 : Option (Grid 11) := box35034_13_gram13_run8Rows.map Grid.ofRows
private theorem box35034_13_gram13_run8_eq : (box35034_13_gram13_run0.bind (run row35034Orientation.signs 8 0x9174915454939173975395a2a952954092a6a296957392735273a9715341504140313270)) = box35034_13_gram13_run8 := by decide +kernel

private def box35034_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram13_run8.bind (run row35034Orientation.signs 8 0x9174915454939173975395a2a952954092a6a296))).map Grid.toRows)
private def box35034_13_gram13_run16 : Option (Grid 11) := box35034_13_gram13_run16Rows.map Grid.ofRows
private theorem box35034_13_gram13_run16_eq : (box35034_13_gram13_run8.bind (run row35034Orientation.signs 8 0x9174915454939173975395a2a952954092a6a296)) = box35034_13_gram13_run16 := by decide +kernel

private def box35034_13_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram13_run16.bind (run row35034Orientation.signs 2 0x91749154))).map Grid.toRows)
private def box35034_13_gram13_run24 : Option (Grid 11) := box35034_13_gram13_run24Rows.map Grid.ofRows
private theorem box35034_13_gram13_run24_eq : (box35034_13_gram13_run16.bind (run row35034Orientation.signs 2 0x91749154)) = box35034_13_gram13_run24 := by decide +kernel

private theorem box35034_13_gram13_run : box35034_13_gram11_right.bind (run row35034Orientation.signs 26 0x9174915454939173975395a2a952954092a6a296957392735273a9715341504140313270974091739073a78154714371a7517031) = box35034_13_gram13_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x9174915454939173975395a2a952954092a6a296957392735273a9715341504140313270974091739073a78154714371a7517031 box35034_13_gram13_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x9174915454939173975395a2a952954092a6a296957392735273a9715341504140313270 box35034_13_gram13_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x9174915454939173975395a2a952954092a6a296 box35034_13_gram13_run16_eq (box35034_13_gram13_run24_eq)))

def box35034_13_gram13 : Tree 11 := .close 26 0x9174915454939173975395a2a952954092a6a296957392735273a9715341504140313270974091739073a78154714371a7517031
private theorem box35034_13_gram13_checked : box35034_13_gram13.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram13_run (by decide +kernel)

def box35034_13_gram11 : Tree 11 := .split 7 0x9740907340313270974043717031 1 7 (-138346814106351) box35034_13_gram12 box35034_13_gram13
private theorem box35034_13_gram11_checked : box35034_13_gram11.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram11_run box35034_13_gram11_left_eq box35034_13_gram11_right_eq box35034_13_gram12_checked box35034_13_gram13_checked

private def box35034_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram10_right.bind (run row35034Orientation.signs 8 0x9873984097409073403197409573807343717031))).map Grid.toRows)
private def box35034_13_gram14_run0 : Option (Grid 11) := box35034_13_gram14_run0Rows.map Grid.ofRows
private theorem box35034_13_gram14_run0_eq : (box35034_13_gram10_right.bind (run row35034Orientation.signs 8 0x9873984097409073403197409573807343717031)) = box35034_13_gram14_run0 := by decide +kernel

private def box35034_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram14_run0.bind (run row35034Orientation.signs 2 0x98739840))).map Grid.toRows)
private def box35034_13_gram14_run8 : Option (Grid 11) := box35034_13_gram14_run8Rows.map Grid.ofRows
private theorem box35034_13_gram14_run8_eq : (box35034_13_gram14_run0.bind (run row35034Orientation.signs 2 0x98739840)) = box35034_13_gram14_run8 := by decide +kernel

private theorem box35034_13_gram14_run : box35034_13_gram10_right.bind (run row35034Orientation.signs 10 0x9873984097409073403197409573807343717031) = box35034_13_gram14_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0x9873984097409073403197409573807343717031 box35034_13_gram14_run0_eq (box35034_13_gram14_run8_eq)

private def box35034_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram14_run8 0 0 1 7 (-138346814106351) false).map Grid.toRows)
private def box35034_13_gram14_left : Option (Grid 11) := box35034_13_gram14_leftRows.map Grid.ofRows
private theorem box35034_13_gram14_left_eq : splitChild? row35034Orientation.signs box35034_13_gram14_run8 0 0 1 7 (-138346814106351) false = box35034_13_gram14_left := by decide +kernel

private def box35034_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram14_run8 0 0 1 7 (-138346814106351) true).map Grid.toRows)
private def box35034_13_gram14_right : Option (Grid 11) := box35034_13_gram14_rightRows.map Grid.ofRows
private theorem box35034_13_gram14_right_eq : splitChild? row35034Orientation.signs box35034_13_gram14_run8 0 0 1 7 (-138346814106351) true = box35034_13_gram14_right := by decide +kernel

private def box35034_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram14_left.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a051705185415341504140315021974095408540a17591742173907380735073a78154714371a7517031))).map Grid.toRows)
private def box35034_13_gram15_run0 : Option (Grid 11) := box35034_13_gram15_run0Rows.map Grid.ofRows
private theorem box35034_13_gram15_run0_eq : (box35034_13_gram14_left.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a051705185415341504140315021974095408540a17591742173907380735073a78154714371a7517031)) = box35034_13_gram15_run0 := by decide +kernel

private def box35034_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram15_run0.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a051705185415341504140315021974095408540a17591742173))).map Grid.toRows)
private def box35034_13_gram15_run8 : Option (Grid 11) := box35034_13_gram15_run8Rows.map Grid.ofRows
private theorem box35034_13_gram15_run8_eq : (box35034_13_gram15_run0.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a051705185415341504140315021974095408540a17591742173)) = box35034_13_gram15_run8 := by decide +kernel

private def box35034_13_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram15_run8.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a0517051854153415041))).map Grid.toRows)
private def box35034_13_gram15_run16 : Option (Grid 11) := box35034_13_gram15_run16Rows.map Grid.ofRows
private theorem box35034_13_gram15_run16_eq : (box35034_13_gram15_run8.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a0517051854153415041)) = box35034_13_gram15_run16 := by decide +kernel

private def box35034_13_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram15_run16.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073))).map Grid.toRows)
private def box35034_13_gram15_run24 : Option (Grid 11) := box35034_13_gram15_run24Rows.map Grid.ofRows
private theorem box35034_13_gram15_run24_eq : (box35034_13_gram15_run16.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073)) = box35034_13_gram15_run24 := by decide +kernel

private def box35034_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram15_run24.bind (run row35034Orientation.signs 7 0xa98398a1a971a341a490974091a8))).map Grid.toRows)
private def box35034_13_gram15_run32 : Option (Grid 11) := box35034_13_gram15_run32Rows.map Grid.ofRows
private theorem box35034_13_gram15_run32_eq : (box35034_13_gram15_run24.bind (run row35034Orientation.signs 7 0xa98398a1a971a341a490974091a8)) = box35034_13_gram15_run32 := by decide +kernel

private theorem box35034_13_gram15_run : box35034_13_gram14_left.bind (run row35034Orientation.signs 39 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a051705185415341504140315021974095408540a17591742173907380735073a78154714371a7517031) = box35034_13_gram15_run32 :=
  run_from_eq row35034Orientation.signs 8 31 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a051705185415341504140315021974095408540a17591742173907380735073a78154714371a7517031 box35034_13_gram15_run0_eq (run_from_eq row35034Orientation.signs 8 23 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a051705185415341504140315021974095408540a17591742173 box35034_13_gram15_run8_eq (run_from_eq row35034Orientation.signs 8 15 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a0517051854153415041 box35034_13_gram15_run16_eq (run_from_eq row35034Orientation.signs 8 7 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073 box35034_13_gram15_run24_eq (box35034_13_gram15_run32_eq))))

def box35034_13_gram15 : Tree 11 := .close 39 0xa98398a1a971a341a490974091a8a39898a5a78581939873857391739073a052a981a971a051705185415341504140315021974095408540a17591742173907380735073a78154714371a7517031
private theorem box35034_13_gram15_checked : box35034_13_gram15.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram15_run (by decide +kernel)

private def box35034_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram14_right.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781a481a97184715341504140313270974095409173817390738073547143717031))).map Grid.toRows)
private def box35034_13_gram16_run0 : Option (Grid 11) := box35034_13_gram16_run0Rows.map Grid.ofRows
private theorem box35034_13_gram16_run0_eq : (box35034_13_gram14_right.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781a481a97184715341504140313270974095409173817390738073547143717031)) = box35034_13_gram16_run0 := by decide +kernel

private def box35034_13_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram16_run0.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781a481a971847153415041403132709740))).map Grid.toRows)
private def box35034_13_gram16_run8 : Option (Grid 11) := box35034_13_gram16_run8Rows.map Grid.ofRows
private theorem box35034_13_gram16_run8_eq : (box35034_13_gram16_run0.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781a481a971847153415041403132709740)) = box35034_13_gram16_run8 := by decide +kernel

private def box35034_13_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram16_run8.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781))).map Grid.toRows)
private def box35034_13_gram16_run16 : Option (Grid 11) := box35034_13_gram16_run16Rows.map Grid.ofRows
private theorem box35034_13_gram16_run16_eq : (box35034_13_gram16_run8.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781)) = box35034_13_gram16_run16 := by decide +kernel

private def box35034_13_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram16_run16.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a084))).map Grid.toRows)
private def box35034_13_gram16_run24 : Option (Grid 11) := box35034_13_gram16_run24Rows.map Grid.ofRows
private theorem box35034_13_gram16_run24_eq : (box35034_13_gram16_run16.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a084)) = box35034_13_gram16_run24 := by decide +kernel

private def box35034_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram16_run24.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971))).map Grid.toRows)
private def box35034_13_gram16_run32 : Option (Grid 11) := box35034_13_gram16_run32Rows.map Grid.ofRows
private theorem box35034_13_gram16_run32_eq : (box35034_13_gram16_run24.bind (run row35034Orientation.signs 8 0x10a5a095a17550a4a094a793a983987395a2a352a052a971)) = box35034_13_gram16_run32 := by decide +kernel

private def box35034_13_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram16_run32.bind (run row35034Orientation.signs 4 0x10a5a095a17550a4))).map Grid.toRows)
private def box35034_13_gram16_run40 : Option (Grid 11) := box35034_13_gram16_run40Rows.map Grid.ofRows
private theorem box35034_13_gram16_run40_eq : (box35034_13_gram16_run32.bind (run row35034Orientation.signs 4 0x10a5a095a17550a4)) = box35034_13_gram16_run40 := by decide +kernel

private theorem box35034_13_gram16_run : box35034_13_gram14_right.bind (run row35034Orientation.signs 44 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781a481a97184715341504140313270974095409173817390738073547143717031) = box35034_13_gram16_run40 :=
  run_from_eq row35034Orientation.signs 8 36 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781a481a97184715341504140313270974095409173817390738073547143717031 box35034_13_gram16_run0_eq (run_from_eq row35034Orientation.signs 8 28 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781a481a971847153415041403132709740 box35034_13_gram16_run8_eq (run_from_eq row35034Orientation.signs 8 20 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781 box35034_13_gram16_run16_eq (run_from_eq row35034Orientation.signs 8 12 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a084 box35034_13_gram16_run24_eq (run_from_eq row35034Orientation.signs 8 4 0x10a5a095a17550a4a094a793a983987395a2a352a052a971 box35034_13_gram16_run32_eq (box35034_13_gram16_run40_eq)))))

def box35034_13_gram16 : Tree 11 := .close 44 0x10a5a095a17550a4a094a793a983987395a2a352a052a971a49097409540a398a09792a6a296a08492735273917390739253a052a981a781a481a97184715341504140313270974095409173817390738073547143717031
private theorem box35034_13_gram16_checked : box35034_13_gram16.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram16_run (by decide +kernel)

def box35034_13_gram14 : Tree 11 := .split 10 0x9873984097409073403197409573807343717031 1 7 (-138346814106351) box35034_13_gram15 box35034_13_gram16
private theorem box35034_13_gram14_checked : box35034_13_gram14.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram14_run box35034_13_gram14_left_eq box35034_13_gram14_right_eq box35034_13_gram15_checked box35034_13_gram16_checked

def box35034_13_gram10 : Tree 11 := .split 5 0xa4754375a175a7815471 3 7 (22491076178053) box35034_13_gram11 box35034_13_gram14
private theorem box35034_13_gram10_checked : box35034_13_gram10.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram10_run box35034_13_gram10_left_eq box35034_13_gram10_right_eq box35034_13_gram11_checked box35034_13_gram14_checked

private def box35034_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram9_right.bind (run row35034Orientation.signs 5 0x4371a451854143755471))).map Grid.toRows)
private def box35034_13_gram17_run0 : Option (Grid 11) := box35034_13_gram17_run0Rows.map Grid.ofRows
private theorem box35034_13_gram17_run0_eq : (box35034_13_gram9_right.bind (run row35034Orientation.signs 5 0x4371a451854143755471)) = box35034_13_gram17_run0 := by decide +kernel

private theorem box35034_13_gram17_run : box35034_13_gram9_right.bind (run row35034Orientation.signs 5 0x4371a451854143755471) = box35034_13_gram17_run0 :=
  box35034_13_gram17_run0_eq

private def box35034_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram17_run0 0 0 3 7 (22491076178053) false).map Grid.toRows)
private def box35034_13_gram17_left : Option (Grid 11) := box35034_13_gram17_leftRows.map Grid.ofRows
private theorem box35034_13_gram17_left_eq : splitChild? row35034Orientation.signs box35034_13_gram17_run0 0 0 3 7 (22491076178053) false = box35034_13_gram17_left := by decide +kernel

private def box35034_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram17_run0 0 0 3 7 (22491076178053) true).map Grid.toRows)
private def box35034_13_gram17_right : Option (Grid 11) := box35034_13_gram17_rightRows.map Grid.ofRows
private theorem box35034_13_gram17_right_eq : splitChild? row35034Orientation.signs box35034_13_gram17_run0 0 0 3 7 (22491076178053) true = box35034_13_gram17_right := by decide +kernel

private def box35034_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram17_left.bind (run row35034Orientation.signs 8 0xa052974085735273534150414031327043717031))).map Grid.toRows)
private def box35034_13_gram18_run0 : Option (Grid 11) := box35034_13_gram18_run0Rows.map Grid.ofRows
private theorem box35034_13_gram18_run0_eq : (box35034_13_gram17_left.bind (run row35034Orientation.signs 8 0xa052974085735273534150414031327043717031)) = box35034_13_gram18_run0 := by decide +kernel

private def box35034_13_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram18_run0.bind (run row35034Orientation.signs 2 0xa0529740))).map Grid.toRows)
private def box35034_13_gram18_run8 : Option (Grid 11) := box35034_13_gram18_run8Rows.map Grid.ofRows
private theorem box35034_13_gram18_run8_eq : (box35034_13_gram18_run0.bind (run row35034Orientation.signs 2 0xa0529740)) = box35034_13_gram18_run8 := by decide +kernel

private theorem box35034_13_gram18_run : box35034_13_gram17_left.bind (run row35034Orientation.signs 10 0xa052974085735273534150414031327043717031) = box35034_13_gram18_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa052974085735273534150414031327043717031 box35034_13_gram18_run0_eq (box35034_13_gram18_run8_eq)

private def box35034_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram18_run8 0 0 1 7 (-113591201807177) false).map Grid.toRows)
private def box35034_13_gram18_left : Option (Grid 11) := box35034_13_gram18_leftRows.map Grid.ofRows
private theorem box35034_13_gram18_left_eq : splitChild? row35034Orientation.signs box35034_13_gram18_run8 0 0 1 7 (-113591201807177) false = box35034_13_gram18_left := by decide +kernel

private def box35034_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram18_run8 0 0 1 7 (-113591201807177) true).map Grid.toRows)
private def box35034_13_gram18_right : Option (Grid 11) := box35034_13_gram18_rightRows.map Grid.ofRows
private theorem box35034_13_gram18_right_eq : splitChild? row35034Orientation.signs box35034_13_gram18_run8 0 0 1 7 (-113591201807177) true = box35034_13_gram18_right := by decide +kernel

private def box35034_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram18_left.bind (run row35034Orientation.signs 8 0x956292a692a5a98365a2a3529540a2969273527390735341504140313270a94098409740a485a475a084907380738571547143717031))).map Grid.toRows)
private def box35034_13_gram19_run0 : Option (Grid 11) := box35034_13_gram19_run0Rows.map Grid.ofRows
private theorem box35034_13_gram19_run0_eq : (box35034_13_gram18_left.bind (run row35034Orientation.signs 8 0x956292a692a5a98365a2a3529540a2969273527390735341504140313270a94098409740a485a475a084907380738571547143717031)) = box35034_13_gram19_run0 := by decide +kernel

private def box35034_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram19_run0.bind (run row35034Orientation.signs 8 0x956292a692a5a98365a2a3529540a2969273527390735341504140313270a94098409740a485))).map Grid.toRows)
private def box35034_13_gram19_run8 : Option (Grid 11) := box35034_13_gram19_run8Rows.map Grid.ofRows
private theorem box35034_13_gram19_run8_eq : (box35034_13_gram19_run0.bind (run row35034Orientation.signs 8 0x956292a692a5a98365a2a3529540a2969273527390735341504140313270a94098409740a485)) = box35034_13_gram19_run8 := by decide +kernel

private def box35034_13_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram19_run8.bind (run row35034Orientation.signs 8 0x956292a692a5a98365a2a3529540a296927352739073))).map Grid.toRows)
private def box35034_13_gram19_run16 : Option (Grid 11) := box35034_13_gram19_run16Rows.map Grid.ofRows
private theorem box35034_13_gram19_run16_eq : (box35034_13_gram19_run8.bind (run row35034Orientation.signs 8 0x956292a692a5a98365a2a3529540a296927352739073)) = box35034_13_gram19_run16 := by decide +kernel

private def box35034_13_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram19_run16.bind (run row35034Orientation.signs 3 0x956292a692a5))).map Grid.toRows)
private def box35034_13_gram19_run24 : Option (Grid 11) := box35034_13_gram19_run24Rows.map Grid.ofRows
private theorem box35034_13_gram19_run24_eq : (box35034_13_gram19_run16.bind (run row35034Orientation.signs 3 0x956292a692a5)) = box35034_13_gram19_run24 := by decide +kernel

private theorem box35034_13_gram19_run : box35034_13_gram18_left.bind (run row35034Orientation.signs 27 0x956292a692a5a98365a2a3529540a2969273527390735341504140313270a94098409740a485a475a084907380738571547143717031) = box35034_13_gram19_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0x956292a692a5a98365a2a3529540a2969273527390735341504140313270a94098409740a485a475a084907380738571547143717031 box35034_13_gram19_run0_eq (run_from_eq row35034Orientation.signs 8 11 0x956292a692a5a98365a2a3529540a2969273527390735341504140313270a94098409740a485 box35034_13_gram19_run8_eq (run_from_eq row35034Orientation.signs 8 3 0x956292a692a5a98365a2a3529540a296927352739073 box35034_13_gram19_run16_eq (box35034_13_gram19_run24_eq)))

def box35034_13_gram19 : Tree 11 := .close 27 0x956292a692a5a98365a2a3529540a2969273527390735341504140313270a94098409740a485a475a084907380738571547143717031
private theorem box35034_13_gram19_checked : box35034_13_gram19.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram19_run (by decide +kernel)

private def box35034_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram18_right.bind (run row35034Orientation.signs 8 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273925390535341504140313270a9409540a485a084807350738571547143717031))).map Grid.toRows)
private def box35034_13_gram20_run0 : Option (Grid 11) := box35034_13_gram20_run0Rows.map Grid.ofRows
private theorem box35034_13_gram20_run0_eq : (box35034_13_gram18_right.bind (run row35034Orientation.signs 8 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273925390535341504140313270a9409540a485a084807350738571547143717031)) = box35034_13_gram20_run0 := by decide +kernel

private def box35034_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram20_run0.bind (run row35034Orientation.signs 8 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273925390535341504140313270a9409540))).map Grid.toRows)
private def box35034_13_gram20_run8 : Option (Grid 11) := box35034_13_gram20_run8Rows.map Grid.ofRows
private theorem box35034_13_gram20_run8_eq : (box35034_13_gram20_run0.bind (run row35034Orientation.signs 8 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273925390535341504140313270a9409540)) = box35034_13_gram20_run8 := by decide +kernel

private def box35034_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram20_run8.bind (run row35034Orientation.signs 8 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273))).map Grid.toRows)
private def box35034_13_gram20_run16 : Option (Grid 11) := box35034_13_gram20_run16Rows.map Grid.ofRows
private theorem box35034_13_gram20_run16_eq : (box35034_13_gram20_run8.bind (run row35034Orientation.signs 8 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273)) = box35034_13_gram20_run16 := by decide +kernel

private def box35034_13_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram20_run16.bind (run row35034Orientation.signs 8 0x96529532653295a0325063a952a992a6a29692a5a983a08352739253))).map Grid.toRows)
private def box35034_13_gram20_run24 : Option (Grid 11) := box35034_13_gram20_run24Rows.map Grid.ofRows
private theorem box35034_13_gram20_run24_eq : (box35034_13_gram20_run16.bind (run row35034Orientation.signs 8 0x96529532653295a0325063a952a992a6a29692a5a983a08352739253)) = box35034_13_gram20_run24 := by decide +kernel

private def box35034_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram20_run24.bind (run row35034Orientation.signs 6 0x96529532653295a0325063a9))).map Grid.toRows)
private def box35034_13_gram20_run32 : Option (Grid 11) := box35034_13_gram20_run32Rows.map Grid.ofRows
private theorem box35034_13_gram20_run32_eq : (box35034_13_gram20_run24.bind (run row35034Orientation.signs 6 0x96529532653295a0325063a9)) = box35034_13_gram20_run32 := by decide +kernel

private theorem box35034_13_gram20_run : box35034_13_gram18_right.bind (run row35034Orientation.signs 38 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273925390535341504140313270a9409540a485a084807350738571547143717031) = box35034_13_gram20_run32 :=
  run_from_eq row35034Orientation.signs 8 30 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273925390535341504140313270a9409540a485a084807350738571547143717031 box35034_13_gram20_run0_eq (run_from_eq row35034Orientation.signs 8 22 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273925390535341504140313270a9409540 box35034_13_gram20_run8_eq (run_from_eq row35034Orientation.signs 8 14 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273 box35034_13_gram20_run16_eq (run_from_eq row35034Orientation.signs 8 6 0x96529532653295a0325063a952a992a6a29692a5a983a08352739253 box35034_13_gram20_run24_eq (box35034_13_gram20_run32_eq))))

def box35034_13_gram20 : Tree 11 := .close 38 0x96529532653295a0325063a952a992a6a29692a5a983a0835273925365a2a352a052325098409540a2965273925390535341504140313270a9409540a485a084807350738571547143717031
private theorem box35034_13_gram20_checked : box35034_13_gram20.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram20_run (by decide +kernel)

def box35034_13_gram18 : Tree 11 := .split 10 0xa052974085735273534150414031327043717031 1 7 (-113591201807177) box35034_13_gram19 box35034_13_gram20
private theorem box35034_13_gram18_checked : box35034_13_gram18.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram18_run box35034_13_gram18_left_eq box35034_13_gram18_right_eq box35034_13_gram19_checked box35034_13_gram20_checked

private def box35034_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram17_right.bind (run row35034Orientation.signs 8 0x92735273917397404031a785437585735341327081737031))).map Grid.toRows)
private def box35034_13_gram21_run0 : Option (Grid 11) := box35034_13_gram21_run0Rows.map Grid.ofRows
private theorem box35034_13_gram21_run0_eq : (box35034_13_gram17_right.bind (run row35034Orientation.signs 8 0x92735273917397404031a785437585735341327081737031)) = box35034_13_gram21_run0 := by decide +kernel

private def box35034_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram21_run0.bind (run row35034Orientation.signs 4 0x9273527391739740))).map Grid.toRows)
private def box35034_13_gram21_run8 : Option (Grid 11) := box35034_13_gram21_run8Rows.map Grid.ofRows
private theorem box35034_13_gram21_run8_eq : (box35034_13_gram21_run0.bind (run row35034Orientation.signs 4 0x9273527391739740)) = box35034_13_gram21_run8 := by decide +kernel

private theorem box35034_13_gram21_run : box35034_13_gram17_right.bind (run row35034Orientation.signs 12 0x92735273917397404031a785437585735341327081737031) = box35034_13_gram21_run8 :=
  run_from_eq row35034Orientation.signs 8 4 0x92735273917397404031a785437585735341327081737031 box35034_13_gram21_run0_eq (box35034_13_gram21_run8_eq)

private def box35034_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram21_run8 0 0 1 7 (-113591201807177) false).map Grid.toRows)
private def box35034_13_gram21_left : Option (Grid 11) := box35034_13_gram21_leftRows.map Grid.ofRows
private theorem box35034_13_gram21_left_eq : splitChild? row35034Orientation.signs box35034_13_gram21_run8 0 0 1 7 (-113591201807177) false = box35034_13_gram21_left := by decide +kernel

private def box35034_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram21_run8 0 0 1 7 (-113591201807177) true).map Grid.toRows)
private def box35034_13_gram21_right : Option (Grid 11) := box35034_13_gram21_rightRows.map Grid.ofRows
private theorem box35034_13_gram21_right_eq : splitChild? row35034Orientation.signs box35034_13_gram21_run8 0 0 1 7 (-113591201807177) true = box35034_13_gram21_right := by decide +kernel

private def box35034_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram21_left.bind (run row35034Orientation.signs 8 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a1759573857392738273527321739073a781a971854153415041403132709740a1759143a781547143717031))).map Grid.toRows)
private def box35034_13_gram22_run0 : Option (Grid 11) := box35034_13_gram22_run0Rows.map Grid.ofRows
private theorem box35034_13_gram22_run0_eq : (box35034_13_gram21_left.bind (run row35034Orientation.signs 8 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a1759573857392738273527321739073a781a971854153415041403132709740a1759143a781547143717031)) = box35034_13_gram22_run0 := by decide +kernel

private def box35034_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram22_run0.bind (run row35034Orientation.signs 8 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a1759573857392738273527321739073a781a9718541534150414031))).map Grid.toRows)
private def box35034_13_gram22_run8 : Option (Grid 11) := box35034_13_gram22_run8Rows.map Grid.ofRows
private theorem box35034_13_gram22_run8_eq : (box35034_13_gram22_run0.bind (run row35034Orientation.signs 8 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a1759573857392738273527321739073a781a9718541534150414031)) = box35034_13_gram22_run8 := by decide +kernel

private def box35034_13_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram22_run8.bind (run row35034Orientation.signs 8 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a17595738573927382735273))).map Grid.toRows)
private def box35034_13_gram22_run16 : Option (Grid 11) := box35034_13_gram22_run16Rows.map Grid.ofRows
private theorem box35034_13_gram22_run16_eq : (box35034_13_gram22_run8.bind (run row35034Orientation.signs 8 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a17595738573927382735273)) = box35034_13_gram22_run16 := by decide +kernel

private def box35034_13_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram22_run16.bind (run row35034Orientation.signs 8 0x92a6a29692a5a973a352a2819740954092a6a296))).map Grid.toRows)
private def box35034_13_gram22_run24 : Option (Grid 11) := box35034_13_gram22_run24Rows.map Grid.ofRows
private theorem box35034_13_gram22_run24_eq : (box35034_13_gram22_run16.bind (run row35034Orientation.signs 8 0x92a6a29692a5a973a352a2819740954092a6a296)) = box35034_13_gram22_run24 := by decide +kernel

private def box35034_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram22_run24.bind (run row35034Orientation.signs 2 0x92a6a296))).map Grid.toRows)
private def box35034_13_gram22_run32 : Option (Grid 11) := box35034_13_gram22_run32Rows.map Grid.ofRows
private theorem box35034_13_gram22_run32_eq : (box35034_13_gram22_run24.bind (run row35034Orientation.signs 2 0x92a6a296)) = box35034_13_gram22_run32 := by decide +kernel

private theorem box35034_13_gram22_run : box35034_13_gram21_left.bind (run row35034Orientation.signs 34 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a1759573857392738273527321739073a781a971854153415041403132709740a1759143a781547143717031) = box35034_13_gram22_run32 :=
  run_from_eq row35034Orientation.signs 8 26 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a1759573857392738273527321739073a781a971854153415041403132709740a1759143a781547143717031 box35034_13_gram22_run0_eq (run_from_eq row35034Orientation.signs 8 18 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a1759573857392738273527321739073a781a9718541534150414031 box35034_13_gram22_run8_eq (run_from_eq row35034Orientation.signs 8 10 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a17595738573927382735273 box35034_13_gram22_run16_eq (run_from_eq row35034Orientation.signs 8 2 0x92a6a29692a5a973a352a2819740954092a6a296 box35034_13_gram22_run24_eq (box35034_13_gram22_run32_eq))))

def box35034_13_gram22 : Tree 11 := .close 34 0x92a6a29692a5a973a352a2819740954092a6a296a785a375a1759573857392738273527321739073a781a971854153415041403132709740a1759143a781547143717031
private theorem box35034_13_gram22_checked : box35034_13_gram22.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram22_run (by decide +kernel)

private def box35034_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram21_right.bind (run row35034Orientation.signs 8 0xa85385a2a352a296a983827352739253a3525341327098409540a29680735073a9718471547143717031))).map Grid.toRows)
private def box35034_13_gram23_run0 : Option (Grid 11) := box35034_13_gram23_run0Rows.map Grid.ofRows
private theorem box35034_13_gram23_run0_eq : (box35034_13_gram21_right.bind (run row35034Orientation.signs 8 0xa85385a2a352a296a983827352739253a3525341327098409540a29680735073a9718471547143717031)) = box35034_13_gram23_run0 := by decide +kernel

private def box35034_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram23_run0.bind (run row35034Orientation.signs 8 0xa85385a2a352a296a983827352739253a3525341327098409540))).map Grid.toRows)
private def box35034_13_gram23_run8 : Option (Grid 11) := box35034_13_gram23_run8Rows.map Grid.ofRows
private theorem box35034_13_gram23_run8_eq : (box35034_13_gram23_run0.bind (run row35034Orientation.signs 8 0xa85385a2a352a296a983827352739253a3525341327098409540)) = box35034_13_gram23_run8 := by decide +kernel

private def box35034_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram23_run8.bind (run row35034Orientation.signs 5 0xa85385a2a352a296a983))).map Grid.toRows)
private def box35034_13_gram23_run16 : Option (Grid 11) := box35034_13_gram23_run16Rows.map Grid.ofRows
private theorem box35034_13_gram23_run16_eq : (box35034_13_gram23_run8.bind (run row35034Orientation.signs 5 0xa85385a2a352a296a983)) = box35034_13_gram23_run16 := by decide +kernel

private theorem box35034_13_gram23_run : box35034_13_gram21_right.bind (run row35034Orientation.signs 21 0xa85385a2a352a296a983827352739253a3525341327098409540a29680735073a9718471547143717031) = box35034_13_gram23_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0xa85385a2a352a296a983827352739253a3525341327098409540a29680735073a9718471547143717031 box35034_13_gram23_run0_eq (run_from_eq row35034Orientation.signs 8 5 0xa85385a2a352a296a983827352739253a3525341327098409540 box35034_13_gram23_run8_eq (box35034_13_gram23_run16_eq))

def box35034_13_gram23 : Tree 11 := .close 21 0xa85385a2a352a296a983827352739253a3525341327098409540a29680735073a9718471547143717031
private theorem box35034_13_gram23_checked : box35034_13_gram23.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram23_run (by decide +kernel)

def box35034_13_gram21 : Tree 11 := .split 12 0x92735273917397404031a785437585735341327081737031 1 7 (-113591201807177) box35034_13_gram22 box35034_13_gram23
private theorem box35034_13_gram21_checked : box35034_13_gram21.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram21_run box35034_13_gram21_left_eq box35034_13_gram21_right_eq box35034_13_gram22_checked box35034_13_gram23_checked

def box35034_13_gram17 : Tree 11 := .split 5 0x4371a451854143755471 3 7 (22491076178053) box35034_13_gram18 box35034_13_gram21
private theorem box35034_13_gram17_checked : box35034_13_gram17.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram17_run box35034_13_gram17_left_eq box35034_13_gram17_right_eq box35034_13_gram18_checked box35034_13_gram21_checked

def box35034_13_gram9 : Tree 11 := .split 0 0x0 1 7 (-125969007956764) box35034_13_gram10 box35034_13_gram17
private theorem box35034_13_gram9_checked : box35034_13_gram9.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram9_run box35034_13_gram9_left_eq box35034_13_gram9_right_eq box35034_13_gram10_checked box35034_13_gram17_checked

private def box35034_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram8_right.bind (run row35034Orientation.signs 1 0x9573))).map Grid.toRows)
private def box35034_13_gram24_run0 : Option (Grid 11) := box35034_13_gram24_run0Rows.map Grid.ofRows
private theorem box35034_13_gram24_run0_eq : (box35034_13_gram8_right.bind (run row35034Orientation.signs 1 0x9573)) = box35034_13_gram24_run0 := by decide +kernel

private theorem box35034_13_gram24_run : box35034_13_gram8_right.bind (run row35034Orientation.signs 1 0x9573) = box35034_13_gram24_run0 :=
  box35034_13_gram24_run0_eq

private def box35034_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram24_run0 0 0 1 7 (-125969007956764) false).map Grid.toRows)
private def box35034_13_gram24_left : Option (Grid 11) := box35034_13_gram24_leftRows.map Grid.ofRows
private theorem box35034_13_gram24_left_eq : splitChild? row35034Orientation.signs box35034_13_gram24_run0 0 0 1 7 (-125969007956764) false = box35034_13_gram24_left := by decide +kernel

private def box35034_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram24_run0 0 0 1 7 (-125969007956764) true).map Grid.toRows)
private def box35034_13_gram24_right : Option (Grid 11) := box35034_13_gram24_rightRows.map Grid.ofRows
private theorem box35034_13_gram24_right_eq : splitChild? row35034Orientation.signs box35034_13_gram24_run0 0 0 1 7 (-125969007956764) true = box35034_13_gram24_right := by decide +kernel

private def box35034_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram24_left.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281428140514031532150214350213032105287857382735073425140518541532150219840854021303210a1759174917321738073a78154714371827132717031))).map Grid.toRows)
private def box35034_13_gram25_run0 : Option (Grid 11) := box35034_13_gram25_run0Rows.map Grid.ofRows
private theorem box35034_13_gram25_run0_eq : (box35034_13_gram24_left.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281428140514031532150214350213032105287857382735073425140518541532150219840854021303210a1759174917321738073a78154714371827132717031)) = box35034_13_gram25_run0 := by decide +kernel

private def box35034_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run0.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281428140514031532150214350213032105287857382735073425140518541532150219840854021303210a17591749173))).map Grid.toRows)
private def box35034_13_gram25_run8 : Option (Grid 11) := box35034_13_gram25_run8Rows.map Grid.ofRows
private theorem box35034_13_gram25_run8_eq : (box35034_13_gram25_run0.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281428140514031532150214350213032105287857382735073425140518541532150219840854021303210a17591749173)) = box35034_13_gram25_run8 := by decide +kernel

private def box35034_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run8.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a2814281405140315321502143502130321052878573827350734251405185415321))).map Grid.toRows)
private def box35034_13_gram25_run16 : Option (Grid 11) := box35034_13_gram25_run16Rows.map Grid.ofRows
private theorem box35034_13_gram25_run16_eq : (box35034_13_gram25_run8.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a2814281405140315321502143502130321052878573827350734251405185415321)) = box35034_13_gram25_run16 := by decide +kernel

private def box35034_13_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run16.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a28142814051403153215021435021303210))).map Grid.toRows)
private def box35034_13_gram25_run24 : Option (Grid 11) := box35034_13_gram25_run24Rows.map Grid.ofRows
private theorem box35034_13_gram25_run24_eq : (box35034_13_gram25_run16.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a28142814051403153215021435021303210)) = box35034_13_gram25_run24 := by decide +kernel

private def box35034_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run24.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281))).map Grid.toRows)
private def box35034_13_gram25_run32 : Option (Grid 11) := box35034_13_gram25_run32Rows.map Grid.ofRows
private theorem box35034_13_gram25_run32_eq : (box35034_13_gram25_run24.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281)) = box35034_13_gram25_run32 := by decide +kernel

private def box35034_13_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run32.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a971403153215021974021303210))).map Grid.toRows)
private def box35034_13_gram25_run40 : Option (Grid 11) := box35034_13_gram25_run40Rows.map Grid.ofRows
private theorem box35034_13_gram25_run40_eq : (box35034_13_gram25_run32.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a971403153215021974021303210)) = box35034_13_gram25_run40 := by decide +kernel

private def box35034_13_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run40.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781))).map Grid.toRows)
private def box35034_13_gram25_run48 : Option (Grid 11) := box35034_13_gram25_run48Rows.map Grid.ofRows
private theorem box35034_13_gram25_run48_eq : (box35034_13_gram25_run40.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781)) = box35034_13_gram25_run48 := by decide +kernel

private def box35034_13_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run48.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6))).map Grid.toRows)
private def box35034_13_gram25_run56 : Option (Grid 11) := box35034_13_gram25_run56Rows.map Grid.ofRows
private theorem box35034_13_gram25_run56_eq : (box35034_13_gram25_run48.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6)) = box35034_13_gram25_run56 := by decide +kernel

private def box35034_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run56.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273))).map Grid.toRows)
private def box35034_13_gram25_run64 : Option (Grid 11) := box35034_13_gram25_run64Rows.map Grid.ofRows
private theorem box35034_13_gram25_run64_eq : (box35034_13_gram25_run56.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273)) = box35034_13_gram25_run64 := by decide +kernel

private def box35034_13_gram25_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run64.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210))).map Grid.toRows)
private def box35034_13_gram25_run72 : Option (Grid 11) := box35034_13_gram25_run72Rows.map Grid.ofRows
private theorem box35034_13_gram25_run72_eq : (box35034_13_gram25_run64.bind (run row35034Orientation.signs 8 0xa192a962a952a15295329132a28121303210)) = box35034_13_gram25_run72 := by decide +kernel

private def box35034_13_gram25_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram25_run72.bind (run row35034Orientation.signs 1 0xa192))).map Grid.toRows)
private def box35034_13_gram25_run80 : Option (Grid 11) := box35034_13_gram25_run80Rows.map Grid.ofRows
private theorem box35034_13_gram25_run80_eq : (box35034_13_gram25_run72.bind (run row35034Orientation.signs 1 0xa192)) = box35034_13_gram25_run80 := by decide +kernel

private theorem box35034_13_gram25_run : box35034_13_gram24_left.bind (run row35034Orientation.signs 81 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281428140514031532150214350213032105287857382735073425140518541532150219840854021303210a1759174917321738073a78154714371827132717031) = box35034_13_gram25_run80 :=
  run_from_eq row35034Orientation.signs 8 73 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281428140514031532150214350213032105287857382735073425140518541532150219840854021303210a1759174917321738073a78154714371827132717031 box35034_13_gram25_run0_eq (run_from_eq row35034Orientation.signs 8 65 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281428140514031532150214350213032105287857382735073425140518541532150219840854021303210a17591749173 box35034_13_gram25_run8_eq (run_from_eq row35034Orientation.signs 8 57 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a2814281405140315321502143502130321052878573827350734251405185415321 box35034_13_gram25_run16_eq (run_from_eq row35034Orientation.signs 8 49 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a28142814051403153215021435021303210 box35034_13_gram25_run24_eq (run_from_eq row35034Orientation.signs 8 41 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281 box35034_13_gram25_run32_eq (run_from_eq row35034Orientation.signs 8 33 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a971403153215021974021303210 box35034_13_gram25_run40_eq (run_from_eq row35034Orientation.signs 8 25 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781 box35034_13_gram25_run48_eq (run_from_eq row35034Orientation.signs 8 17 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6 box35034_13_gram25_run56_eq (run_from_eq row35034Orientation.signs 8 9 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273 box35034_13_gram25_run64_eq (run_from_eq row35034Orientation.signs 8 1 0xa192a962a952a15295329132a28121303210 box35034_13_gram25_run72_eq (box35034_13_gram25_run80_eq))))))))))

def box35034_13_gram25 : Tree 11 := .close 81 0xa192a962a952a15295329132a28121303210329792a6a296a1758193987392738273a952a781a281954021303210528792a6a296a1758573927382735073a152a781a281a9714031532150219740213032105287a7858573827370534352a152a281428140514031532150214350213032105287857382735073425140518541532150219840854021303210a1759174917321738073a78154714371827132717031
private theorem box35034_13_gram25_checked : box35034_13_gram25.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram25_run (by decide +kernel)

private def box35034_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram24_right.bind (run row35034Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box35034_13_gram26_run0 : Option (Grid 11) := box35034_13_gram26_run0Rows.map Grid.ofRows
private theorem box35034_13_gram26_run0_eq : (box35034_13_gram24_right.bind (run row35034Orientation.signs 2 0x85415471)) = box35034_13_gram26_run0 := by decide +kernel

private theorem box35034_13_gram26_run : box35034_13_gram24_right.bind (run row35034Orientation.signs 2 0x85415471) = box35034_13_gram26_run0 :=
  box35034_13_gram26_run0_eq

private def box35034_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram26_run0 0 0 3 7 (63091335612381) false).map Grid.toRows)
private def box35034_13_gram26_left : Option (Grid 11) := box35034_13_gram26_leftRows.map Grid.ofRows
private theorem box35034_13_gram26_left_eq : splitChild? row35034Orientation.signs box35034_13_gram26_run0 0 0 3 7 (63091335612381) false = box35034_13_gram26_left := by decide +kernel

private def box35034_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram26_run0 0 0 3 7 (63091335612381) true).map Grid.toRows)
private def box35034_13_gram26_right : Option (Grid 11) := box35034_13_gram26_rightRows.map Grid.ofRows
private theorem box35034_13_gram26_right_eq : splitChild? row35034Orientation.signs box35034_13_gram26_run0 0 0 3 7 (63091335612381) true = box35034_13_gram26_right := by decide +kernel

private def box35034_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram26_left.bind (run row35034Orientation.signs 7 0x4031a78585735341437198404375))).map Grid.toRows)
private def box35034_13_gram27_run0 : Option (Grid 11) := box35034_13_gram27_run0Rows.map Grid.ofRows
private theorem box35034_13_gram27_run0_eq : (box35034_13_gram26_left.bind (run row35034Orientation.signs 7 0x4031a78585735341437198404375)) = box35034_13_gram27_run0 := by decide +kernel

private theorem box35034_13_gram27_run : box35034_13_gram26_left.bind (run row35034Orientation.signs 7 0x4031a78585735341437198404375) = box35034_13_gram27_run0 :=
  box35034_13_gram27_run0_eq

private def box35034_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram27_run0 0 0 1 7 (-113591201807177) false).map Grid.toRows)
private def box35034_13_gram27_left : Option (Grid 11) := box35034_13_gram27_leftRows.map Grid.ofRows
private theorem box35034_13_gram27_left_eq : splitChild? row35034Orientation.signs box35034_13_gram27_run0 0 0 1 7 (-113591201807177) false = box35034_13_gram27_left := by decide +kernel

private def box35034_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram27_run0 0 0 1 7 (-113591201807177) true).map Grid.toRows)
private def box35034_13_gram27_right : Option (Grid 11) := box35034_13_gram27_rightRows.map Grid.ofRows
private theorem box35034_13_gram27_right_eq : splitChild? row35034Orientation.signs box35034_13_gram27_run0 0 0 1 7 (-113591201807177) true = box35034_13_gram27_right := by decide +kernel

private def box35034_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram27_left.bind (run row35034Orientation.signs 8 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073a971854153414031327098409740a175917380739143a7815471437132717031))).map Grid.toRows)
private def box35034_13_gram28_run0 : Option (Grid 11) := box35034_13_gram28_run0Rows.map Grid.ofRows
private theorem box35034_13_gram28_run0_eq : (box35034_13_gram27_left.bind (run row35034Orientation.signs 8 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073a971854153414031327098409740a175917380739143a7815471437132717031)) = box35034_13_gram28_run0 := by decide +kernel

private def box35034_13_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram28_run0.bind (run row35034Orientation.signs 8 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073a971854153414031327098409740a175))).map Grid.toRows)
private def box35034_13_gram28_run8 : Option (Grid 11) := box35034_13_gram28_run8Rows.map Grid.ofRows
private theorem box35034_13_gram28_run8_eq : (box35034_13_gram28_run0.bind (run row35034Orientation.signs 8 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073a971854153414031327098409740a175)) = box35034_13_gram28_run8 := by decide +kernel

private def box35034_13_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram28_run8.bind (run row35034Orientation.signs 8 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073))).map Grid.toRows)
private def box35034_13_gram28_run16 : Option (Grid 11) := box35034_13_gram28_run16Rows.map Grid.ofRows
private theorem box35034_13_gram28_run16_eq : (box35034_13_gram28_run8.bind (run row35034Orientation.signs 8 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073)) = box35034_13_gram28_run16 := by decide +kernel

private def box35034_13_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram28_run16.bind (run row35034Orientation.signs 8 0x43a9a397a475a375a793a983a3529740))).map Grid.toRows)
private def box35034_13_gram28_run24 : Option (Grid 11) := box35034_13_gram28_run24Rows.map Grid.ofRows
private theorem box35034_13_gram28_run24_eq : (box35034_13_gram28_run16.bind (run row35034Orientation.signs 8 0x43a9a397a475a375a793a983a3529740)) = box35034_13_gram28_run24 := by decide +kernel

private theorem box35034_13_gram28_run : box35034_13_gram27_left.bind (run row35034Orientation.signs 32 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073a971854153414031327098409740a175917380739143a7815471437132717031) = box35034_13_gram28_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073a971854153414031327098409740a175917380739143a7815471437132717031 box35034_13_gram28_run0_eq (run_from_eq row35034Orientation.signs 8 16 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073a971854153414031327098409740a175 box35034_13_gram28_run8_eq (run_from_eq row35034Orientation.signs 8 8 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073 box35034_13_gram28_run16_eq (box35034_13_gram28_run24_eq)))

def box35034_13_gram28 : Tree 11 := .close 32 0x43a9a397a475a375a793a983a3529740a398a296a78598738573927352739073a971854153414031327098409740a175917380739143a7815471437132717031
private theorem box35034_13_gram28_checked : box35034_13_gram28.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram28_run (by decide +kernel)

private def box35034_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram27_right.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a17585739273827352732173a781a9718541534132709740a17581739143547143717031))).map Grid.toRows)
private def box35034_13_gram29_run0 : Option (Grid 11) := box35034_13_gram29_run0Rows.map Grid.ofRows
private theorem box35034_13_gram29_run0_eq : (box35034_13_gram27_right.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a17585739273827352732173a781a9718541534132709740a17581739143547143717031)) = box35034_13_gram29_run0 := by decide +kernel

private def box35034_13_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram29_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a17585739273827352732173a781a97185415341))).map Grid.toRows)
private def box35034_13_gram29_run8 : Option (Grid 11) := box35034_13_gram29_run8Rows.map Grid.ofRows
private theorem box35034_13_gram29_run8_eq : (box35034_13_gram29_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a17585739273827352732173a781a97185415341)) = box35034_13_gram29_run8 := by decide +kernel

private def box35034_13_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram29_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a1758573))).map Grid.toRows)
private def box35034_13_gram29_run16 : Option (Grid 11) := box35034_13_gram29_run16Rows.map Grid.ofRows
private theorem box35034_13_gram29_run16_eq : (box35034_13_gram29_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a1758573)) = box35034_13_gram29_run16 := by decide +kernel

private def box35034_13_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram29_run16.bind (run row35034Orientation.signs 7 0xa9839873975395a2a962a952a352))).map Grid.toRows)
private def box35034_13_gram29_run24 : Option (Grid 11) := box35034_13_gram29_run24Rows.map Grid.ofRows
private theorem box35034_13_gram29_run24_eq : (box35034_13_gram29_run16.bind (run row35034Orientation.signs 7 0xa9839873975395a2a962a952a352)) = box35034_13_gram29_run24 := by decide +kernel

private theorem box35034_13_gram29_run : box35034_13_gram27_right.bind (run row35034Orientation.signs 31 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a17585739273827352732173a781a9718541534132709740a17581739143547143717031) = box35034_13_gram29_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a17585739273827352732173a781a9718541534132709740a17581739143547143717031 box35034_13_gram29_run0_eq (run_from_eq row35034Orientation.signs 8 15 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a17585739273827352732173a781a97185415341 box35034_13_gram29_run8_eq (run_from_eq row35034Orientation.signs 8 7 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a1758573 box35034_13_gram29_run16_eq (box35034_13_gram29_run24_eq)))

def box35034_13_gram29 : Tree 11 := .close 31 0xa9839873975395a2a962a952a352a281954092a6a296a285a375a17585739273827352732173a781a9718541534132709740a17581739143547143717031
private theorem box35034_13_gram29_checked : box35034_13_gram29.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram29_run (by decide +kernel)

def box35034_13_gram27 : Tree 11 := .split 7 0x4031a78585735341437198404375 1 7 (-113591201807177) box35034_13_gram28 box35034_13_gram29
private theorem box35034_13_gram27_checked : box35034_13_gram27.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram27_run box35034_13_gram27_left_eq box35034_13_gram27_right_eq box35034_13_gram28_checked box35034_13_gram29_checked

private def box35034_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram26_right.bind (run row35034Orientation.signs 8 0x321082732130321021303210435021303210a78595738573917321733271))).map Grid.toRows)
private def box35034_13_gram30_run0 : Option (Grid 11) := box35034_13_gram30_run0Rows.map Grid.ofRows
private theorem box35034_13_gram30_run0_eq : (box35034_13_gram26_right.bind (run row35034Orientation.signs 8 0x321082732130321021303210435021303210a78595738573917321733271)) = box35034_13_gram30_run0 := by decide +kernel

private def box35034_13_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram30_run0.bind (run row35034Orientation.signs 7 0x3210827321303210213032104350))).map Grid.toRows)
private def box35034_13_gram30_run8 : Option (Grid 11) := box35034_13_gram30_run8Rows.map Grid.ofRows
private theorem box35034_13_gram30_run8_eq : (box35034_13_gram30_run0.bind (run row35034Orientation.signs 7 0x3210827321303210213032104350)) = box35034_13_gram30_run8 := by decide +kernel

private theorem box35034_13_gram30_run : box35034_13_gram26_right.bind (run row35034Orientation.signs 15 0x321082732130321021303210435021303210a78595738573917321733271) = box35034_13_gram30_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0x321082732130321021303210435021303210a78595738573917321733271 box35034_13_gram30_run0_eq (box35034_13_gram30_run8_eq)

private def box35034_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram30_run8 0 0 1 7 (-113591201807177) false).map Grid.toRows)
private def box35034_13_gram30_left : Option (Grid 11) := box35034_13_gram30_leftRows.map Grid.ofRows
private theorem box35034_13_gram30_left_eq : splitChild? row35034Orientation.signs box35034_13_gram30_run8 0 0 1 7 (-113591201807177) false = box35034_13_gram30_left := by decide +kernel

private def box35034_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram30_run8 0 0 1 7 (-113591201807177) true).map Grid.toRows)
private def box35034_13_gram30_right : Option (Grid 11) := box35034_13_gram30_rightRows.map Grid.ofRows
private theorem box35034_13_gram30_right_eq : splitChild? row35034Orientation.signs box35034_13_gram30_run8 0 0 1 7 (-113591201807177) true = box35034_13_gram30_right := by decide +kernel

private def box35034_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram30_left.bind (run row35034Orientation.signs 8 0xa962a952a281527195402130321092a6a296819392738273a281a9714031502143509840974021303210a175917482739173217380735073a7815471437132717031))).map Grid.toRows)
private def box35034_13_gram31_run0 : Option (Grid 11) := box35034_13_gram31_run0Rows.map Grid.ofRows
private theorem box35034_13_gram31_run0_eq : (box35034_13_gram30_left.bind (run row35034Orientation.signs 8 0xa962a952a281527195402130321092a6a296819392738273a281a9714031502143509840974021303210a175917482739173217380735073a7815471437132717031)) = box35034_13_gram31_run0 := by decide +kernel

private def box35034_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram31_run0.bind (run row35034Orientation.signs 8 0xa962a952a281527195402130321092a6a296819392738273a281a9714031502143509840974021303210a175917482739173))).map Grid.toRows)
private def box35034_13_gram31_run8 : Option (Grid 11) := box35034_13_gram31_run8Rows.map Grid.ofRows
private theorem box35034_13_gram31_run8_eq : (box35034_13_gram31_run0.bind (run row35034Orientation.signs 8 0xa962a952a281527195402130321092a6a296819392738273a281a9714031502143509840974021303210a175917482739173)) = box35034_13_gram31_run8 := by decide +kernel

private def box35034_13_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram31_run8.bind (run row35034Orientation.signs 8 0xa962a952a281527195402130321092a6a296819392738273a281a971403150214350))).map Grid.toRows)
private def box35034_13_gram31_run16 : Option (Grid 11) := box35034_13_gram31_run16Rows.map Grid.ofRows
private theorem box35034_13_gram31_run16_eq : (box35034_13_gram31_run8.bind (run row35034Orientation.signs 8 0xa962a952a281527195402130321092a6a296819392738273a281a971403150214350)) = box35034_13_gram31_run16 := by decide +kernel

private def box35034_13_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram31_run16.bind (run row35034Orientation.signs 8 0xa962a952a281527195402130321092a6a296))).map Grid.toRows)
private def box35034_13_gram31_run24 : Option (Grid 11) := box35034_13_gram31_run24Rows.map Grid.ofRows
private theorem box35034_13_gram31_run24_eq : (box35034_13_gram31_run16.bind (run row35034Orientation.signs 8 0xa962a952a281527195402130321092a6a296)) = box35034_13_gram31_run24 := by decide +kernel

private def box35034_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram31_run24.bind (run row35034Orientation.signs 1 0xa962))).map Grid.toRows)
private def box35034_13_gram31_run32 : Option (Grid 11) := box35034_13_gram31_run32Rows.map Grid.ofRows
private theorem box35034_13_gram31_run32_eq : (box35034_13_gram31_run24.bind (run row35034Orientation.signs 1 0xa962)) = box35034_13_gram31_run32 := by decide +kernel

private theorem box35034_13_gram31_run : box35034_13_gram30_left.bind (run row35034Orientation.signs 33 0xa962a952a281527195402130321092a6a296819392738273a281a9714031502143509840974021303210a175917482739173217380735073a7815471437132717031) = box35034_13_gram31_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0xa962a952a281527195402130321092a6a296819392738273a281a9714031502143509840974021303210a175917482739173217380735073a7815471437132717031 box35034_13_gram31_run0_eq (run_from_eq row35034Orientation.signs 8 17 0xa962a952a281527195402130321092a6a296819392738273a281a9714031502143509840974021303210a175917482739173 box35034_13_gram31_run8_eq (run_from_eq row35034Orientation.signs 8 9 0xa962a952a281527195402130321092a6a296819392738273a281a971403150214350 box35034_13_gram31_run16_eq (run_from_eq row35034Orientation.signs 8 1 0xa962a952a281527195402130321092a6a296 box35034_13_gram31_run24_eq (box35034_13_gram31_run32_eq))))

def box35034_13_gram31 : Tree 11 := .close 33 0xa962a952a281527195402130321092a6a296819392738273a281a9714031502143509840974021303210a175917482739173217380735073a7815471437132717031
private theorem box35034_13_gram31_checked : box35034_13_gram31.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram31_run (by decide +kernel)

private def box35034_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram30_right.bind (run row35034Orientation.signs 8 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210a785a1758573a7818541534140312180817380739143a152a281547143717031))).map Grid.toRows)
private def box35034_13_gram32_run0 : Option (Grid 11) := box35034_13_gram32_run0Rows.map Grid.ofRows
private theorem box35034_13_gram32_run0_eq : (box35034_13_gram30_right.bind (run row35034Orientation.signs 8 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210a785a1758573a7818541534140312180817380739143a152a281547143717031)) = box35034_13_gram32_run0 := by decide +kernel

private def box35034_13_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram32_run0.bind (run row35034Orientation.signs 8 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210a785a1758573a7818541534140312180))).map Grid.toRows)
private def box35034_13_gram32_run8 : Option (Grid 11) := box35034_13_gram32_run8Rows.map Grid.ofRows
private theorem box35034_13_gram32_run8_eq : (box35034_13_gram32_run0.bind (run row35034Orientation.signs 8 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210a785a1758573a7818541534140312180)) = box35034_13_gram32_run8 := by decide +kernel

private def box35034_13_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram32_run8.bind (run row35034Orientation.signs 8 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210))).map Grid.toRows)
private def box35034_13_gram32_run16 : Option (Grid 11) := box35034_13_gram32_run16Rows.map Grid.ofRows
private theorem box35034_13_gram32_run16_eq : (box35034_13_gram32_run8.bind (run row35034Orientation.signs 8 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210)) = box35034_13_gram32_run16 := by decide +kernel

private def box35034_13_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram32_run16.bind (run row35034Orientation.signs 8 0x917491545493975395a2a962a952a2812130329792a6a296a1759273))).map Grid.toRows)
private def box35034_13_gram32_run24 : Option (Grid 11) := box35034_13_gram32_run24Rows.map Grid.ofRows
private theorem box35034_13_gram32_run24_eq : (box35034_13_gram32_run16.bind (run row35034Orientation.signs 8 0x917491545493975395a2a962a952a2812130329792a6a296a1759273)) = box35034_13_gram32_run24 := by decide +kernel

private def box35034_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram32_run24.bind (run row35034Orientation.signs 6 0x917491545493975395a2a962))).map Grid.toRows)
private def box35034_13_gram32_run32 : Option (Grid 11) := box35034_13_gram32_run32Rows.map Grid.ofRows
private theorem box35034_13_gram32_run32_eq : (box35034_13_gram32_run24.bind (run row35034Orientation.signs 6 0x917491545493975395a2a962)) = box35034_13_gram32_run32 := by decide +kernel

private theorem box35034_13_gram32_run : box35034_13_gram30_right.bind (run row35034Orientation.signs 38 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210a785a1758573a7818541534140312180817380739143a152a281547143717031) = box35034_13_gram32_run32 :=
  run_from_eq row35034Orientation.signs 8 30 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210a785a1758573a7818541534140312180817380739143a152a281547143717031 box35034_13_gram32_run0_eq (run_from_eq row35034Orientation.signs 8 22 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210a785a1758573a7818541534140312180 box35034_13_gram32_run8_eq (run_from_eq row35034Orientation.signs 8 14 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210 box35034_13_gram32_run16_eq (run_from_eq row35034Orientation.signs 8 6 0x917491545493975395a2a962a952a2812130329792a6a296a1759273 box35034_13_gram32_run24_eq (box35034_13_gram32_run32_eq))))

def box35034_13_gram32 : Tree 11 := .close 38 0x917491545493975395a2a962a952a2812130329792a6a296a175927382735273a781a281a971974095403210a785a1758573a7818541534140312180817380739143a152a281547143717031
private theorem box35034_13_gram32_checked : box35034_13_gram32.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram32_run (by decide +kernel)

def box35034_13_gram30 : Tree 11 := .split 15 0x321082732130321021303210435021303210a78595738573917321733271 1 7 (-113591201807177) box35034_13_gram31 box35034_13_gram32
private theorem box35034_13_gram30_checked : box35034_13_gram30.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram30_run box35034_13_gram30_left_eq box35034_13_gram30_right_eq box35034_13_gram31_checked box35034_13_gram32_checked

def box35034_13_gram26 : Tree 11 := .split 2 0x85415471 3 7 (63091335612381) box35034_13_gram27 box35034_13_gram30
private theorem box35034_13_gram26_checked : box35034_13_gram26.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram26_run box35034_13_gram26_left_eq box35034_13_gram26_right_eq box35034_13_gram27_checked box35034_13_gram30_checked

def box35034_13_gram24 : Tree 11 := .split 1 0x9573 1 7 (-125969007956764) box35034_13_gram25 box35034_13_gram26
private theorem box35034_13_gram24_checked : box35034_13_gram24.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram24_run box35034_13_gram24_left_eq box35034_13_gram24_right_eq box35034_13_gram25_checked box35034_13_gram26_checked

def box35034_13_gram8 : Tree 11 := .split 4 0xa175957454719741 3 7 (42791205895217) box35034_13_gram9 box35034_13_gram24
private theorem box35034_13_gram8_checked : box35034_13_gram8.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram8_run box35034_13_gram8_left_eq box35034_13_gram8_right_eq box35034_13_gram9_checked box35034_13_gram24_checked

def box35034_13_gram2 : Tree 11 := .split 0 0x0 1 7 (-150724620255938) box35034_13_gram3 box35034_13_gram8
private theorem box35034_13_gram2_checked : box35034_13_gram2.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram2_run box35034_13_gram2_left_eq box35034_13_gram2_right_eq box35034_13_gram3_checked box35034_13_gram8_checked

private def box35034_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram1_right.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a2814081703185217321213032108193827391738073713270327031732198402130321080737031732171302130a1759574327197317031))).map Grid.toRows)
private def box35034_13_gram33_run0 : Option (Grid 11) := box35034_13_gram33_run0Rows.map Grid.ofRows
private theorem box35034_13_gram33_run0_eq : (box35034_13_gram1_right.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a2814081703185217321213032108193827391738073713270327031732198402130321080737031732171302130a1759574327197317031)) = box35034_13_gram33_run0 := by decide +kernel

private def box35034_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram33_run0.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a2814081703185217321213032108193827391738073713270327031732198402130321080737031))).map Grid.toRows)
private def box35034_13_gram33_run8 : Option (Grid 11) := box35034_13_gram33_run8Rows.map Grid.ofRows
private theorem box35034_13_gram33_run8_eq : (box35034_13_gram33_run0.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a2814081703185217321213032108193827391738073713270327031732198402130321080737031)) = box35034_13_gram33_run8 := by decide +kernel

private def box35034_13_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram33_run8.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a28140817031852173212130321081938273917380737132))).map Grid.toRows)
private def box35034_13_gram33_run16 : Option (Grid 11) := box35034_13_gram33_run16Rows.map Grid.ofRows
private theorem box35034_13_gram33_run16_eq : (box35034_13_gram33_run8.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a28140817031852173212130321081938273917380737132)) = box35034_13_gram33_run16 := by decide +kernel

private def box35034_13_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram33_run16.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a281408170318521))).map Grid.toRows)
private def box35034_13_gram33_run24 : Option (Grid 11) := box35034_13_gram33_run24Rows.map Grid.ofRows
private theorem box35034_13_gram33_run24_eq : (box35034_13_gram33_run16.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a281408170318521)) = box35034_13_gram33_run24 := by decide +kernel

private def box35034_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram33_run24.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a17582739173))).map Grid.toRows)
private def box35034_13_gram33_run32 : Option (Grid 11) := box35034_13_gram33_run32Rows.map Grid.ofRows
private theorem box35034_13_gram33_run32_eq : (box35034_13_gram33_run24.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a17582739173)) = box35034_13_gram33_run32 := by decide +kernel

private def box35034_13_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram33_run32.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a9715471852173215021))).map Grid.toRows)
private def box35034_13_gram33_run40 : Option (Grid 11) := box35034_13_gram33_run40Rows.map Grid.ofRows
private theorem box35034_13_gram33_run40_eq : (box35034_13_gram33_run32.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a9715471852173215021)) = box35034_13_gram33_run40 := by decide +kernel

private def box35034_13_gram33_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram33_run40.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132))).map Grid.toRows)
private def box35034_13_gram33_run48 : Option (Grid 11) := box35034_13_gram33_run48Rows.map Grid.ofRows
private theorem box35034_13_gram33_run48_eq : (box35034_13_gram33_run40.bind (run row35034Orientation.signs 8 0xa962a952a281a9219540528792a6a296a1759283957382738132)) = box35034_13_gram33_run48 := by decide +kernel

private def box35034_13_gram33_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram33_run48.bind (run row35034Orientation.signs 5 0xa962a952a281a9219540))).map Grid.toRows)
private def box35034_13_gram33_run56 : Option (Grid 11) := box35034_13_gram33_run56Rows.map Grid.ofRows
private theorem box35034_13_gram33_run56_eq : (box35034_13_gram33_run48.bind (run row35034Orientation.signs 5 0xa962a952a281a9219540)) = box35034_13_gram33_run56 := by decide +kernel

private theorem box35034_13_gram33_run : box35034_13_gram1_right.bind (run row35034Orientation.signs 61 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a2814081703185217321213032108193827391738073713270327031732198402130321080737031732171302130a1759574327197317031) = box35034_13_gram33_run56 :=
  run_from_eq row35034Orientation.signs 8 53 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a2814081703185217321213032108193827391738073713270327031732198402130321080737031732171302130a1759574327197317031 box35034_13_gram33_run0_eq (run_from_eq row35034Orientation.signs 8 45 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a2814081703185217321213032108193827391738073713270327031732198402130321080737031 box35034_13_gram33_run8_eq (run_from_eq row35034Orientation.signs 8 37 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a28140817031852173212130321081938273917380737132 box35034_13_gram33_run16_eq (run_from_eq row35034Orientation.signs 8 29 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a281408170318521 box35034_13_gram33_run24_eq (run_from_eq row35034Orientation.signs 8 21 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a17582739173 box35034_13_gram33_run32_eq (run_from_eq row35034Orientation.signs 8 13 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a9715471852173215021 box35034_13_gram33_run40_eq (run_from_eq row35034Orientation.signs 8 5 0xa962a952a281a9219540528792a6a296a1759283957382738132 box35034_13_gram33_run48_eq (box35034_13_gram33_run56_eq)))))))

def box35034_13_gram33 : Tree 11 := .close 61 0xa962a952a281a9219540528792a6a296a1759283957382738132a781a2814081a97154718521732150219840974021303210a785a175827391738073a15281327132a2814081703185217321213032108193827391738073713270327031732198402130321080737031732171302130a1759574327197317031
private theorem box35034_13_gram33_checked : box35034_13_gram33.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram33_run (by decide +kernel)

def box35034_13_gram1 : Tree 11 := .split 3 0x9174a7818271 3 7 (83391465329545) box35034_13_gram2 box35034_13_gram33
private theorem box35034_13_gram1_checked : box35034_13_gram1.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram1_run box35034_13_gram1_left_eq box35034_13_gram1_right_eq box35034_13_gram2_checked box35034_13_gram33_checked

private def box35034_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram0_right.bind (run row35034Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box35034_13_gram34_run0 : Option (Grid 11) := box35034_13_gram34_run0Rows.map Grid.ofRows
private theorem box35034_13_gram34_run0_eq : (box35034_13_gram0_right.bind (run row35034Orientation.signs 2 0x95415471)) = box35034_13_gram34_run0 := by decide +kernel

private theorem box35034_13_gram34_run : box35034_13_gram0_right.bind (run row35034Orientation.signs 2 0x95415471) = box35034_13_gram34_run0 :=
  box35034_13_gram34_run0_eq

private def box35034_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram34_run0 0 0 3 7 (101213395657588) false).map Grid.toRows)
private def box35034_13_gram34_left : Option (Grid 11) := box35034_13_gram34_leftRows.map Grid.ofRows
private theorem box35034_13_gram34_left_eq : splitChild? row35034Orientation.signs box35034_13_gram34_run0 0 0 3 7 (101213395657588) false = box35034_13_gram34_left := by decide +kernel

private def box35034_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram34_run0 0 0 3 7 (101213395657588) true).map Grid.toRows)
private def box35034_13_gram34_right : Option (Grid 11) := box35034_13_gram34_rightRows.map Grid.ofRows
private theorem box35034_13_gram34_right_eq : splitChild? row35034Orientation.signs box35034_13_gram34_run0 0 0 3 7 (101213395657588) true = box35034_13_gram34_right := by decide +kernel

private theorem box35034_13_gram35_run : box35034_13_gram34_left.bind (run row35034Orientation.signs 0 0x0) = box35034_13_gram34_left :=
  run_from_zero row35034Orientation.signs 0 box35034_13_gram34_left

private def box35034_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram34_left 0 0 1 7 (-51702171059240) false).map Grid.toRows)
private def box35034_13_gram35_left : Option (Grid 11) := box35034_13_gram35_leftRows.map Grid.ofRows
private theorem box35034_13_gram35_left_eq : splitChild? row35034Orientation.signs box35034_13_gram34_left 0 0 1 7 (-51702171059240) false = box35034_13_gram35_left := by decide +kernel

private def box35034_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram34_left 0 0 1 7 (-51702171059240) true).map Grid.toRows)
private def box35034_13_gram35_right : Option (Grid 11) := box35034_13_gram35_rightRows.map Grid.ofRows
private theorem box35034_13_gram35_right_eq : splitChild? row35034Orientation.signs box35034_13_gram34_left 0 0 1 7 (-51702171059240) true = box35034_13_gram35_right := by decide +kernel

private def box35034_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram35_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_13_gram36_run0 : Option (Grid 11) := box35034_13_gram36_run0Rows.map Grid.ofRows
private theorem box35034_13_gram36_run0_eq : (box35034_13_gram35_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_13_gram36_run0 := by decide +kernel

private theorem box35034_13_gram36_run : box35034_13_gram35_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_13_gram36_run0 :=
  box35034_13_gram36_run0_eq

private def box35034_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram36_run0 0 0 3 7 (51702171059239) false).map Grid.toRows)
private def box35034_13_gram36_left : Option (Grid 11) := box35034_13_gram36_leftRows.map Grid.ofRows
private theorem box35034_13_gram36_left_eq : splitChild? row35034Orientation.signs box35034_13_gram36_run0 0 0 3 7 (51702171059239) false = box35034_13_gram36_left := by decide +kernel

private def box35034_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram36_run0 0 0 3 7 (51702171059239) true).map Grid.toRows)
private def box35034_13_gram36_right : Option (Grid 11) := box35034_13_gram36_rightRows.map Grid.ofRows
private theorem box35034_13_gram36_right_eq : splitChild? row35034Orientation.signs box35034_13_gram36_run0 0 0 3 7 (51702171059239) true = box35034_13_gram36_right := by decide +kernel

private def box35034_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram36_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_13_gram37_run0 : Option (Grid 11) := box35034_13_gram37_run0Rows.map Grid.ofRows
private theorem box35034_13_gram37_run0_eq : (box35034_13_gram36_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_13_gram37_run0 := by decide +kernel

private theorem box35034_13_gram37_run : box35034_13_gram36_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_13_gram37_run0 :=
  box35034_13_gram37_run0_eq

private def box35034_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram37_run0 0 0 1 7 (-76457783358415) false).map Grid.toRows)
private def box35034_13_gram37_left : Option (Grid 11) := box35034_13_gram37_leftRows.map Grid.ofRows
private theorem box35034_13_gram37_left_eq : splitChild? row35034Orientation.signs box35034_13_gram37_run0 0 0 1 7 (-76457783358415) false = box35034_13_gram37_left := by decide +kernel

private def box35034_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram37_run0 0 0 1 7 (-76457783358415) true).map Grid.toRows)
private def box35034_13_gram37_right : Option (Grid 11) := box35034_13_gram37_rightRows.map Grid.ofRows
private theorem box35034_13_gram37_right_eq : splitChild? row35034Orientation.signs box35034_13_gram37_run0 0 0 1 7 (-76457783358415) true = box35034_13_gram37_right := by decide +kernel

private def box35034_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram37_left.bind (run row35034Orientation.signs 2 0xa7815471))).map Grid.toRows)
private def box35034_13_gram38_run0 : Option (Grid 11) := box35034_13_gram38_run0Rows.map Grid.ofRows
private theorem box35034_13_gram38_run0_eq : (box35034_13_gram37_left.bind (run row35034Orientation.signs 2 0xa7815471)) = box35034_13_gram38_run0 := by decide +kernel

private theorem box35034_13_gram38_run : box35034_13_gram37_left.bind (run row35034Orientation.signs 2 0xa7815471) = box35034_13_gram38_run0 :=
  box35034_13_gram38_run0_eq

private def box35034_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram38_run0 0 0 3 7 (26946558760064) false).map Grid.toRows)
private def box35034_13_gram38_left : Option (Grid 11) := box35034_13_gram38_leftRows.map Grid.ofRows
private theorem box35034_13_gram38_left_eq : splitChild? row35034Orientation.signs box35034_13_gram38_run0 0 0 3 7 (26946558760064) false = box35034_13_gram38_left := by decide +kernel

private def box35034_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram38_run0 0 0 3 7 (26946558760064) true).map Grid.toRows)
private def box35034_13_gram38_right : Option (Grid 11) := box35034_13_gram38_rightRows.map Grid.ofRows
private theorem box35034_13_gram38_right_eq : splitChild? row35034Orientation.signs box35034_13_gram38_run0 0 0 3 7 (26946558760064) true = box35034_13_gram38_right := by decide +kernel

private def box35034_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram38_left.bind (run row35034Orientation.signs 8 0x2130a052a781a1523250a475527321733250a7858571504140314371))).map Grid.toRows)
private def box35034_13_gram39_run0 : Option (Grid 11) := box35034_13_gram39_run0Rows.map Grid.ofRows
private theorem box35034_13_gram39_run0_eq : (box35034_13_gram38_left.bind (run row35034Orientation.signs 8 0x2130a052a781a1523250a475527321733250a7858571504140314371)) = box35034_13_gram39_run0 := by decide +kernel

private def box35034_13_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram39_run0.bind (run row35034Orientation.signs 6 0x2130a052a781a1523250a475))).map Grid.toRows)
private def box35034_13_gram39_run8 : Option (Grid 11) := box35034_13_gram39_run8Rows.map Grid.ofRows
private theorem box35034_13_gram39_run8_eq : (box35034_13_gram39_run0.bind (run row35034Orientation.signs 6 0x2130a052a781a1523250a475)) = box35034_13_gram39_run8 := by decide +kernel

private theorem box35034_13_gram39_run : box35034_13_gram38_left.bind (run row35034Orientation.signs 14 0x2130a052a781a1523250a475527321733250a7858571504140314371) = box35034_13_gram39_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0x2130a052a781a1523250a475527321733250a7858571504140314371 box35034_13_gram39_run0_eq (box35034_13_gram39_run8_eq)

private def box35034_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram39_run8 0 0 1 7 (-88835589508002) false).map Grid.toRows)
private def box35034_13_gram39_left : Option (Grid 11) := box35034_13_gram39_leftRows.map Grid.ofRows
private theorem box35034_13_gram39_left_eq : splitChild? row35034Orientation.signs box35034_13_gram39_run8 0 0 1 7 (-88835589508002) false = box35034_13_gram39_left := by decide +kernel

private def box35034_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram39_run8 0 0 1 7 (-88835589508002) true).map Grid.toRows)
private def box35034_13_gram39_right : Option (Grid 11) := box35034_13_gram39_rightRows.map Grid.ofRows
private theorem box35034_13_gram39_right_eq : splitChild? row35034Orientation.signs box35034_13_gram39_run8 0 0 1 7 (-88835589508002) true = box35034_13_gram39_right := by decide +kernel

private def box35034_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram39_left.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250984097409540a785a475a175527380739143a781857154715371437197417031))).map Grid.toRows)
private def box35034_13_gram40_run0 : Option (Grid 11) := box35034_13_gram40_run0Rows.map Grid.ofRows
private theorem box35034_13_gram40_run0_eq : (box35034_13_gram39_left.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250984097409540a785a475a175527380739143a781857154715371437197417031)) = box35034_13_gram40_run0 := by decide +kernel

private def box35034_13_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram40_run0.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250984097409540a785a475a17552738073))).map Grid.toRows)
private def box35034_13_gram40_run8 : Option (Grid 11) := box35034_13_gram40_run8Rows.map Grid.ofRows
private theorem box35034_13_gram40_run8_eq : (box35034_13_gram40_run0.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250984097409540a785a475a17552738073)) = box35034_13_gram40_run8 := by decide +kernel

private def box35034_13_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram40_run8.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250))).map Grid.toRows)
private def box35034_13_gram40_run16 : Option (Grid 11) := box35034_13_gram40_run16Rows.map Grid.ofRows
private theorem box35034_13_gram40_run16_eq : (box35034_13_gram40_run8.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250)) = box35034_13_gram40_run16 := by decide +kernel

private def box35034_13_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram40_run16.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296))).map Grid.toRows)
private def box35034_13_gram40_run24 : Option (Grid 11) := box35034_13_gram40_run24Rows.map Grid.ofRows
private theorem box35034_13_gram40_run24_eq : (box35034_13_gram40_run16.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296)) = box35034_13_gram40_run24 := by decide +kernel

private def box35034_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram40_run24.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253))).map Grid.toRows)
private def box35034_13_gram40_run32 : Option (Grid 11) := box35034_13_gram40_run32Rows.map Grid.ofRows
private theorem box35034_13_gram40_run32_eq : (box35034_13_gram40_run24.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253)) = box35034_13_gram40_run32 := by decide +kernel

private def box35034_13_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram40_run32.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540))).map Grid.toRows)
private def box35034_13_gram40_run40 : Option (Grid 11) := box35034_13_gram40_run40Rows.map Grid.ofRows
private theorem box35034_13_gram40_run40_eq : (box35034_13_gram40_run32.bind (run row35034Orientation.signs 8 0x906550a4a0846593905365a260a250a295626352a052a49032509540)) = box35034_13_gram40_run40 := by decide +kernel

private def box35034_13_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram40_run40.bind (run row35034Orientation.signs 6 0x906550a4a0846593905365a2))).map Grid.toRows)
private def box35034_13_gram40_run48 : Option (Grid 11) := box35034_13_gram40_run48Rows.map Grid.ofRows
private theorem box35034_13_gram40_run48_eq : (box35034_13_gram40_run40.bind (run row35034Orientation.signs 6 0x906550a4a0846593905365a2)) = box35034_13_gram40_run48 := by decide +kernel

private theorem box35034_13_gram40_run : box35034_13_gram39_left.bind (run row35034Orientation.signs 54 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250984097409540a785a475a175527380739143a781857154715371437197417031) = box35034_13_gram40_run48 :=
  run_from_eq row35034Orientation.signs 8 46 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250984097409540a785a475a175527380739143a781857154715371437197417031 box35034_13_gram40_run0_eq (run_from_eq row35034Orientation.signs 8 38 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250984097409540a785a475a17552738073 box35034_13_gram40_run8_eq (run_from_eq row35034Orientation.signs 8 30 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250 box35034_13_gram40_run16_eq (run_from_eq row35034Orientation.signs 8 22 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296 box35034_13_gram40_run24_eq (run_from_eq row35034Orientation.signs 8 14 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253 box35034_13_gram40_run32_eq (run_from_eq row35034Orientation.signs 8 6 0x906550a4a0846593905365a260a250a295626352a052a49032509540 box35034_13_gram40_run40_eq (box35034_13_gram40_run48_eq))))))

def box35034_13_gram40 : Tree 11 := .close 54 0x906550a4a0846593905365a260a250a295626352a052a49032509540652092a6a2966095a983a08352739253905365a2a452a352a05232509540a296a48552739253a9715341504140313250984097409540a785a475a175527380739143a781857154715371437197417031
private theorem box35034_13_gram40_checked : box35034_13_gram40.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram40_run (by decide +kernel)

private def box35034_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram39_right.bind (run row35034Orientation.signs 8 0x95629532325092a6a9835273925365a2a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031))).map Grid.toRows)
private def box35034_13_gram41_run0 : Option (Grid 11) := box35034_13_gram41_run0Rows.map Grid.ofRows
private theorem box35034_13_gram41_run0_eq : (box35034_13_gram39_right.bind (run row35034Orientation.signs 8 0x95629532325092a6a9835273925365a2a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031)) = box35034_13_gram41_run0 := by decide +kernel

private def box35034_13_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram41_run0.bind (run row35034Orientation.signs 8 0x95629532325092a6a9835273925365a2a352325098409540a2965273925390538471534150414031a94095403210))).map Grid.toRows)
private def box35034_13_gram41_run8 : Option (Grid 11) := box35034_13_gram41_run8Rows.map Grid.ofRows
private theorem box35034_13_gram41_run8_eq : (box35034_13_gram41_run0.bind (run row35034Orientation.signs 8 0x95629532325092a6a9835273925365a2a352325098409540a2965273925390538471534150414031a94095403210)) = box35034_13_gram41_run8 := by decide +kernel

private def box35034_13_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram41_run8.bind (run row35034Orientation.signs 8 0x95629532325092a6a9835273925365a2a352325098409540a29652739253))).map Grid.toRows)
private def box35034_13_gram41_run16 : Option (Grid 11) := box35034_13_gram41_run16Rows.map Grid.ofRows
private theorem box35034_13_gram41_run16_eq : (box35034_13_gram41_run8.bind (run row35034Orientation.signs 8 0x95629532325092a6a9835273925365a2a352325098409540a29652739253)) = box35034_13_gram41_run16 := by decide +kernel

private def box35034_13_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram41_run16.bind (run row35034Orientation.signs 7 0x95629532325092a6a98352739253))).map Grid.toRows)
private def box35034_13_gram41_run24 : Option (Grid 11) := box35034_13_gram41_run24Rows.map Grid.ofRows
private theorem box35034_13_gram41_run24_eq : (box35034_13_gram41_run16.bind (run row35034Orientation.signs 7 0x95629532325092a6a98352739253)) = box35034_13_gram41_run24 := by decide +kernel

private theorem box35034_13_gram41_run : box35034_13_gram39_right.bind (run row35034Orientation.signs 31 0x95629532325092a6a9835273925365a2a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031) = box35034_13_gram41_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0x95629532325092a6a9835273925365a2a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031 box35034_13_gram41_run0_eq (run_from_eq row35034Orientation.signs 8 15 0x95629532325092a6a9835273925365a2a352325098409540a2965273925390538471534150414031a94095403210 box35034_13_gram41_run8_eq (run_from_eq row35034Orientation.signs 8 7 0x95629532325092a6a9835273925365a2a352325098409540a29652739253 box35034_13_gram41_run16_eq (box35034_13_gram41_run24_eq)))

def box35034_13_gram41 : Tree 11 := .close 31 0x95629532325092a6a9835273925365a2a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031
private theorem box35034_13_gram41_checked : box35034_13_gram41.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram41_run (by decide +kernel)

def box35034_13_gram39 : Tree 11 := .split 14 0x2130a052a781a1523250a475527321733250a7858571504140314371 1 7 (-88835589508002) box35034_13_gram40 box35034_13_gram41
private theorem box35034_13_gram39_checked : box35034_13_gram39.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram39_run box35034_13_gram39_left_eq box35034_13_gram39_right_eq box35034_13_gram40_checked box35034_13_gram41_checked

private def box35034_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram38_right.bind (run row35034Orientation.signs 2 0x53414371))).map Grid.toRows)
private def box35034_13_gram42_run0 : Option (Grid 11) := box35034_13_gram42_run0Rows.map Grid.ofRows
private theorem box35034_13_gram42_run0_eq : (box35034_13_gram38_right.bind (run row35034Orientation.signs 2 0x53414371)) = box35034_13_gram42_run0 := by decide +kernel

private theorem box35034_13_gram42_run : box35034_13_gram38_right.bind (run row35034Orientation.signs 2 0x53414371) = box35034_13_gram42_run0 :=
  box35034_13_gram42_run0_eq

private def box35034_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram42_run0 0 0 3 7 (39324364909651) false).map Grid.toRows)
private def box35034_13_gram42_left : Option (Grid 11) := box35034_13_gram42_leftRows.map Grid.ofRows
private theorem box35034_13_gram42_left_eq : splitChild? row35034Orientation.signs box35034_13_gram42_run0 0 0 3 7 (39324364909651) false = box35034_13_gram42_left := by decide +kernel

private def box35034_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram42_run0 0 0 3 7 (39324364909651) true).map Grid.toRows)
private def box35034_13_gram42_right : Option (Grid 11) := box35034_13_gram42_rightRows.map Grid.ofRows
private theorem box35034_13_gram42_right_eq : splitChild? row35034Orientation.signs box35034_13_gram42_run0 0 0 3 7 (39324364909651) true = box35034_13_gram42_right := by decide +kernel

private def box35034_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram42_left.bind (run row35034Orientation.signs 8 0x805385a2a296a983a352a296a940a475a084a0839253a781a48198409540a475a17582735273504140313270a387a7858573807343717031))).map Grid.toRows)
private def box35034_13_gram43_run0 : Option (Grid 11) := box35034_13_gram43_run0Rows.map Grid.ofRows
private theorem box35034_13_gram43_run0_eq : (box35034_13_gram42_left.bind (run row35034Orientation.signs 8 0x805385a2a296a983a352a296a940a475a084a0839253a781a48198409540a475a17582735273504140313270a387a7858573807343717031)) = box35034_13_gram43_run0 := by decide +kernel

private def box35034_13_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram43_run0.bind (run row35034Orientation.signs 8 0x805385a2a296a983a352a296a940a475a084a0839253a781a48198409540a475a175827352735041))).map Grid.toRows)
private def box35034_13_gram43_run8 : Option (Grid 11) := box35034_13_gram43_run8Rows.map Grid.ofRows
private theorem box35034_13_gram43_run8_eq : (box35034_13_gram43_run0.bind (run row35034Orientation.signs 8 0x805385a2a296a983a352a296a940a475a084a0839253a781a48198409540a475a175827352735041)) = box35034_13_gram43_run8 := by decide +kernel

private def box35034_13_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram43_run8.bind (run row35034Orientation.signs 8 0x805385a2a296a983a352a296a940a475a084a0839253a781))).map Grid.toRows)
private def box35034_13_gram43_run16 : Option (Grid 11) := box35034_13_gram43_run16Rows.map Grid.ofRows
private theorem box35034_13_gram43_run16_eq : (box35034_13_gram43_run8.bind (run row35034Orientation.signs 8 0x805385a2a296a983a352a296a940a475a084a0839253a781)) = box35034_13_gram43_run16 := by decide +kernel

private def box35034_13_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram43_run16.bind (run row35034Orientation.signs 4 0x805385a2a296a983))).map Grid.toRows)
private def box35034_13_gram43_run24 : Option (Grid 11) := box35034_13_gram43_run24Rows.map Grid.ofRows
private theorem box35034_13_gram43_run24_eq : (box35034_13_gram43_run16.bind (run row35034Orientation.signs 4 0x805385a2a296a983)) = box35034_13_gram43_run24 := by decide +kernel

private theorem box35034_13_gram43_run : box35034_13_gram42_left.bind (run row35034Orientation.signs 28 0x805385a2a296a983a352a296a940a475a084a0839253a781a48198409540a475a17582735273504140313270a387a7858573807343717031) = box35034_13_gram43_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0x805385a2a296a983a352a296a940a475a084a0839253a781a48198409540a475a17582735273504140313270a387a7858573807343717031 box35034_13_gram43_run0_eq (run_from_eq row35034Orientation.signs 8 12 0x805385a2a296a983a352a296a940a475a084a0839253a781a48198409540a475a175827352735041 box35034_13_gram43_run8_eq (run_from_eq row35034Orientation.signs 8 4 0x805385a2a296a983a352a296a940a475a084a0839253a781 box35034_13_gram43_run16_eq (box35034_13_gram43_run24_eq)))

def box35034_13_gram43 : Tree 11 := .close 28 0x805385a2a296a983a352a296a940a475a084a0839253a781a48198409540a475a17582735273504140313270a387a7858573807343717031
private theorem box35034_13_gram43_checked : box35034_13_gram43.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram43_run (by decide +kernel)

private def box35034_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram42_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a1759083857382735273217353414031327098409540a387a785857381738073507343717031))).map Grid.toRows)
private def box35034_13_gram44_run0 : Option (Grid 11) := box35034_13_gram44_run0Rows.map Grid.ofRows
private theorem box35034_13_gram44_run0_eq : (box35034_13_gram42_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a1759083857382735273217353414031327098409540a387a785857381738073507343717031)) = box35034_13_gram44_run0 := by decide +kernel

private def box35034_13_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram44_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a1759083857382735273217353414031327098409540))).map Grid.toRows)
private def box35034_13_gram44_run8 : Option (Grid 11) := box35034_13_gram44_run8Rows.map Grid.ofRows
private theorem box35034_13_gram44_run8_eq : (box35034_13_gram44_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a1759083857382735273217353414031327098409540)) = box35034_13_gram44_run8 := by decide +kernel

private def box35034_13_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram44_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a17590838573))).map Grid.toRows)
private def box35034_13_gram44_run16 : Option (Grid 11) := box35034_13_gram44_run16Rows.map Grid.ofRows
private theorem box35034_13_gram44_run16_eq : (box35034_13_gram44_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a17590838573)) = box35034_13_gram44_run16 := by decide +kernel

private def box35034_13_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram44_run16.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253))).map Grid.toRows)
private def box35034_13_gram44_run24 : Option (Grid 11) := box35034_13_gram44_run24Rows.map Grid.ofRows
private theorem box35034_13_gram44_run24_eq : (box35034_13_gram44_run16.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253)) = box35034_13_gram44_run24 := by decide +kernel

private def box35034_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram44_run24.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a152))).map Grid.toRows)
private def box35034_13_gram44_run32 : Option (Grid 11) := box35034_13_gram44_run32Rows.map Grid.ofRows
private theorem box35034_13_gram44_run32_eq : (box35034_13_gram44_run24.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a783a753a352a152)) = box35034_13_gram44_run32 := by decide +kernel

private def box35034_13_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram44_run32.bind (run row35034Orientation.signs 1 0x21a8))).map Grid.toRows)
private def box35034_13_gram44_run40 : Option (Grid 11) := box35034_13_gram44_run40Rows.map Grid.ofRows
private theorem box35034_13_gram44_run40_eq : (box35034_13_gram44_run32.bind (run row35034Orientation.signs 1 0x21a8)) = box35034_13_gram44_run40 := by decide +kernel

private theorem box35034_13_gram44_run : box35034_13_gram42_right.bind (run row35034Orientation.signs 41 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a1759083857382735273217353414031327098409540a387a785857381738073507343717031) = box35034_13_gram44_run40 :=
  run_from_eq row35034Orientation.signs 8 33 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a1759083857382735273217353414031327098409540a387a785857381738073507343717031 box35034_13_gram44_run0_eq (run_from_eq row35034Orientation.signs 8 25 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a1759083857382735273217353414031327098409540 box35034_13_gram44_run8_eq (run_from_eq row35034Orientation.signs 8 17 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a17590838573 box35034_13_gram44_run16_eq (run_from_eq row35034Orientation.signs 8 9 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253 box35034_13_gram44_run24_eq (run_from_eq row35034Orientation.signs 8 1 0x21a821a7a296a175a983a783a753a352a152 box35034_13_gram44_run32_eq (box35034_13_gram44_run40_eq)))))

def box35034_13_gram44 : Tree 11 := .close 41 0x21a821a7a296a175a983a783a753a352a15292a6a296a940a475a375a084a0839253a781a481a785a285a475a1759083857382735273217353414031327098409540a387a785857381738073507343717031
private theorem box35034_13_gram44_checked : box35034_13_gram44.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram44_run (by decide +kernel)

def box35034_13_gram42 : Tree 11 := .split 2 0x53414371 3 7 (39324364909651) box35034_13_gram43 box35034_13_gram44
private theorem box35034_13_gram42_checked : box35034_13_gram42.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram42_run box35034_13_gram42_left_eq box35034_13_gram42_right_eq box35034_13_gram43_checked box35034_13_gram44_checked

def box35034_13_gram38 : Tree 11 := .split 2 0xa7815471 3 7 (26946558760064) box35034_13_gram39 box35034_13_gram42
private theorem box35034_13_gram38_checked : box35034_13_gram38.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram38_run box35034_13_gram38_left_eq box35034_13_gram38_right_eq box35034_13_gram39_checked box35034_13_gram42_checked

private def box35034_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram37_right.bind (run row35034Orientation.signs 8 0x2130a475a1522173a781325050414031a78550738571547143717031))).map Grid.toRows)
private def box35034_13_gram45_run0 : Option (Grid 11) := box35034_13_gram45_run0Rows.map Grid.ofRows
private theorem box35034_13_gram45_run0_eq : (box35034_13_gram37_right.bind (run row35034Orientation.signs 8 0x2130a475a1522173a781325050414031a78550738571547143717031)) = box35034_13_gram45_run0 := by decide +kernel

private def box35034_13_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram45_run0.bind (run row35034Orientation.signs 6 0x2130a475a1522173a7813250))).map Grid.toRows)
private def box35034_13_gram45_run8 : Option (Grid 11) := box35034_13_gram45_run8Rows.map Grid.ofRows
private theorem box35034_13_gram45_run8_eq : (box35034_13_gram45_run0.bind (run row35034Orientation.signs 6 0x2130a475a1522173a7813250)) = box35034_13_gram45_run8 := by decide +kernel

private theorem box35034_13_gram45_run : box35034_13_gram37_right.bind (run row35034Orientation.signs 14 0x2130a475a1522173a781325050414031a78550738571547143717031) = box35034_13_gram45_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0x2130a475a1522173a781325050414031a78550738571547143717031 box35034_13_gram45_run0_eq (box35034_13_gram45_run8_eq)

private def box35034_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram45_run8 0 0 3 7 (26946558760064) false).map Grid.toRows)
private def box35034_13_gram45_left : Option (Grid 11) := box35034_13_gram45_leftRows.map Grid.ofRows
private theorem box35034_13_gram45_left_eq : splitChild? row35034Orientation.signs box35034_13_gram45_run8 0 0 3 7 (26946558760064) false = box35034_13_gram45_left := by decide +kernel

private def box35034_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram45_run8 0 0 3 7 (26946558760064) true).map Grid.toRows)
private def box35034_13_gram45_right : Option (Grid 11) := box35034_13_gram45_rightRows.map Grid.ofRows
private theorem box35034_13_gram45_right_eq : splitChild? row35034Orientation.signs box35034_13_gram45_run8 0 0 3 7 (26946558760064) true = box35034_13_gram45_right := by decide +kernel

private def box35034_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram45_left.bind (run row35034Orientation.signs 8 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031a940954021303210a475a0845273817321738073a052a7814371703121303210))).map Grid.toRows)
private def box35034_13_gram46_run0 : Option (Grid 11) := box35034_13_gram46_run0Rows.map Grid.ofRows
private theorem box35034_13_gram46_run0_eq : (box35034_13_gram45_left.bind (run row35034Orientation.signs 8 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031a940954021303210a475a0845273817321738073a052a7814371703121303210)) = box35034_13_gram46_run0 := by decide +kernel

private def box35034_13_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram46_run0.bind (run row35034Orientation.signs 8 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031a940954021303210a475a08452738173))).map Grid.toRows)
private def box35034_13_gram46_run8 : Option (Grid 11) := box35034_13_gram46_run8Rows.map Grid.ofRows
private theorem box35034_13_gram46_run8_eq : (box35034_13_gram46_run0.bind (run row35034Orientation.signs 8 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031a940954021303210a475a08452738173)) = box35034_13_gram46_run8 := by decide +kernel

private def box35034_13_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram46_run8.bind (run row35034Orientation.signs 8 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031))).map Grid.toRows)
private def box35034_13_gram46_run16 : Option (Grid 11) := box35034_13_gram46_run16Rows.map Grid.ofRows
private theorem box35034_13_gram46_run16_eq : (box35034_13_gram46_run8.bind (run row35034Orientation.signs 8 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031)) = box35034_13_gram46_run16 := by decide +kernel

private def box35034_13_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram46_run16.bind (run row35034Orientation.signs 8 0x805385a2827121303210a296a98352732173a352984021303210))).map Grid.toRows)
private def box35034_13_gram46_run24 : Option (Grid 11) := box35034_13_gram46_run24Rows.map Grid.ofRows
private theorem box35034_13_gram46_run24_eq : (box35034_13_gram46_run16.bind (run row35034Orientation.signs 8 0x805385a2827121303210a296a98352732173a352984021303210)) = box35034_13_gram46_run24 := by decide +kernel

private def box35034_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram46_run24.bind (run row35034Orientation.signs 5 0x805385a2827121303210))).map Grid.toRows)
private def box35034_13_gram46_run32 : Option (Grid 11) := box35034_13_gram46_run32Rows.map Grid.ofRows
private theorem box35034_13_gram46_run32_eq : (box35034_13_gram46_run24.bind (run row35034Orientation.signs 5 0x805385a2827121303210)) = box35034_13_gram46_run32 := by decide +kernel

private theorem box35034_13_gram46_run : box35034_13_gram45_left.bind (run row35034Orientation.signs 37 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031a940954021303210a475a0845273817321738073a052a7814371703121303210) = box35034_13_gram46_run32 :=
  run_from_eq row35034Orientation.signs 8 29 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031a940954021303210a475a0845273817321738073a052a7814371703121303210 box35034_13_gram46_run0_eq (run_from_eq row35034Orientation.signs 8 21 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031a940954021303210a475a08452738173 box35034_13_gram46_run8_eq (run_from_eq row35034Orientation.signs 8 13 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031 box35034_13_gram46_run16_eq (run_from_eq row35034Orientation.signs 8 5 0x805385a2827121303210a296a98352732173a352984021303210 box35034_13_gram46_run24_eq (box35034_13_gram46_run32_eq))))

def box35034_13_gram46 : Tree 11 := .close 37 0x805385a2827121303210a296a98352732173a352984021303210a2968273527321739253857153414031a940954021303210a475a0845273817321738073a052a7814371703121303210
private theorem box35034_13_gram46_checked : box35034_13_gram46.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram46_run (by decide +kernel)

private theorem box35034_13_gram47_run : box35034_13_gram45_right.bind (run row35034Orientation.signs 0 0x0) = box35034_13_gram45_right :=
  run_from_zero row35034Orientation.signs 0 box35034_13_gram45_right

private def box35034_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram45_right 0 0 1 7 (-64079977208828) false).map Grid.toRows)
private def box35034_13_gram47_left : Option (Grid 11) := box35034_13_gram47_leftRows.map Grid.ofRows
private theorem box35034_13_gram47_left_eq : splitChild? row35034Orientation.signs box35034_13_gram45_right 0 0 1 7 (-64079977208828) false = box35034_13_gram47_left := by decide +kernel

private def box35034_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram45_right 0 0 1 7 (-64079977208828) true).map Grid.toRows)
private def box35034_13_gram47_right : Option (Grid 11) := box35034_13_gram47_rightRows.map Grid.ofRows
private theorem box35034_13_gram47_right_eq : splitChild? row35034Orientation.signs box35034_13_gram45_right 0 0 1 7 (-64079977208828) true = box35034_13_gram47_right := by decide +kernel

private def box35034_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram47_left.bind (run row35034Orientation.signs 8 0x52a8a296827352739253a95032509540a08452739053a05253415041403195403210a4758073a781857154714371703121303210))).map Grid.toRows)
private def box35034_13_gram48_run0 : Option (Grid 11) := box35034_13_gram48_run0Rows.map Grid.ofRows
private theorem box35034_13_gram48_run0_eq : (box35034_13_gram47_left.bind (run row35034Orientation.signs 8 0x52a8a296827352739253a95032509540a08452739053a05253415041403195403210a4758073a781857154714371703121303210)) = box35034_13_gram48_run0 := by decide +kernel

private def box35034_13_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram48_run0.bind (run row35034Orientation.signs 8 0x52a8a296827352739253a95032509540a08452739053a05253415041403195403210a475))).map Grid.toRows)
private def box35034_13_gram48_run8 : Option (Grid 11) := box35034_13_gram48_run8Rows.map Grid.ofRows
private theorem box35034_13_gram48_run8_eq : (box35034_13_gram48_run0.bind (run row35034Orientation.signs 8 0x52a8a296827352739253a95032509540a08452739053a05253415041403195403210a475)) = box35034_13_gram48_run8 := by decide +kernel

private def box35034_13_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram48_run8.bind (run row35034Orientation.signs 8 0x52a8a296827352739253a95032509540a0845273))).map Grid.toRows)
private def box35034_13_gram48_run16 : Option (Grid 11) := box35034_13_gram48_run16Rows.map Grid.ofRows
private theorem box35034_13_gram48_run16_eq : (box35034_13_gram48_run8.bind (run row35034Orientation.signs 8 0x52a8a296827352739253a95032509540a0845273)) = box35034_13_gram48_run16 := by decide +kernel

private def box35034_13_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram48_run16.bind (run row35034Orientation.signs 2 0x52a8a296))).map Grid.toRows)
private def box35034_13_gram48_run24 : Option (Grid 11) := box35034_13_gram48_run24Rows.map Grid.ofRows
private theorem box35034_13_gram48_run24_eq : (box35034_13_gram48_run16.bind (run row35034Orientation.signs 2 0x52a8a296)) = box35034_13_gram48_run24 := by decide +kernel

private theorem box35034_13_gram48_run : box35034_13_gram47_left.bind (run row35034Orientation.signs 26 0x52a8a296827352739253a95032509540a08452739053a05253415041403195403210a4758073a781857154714371703121303210) = box35034_13_gram48_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x52a8a296827352739253a95032509540a08452739053a05253415041403195403210a4758073a781857154714371703121303210 box35034_13_gram48_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x52a8a296827352739253a95032509540a08452739053a05253415041403195403210a475 box35034_13_gram48_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x52a8a296827352739253a95032509540a0845273 box35034_13_gram48_run16_eq (box35034_13_gram48_run24_eq)))

def box35034_13_gram48 : Tree 11 := .close 26 0x52a8a296827352739253a95032509540a08452739053a05253415041403195403210a4758073a781857154714371703121303210
private theorem box35034_13_gram48_checked : box35034_13_gram48.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram48_run (by decide +kernel)

private def box35034_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram47_right.bind (run row35034Orientation.signs 8 0x52a8a29682739253a95032509540a08452739053a052534150414031954080738571547143717031))).map Grid.toRows)
private def box35034_13_gram49_run0 : Option (Grid 11) := box35034_13_gram49_run0Rows.map Grid.ofRows
private theorem box35034_13_gram49_run0_eq : (box35034_13_gram47_right.bind (run row35034Orientation.signs 8 0x52a8a29682739253a95032509540a08452739053a052534150414031954080738571547143717031)) = box35034_13_gram49_run0 := by decide +kernel

private def box35034_13_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram49_run0.bind (run row35034Orientation.signs 8 0x52a8a29682739253a95032509540a08452739053a0525341))).map Grid.toRows)
private def box35034_13_gram49_run8 : Option (Grid 11) := box35034_13_gram49_run8Rows.map Grid.ofRows
private theorem box35034_13_gram49_run8_eq : (box35034_13_gram49_run0.bind (run row35034Orientation.signs 8 0x52a8a29682739253a95032509540a08452739053a0525341)) = box35034_13_gram49_run8 := by decide +kernel

private def box35034_13_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram49_run8.bind (run row35034Orientation.signs 4 0x52a8a29682739253))).map Grid.toRows)
private def box35034_13_gram49_run16 : Option (Grid 11) := box35034_13_gram49_run16Rows.map Grid.ofRows
private theorem box35034_13_gram49_run16_eq : (box35034_13_gram49_run8.bind (run row35034Orientation.signs 4 0x52a8a29682739253)) = box35034_13_gram49_run16 := by decide +kernel

private theorem box35034_13_gram49_run : box35034_13_gram47_right.bind (run row35034Orientation.signs 20 0x52a8a29682739253a95032509540a08452739053a052534150414031954080738571547143717031) = box35034_13_gram49_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0x52a8a29682739253a95032509540a08452739053a052534150414031954080738571547143717031 box35034_13_gram49_run0_eq (run_from_eq row35034Orientation.signs 8 4 0x52a8a29682739253a95032509540a08452739053a0525341 box35034_13_gram49_run8_eq (box35034_13_gram49_run16_eq))

def box35034_13_gram49 : Tree 11 := .close 20 0x52a8a29682739253a95032509540a08452739053a052534150414031954080738571547143717031
private theorem box35034_13_gram49_checked : box35034_13_gram49.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram49_run (by decide +kernel)

def box35034_13_gram47 : Tree 11 := .split 0 0x0 1 7 (-64079977208828) box35034_13_gram48 box35034_13_gram49
private theorem box35034_13_gram47_checked : box35034_13_gram47.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram47_run box35034_13_gram47_left_eq box35034_13_gram47_right_eq box35034_13_gram48_checked box35034_13_gram49_checked

def box35034_13_gram45 : Tree 11 := .split 14 0x2130a475a1522173a781325050414031a78550738571547143717031 3 7 (26946558760064) box35034_13_gram46 box35034_13_gram47
private theorem box35034_13_gram45_checked : box35034_13_gram45.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram45_run box35034_13_gram45_left_eq box35034_13_gram45_right_eq box35034_13_gram46_checked box35034_13_gram47_checked

def box35034_13_gram37 : Tree 11 := .split 1 0x4375 1 7 (-76457783358415) box35034_13_gram38 box35034_13_gram45
private theorem box35034_13_gram37_checked : box35034_13_gram37.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram37_run box35034_13_gram37_left_eq box35034_13_gram37_right_eq box35034_13_gram38_checked box35034_13_gram45_checked

private theorem box35034_13_gram50_run : box35034_13_gram36_right.bind (run row35034Orientation.signs 0 0x0) = box35034_13_gram36_right :=
  run_from_zero row35034Orientation.signs 0 box35034_13_gram36_right

private def box35034_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram36_right 0 0 1 7 (-76457783358415) false).map Grid.toRows)
private def box35034_13_gram50_left : Option (Grid 11) := box35034_13_gram50_leftRows.map Grid.ofRows
private theorem box35034_13_gram50_left_eq : splitChild? row35034Orientation.signs box35034_13_gram36_right 0 0 1 7 (-76457783358415) false = box35034_13_gram50_left := by decide +kernel

private def box35034_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram36_right 0 0 1 7 (-76457783358415) true).map Grid.toRows)
private def box35034_13_gram50_right : Option (Grid 11) := box35034_13_gram50_rightRows.map Grid.ofRows
private theorem box35034_13_gram50_right_eq : splitChild? row35034Orientation.signs box35034_13_gram36_right 0 0 1 7 (-76457783358415) true = box35034_13_gram50_right := by decide +kernel

private def box35034_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram50_left.bind (run row35034Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box35034_13_gram51_run0 : Option (Grid 11) := box35034_13_gram51_run0Rows.map Grid.ofRows
private theorem box35034_13_gram51_run0_eq : (box35034_13_gram50_left.bind (run row35034Orientation.signs 2 0x54718271)) = box35034_13_gram51_run0 := by decide +kernel

private theorem box35034_13_gram51_run : box35034_13_gram50_left.bind (run row35034Orientation.signs 2 0x54718271) = box35034_13_gram51_run0 :=
  box35034_13_gram51_run0_eq

private def box35034_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram51_run0 0 0 3 7 (76457783358413) false).map Grid.toRows)
private def box35034_13_gram51_left : Option (Grid 11) := box35034_13_gram51_leftRows.map Grid.ofRows
private theorem box35034_13_gram51_left_eq : splitChild? row35034Orientation.signs box35034_13_gram51_run0 0 0 3 7 (76457783358413) false = box35034_13_gram51_left := by decide +kernel

private def box35034_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram51_run0 0 0 3 7 (76457783358413) true).map Grid.toRows)
private def box35034_13_gram51_right : Option (Grid 11) := box35034_13_gram51_rightRows.map Grid.ofRows
private theorem box35034_13_gram51_right_eq : splitChild? row35034Orientation.signs box35034_13_gram51_run0 0 0 3 7 (76457783358413) true = box35034_13_gram51_right := by decide +kernel

private def box35034_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram51_left.bind (run row35034Orientation.signs 8 0xa781a1759140a7858573527397535341403195404371327043757031))).map Grid.toRows)
private def box35034_13_gram52_run0 : Option (Grid 11) := box35034_13_gram52_run0Rows.map Grid.ofRows
private theorem box35034_13_gram52_run0_eq : (box35034_13_gram51_left.bind (run row35034Orientation.signs 8 0xa781a1759140a7858573527397535341403195404371327043757031)) = box35034_13_gram52_run0 := by decide +kernel

private def box35034_13_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram52_run0.bind (run row35034Orientation.signs 6 0xa781a1759140a78585735273))).map Grid.toRows)
private def box35034_13_gram52_run8 : Option (Grid 11) := box35034_13_gram52_run8Rows.map Grid.ofRows
private theorem box35034_13_gram52_run8_eq : (box35034_13_gram52_run0.bind (run row35034Orientation.signs 6 0xa781a1759140a78585735273)) = box35034_13_gram52_run8 := by decide +kernel

private theorem box35034_13_gram52_run : box35034_13_gram51_left.bind (run row35034Orientation.signs 14 0xa781a1759140a7858573527397535341403195404371327043757031) = box35034_13_gram52_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0xa781a1759140a7858573527397535341403195404371327043757031 box35034_13_gram52_run0_eq (box35034_13_gram52_run8_eq)

private def box35034_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram52_run8 0 0 1 7 (-88835589508002) false).map Grid.toRows)
private def box35034_13_gram52_left : Option (Grid 11) := box35034_13_gram52_leftRows.map Grid.ofRows
private theorem box35034_13_gram52_left_eq : splitChild? row35034Orientation.signs box35034_13_gram52_run8 0 0 1 7 (-88835589508002) false = box35034_13_gram52_left := by decide +kernel

private def box35034_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram52_run8 0 0 1 7 (-88835589508002) true).map Grid.toRows)
private def box35034_13_gram52_right : Option (Grid 11) := box35034_13_gram52_rightRows.map Grid.ofRows
private theorem box35034_13_gram52_right_eq : splitChild? row35034Orientation.signs box35034_13_gram52_run8 0 0 1 7 (-88835589508002) true = box35034_13_gram52_right := by decide +kernel

private def box35034_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram52_left.bind (run row35034Orientation.signs 8 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573827352739253a971534150414031327097409540a1759143a781547143717031))).map Grid.toRows)
private def box35034_13_gram53_run0 : Option (Grid 11) := box35034_13_gram53_run0Rows.map Grid.ofRows
private theorem box35034_13_gram53_run0_eq : (box35034_13_gram52_left.bind (run row35034Orientation.signs 8 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573827352739253a971534150414031327097409540a1759143a781547143717031)) = box35034_13_gram53_run0 := by decide +kernel

private def box35034_13_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram53_run0.bind (run row35034Orientation.signs 8 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573827352739253a9715341504140313270))).map Grid.toRows)
private def box35034_13_gram53_run8 : Option (Grid 11) := box35034_13_gram53_run8Rows.map Grid.ofRows
private theorem box35034_13_gram53_run8_eq : (box35034_13_gram53_run0.bind (run row35034Orientation.signs 8 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573827352739253a9715341504140313270)) = box35034_13_gram53_run8 := by decide +kernel

private def box35034_13_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram53_run8.bind (run row35034Orientation.signs 8 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573))).map Grid.toRows)
private def box35034_13_gram53_run16 : Option (Grid 11) := box35034_13_gram53_run16Rows.map Grid.ofRows
private theorem box35034_13_gram53_run16_eq : (box35034_13_gram53_run8.bind (run row35034Orientation.signs 8 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573)) = box35034_13_gram53_run16 := by decide +kernel

private def box35034_13_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram53_run16.bind (run row35034Orientation.signs 8 0x21a821a72187a296a175a783a973a7539253))).map Grid.toRows)
private def box35034_13_gram53_run24 : Option (Grid 11) := box35034_13_gram53_run24Rows.map Grid.ofRows
private theorem box35034_13_gram53_run24_eq : (box35034_13_gram53_run16.bind (run row35034Orientation.signs 8 0x21a821a72187a296a175a783a973a7539253)) = box35034_13_gram53_run24 := by decide +kernel

private def box35034_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram53_run24.bind (run row35034Orientation.signs 1 0x21a8))).map Grid.toRows)
private def box35034_13_gram53_run32 : Option (Grid 11) := box35034_13_gram53_run32Rows.map Grid.ofRows
private theorem box35034_13_gram53_run32_eq : (box35034_13_gram53_run24.bind (run row35034Orientation.signs 1 0x21a8)) = box35034_13_gram53_run32 := by decide +kernel

private theorem box35034_13_gram53_run : box35034_13_gram52_left.bind (run row35034Orientation.signs 33 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573827352739253a971534150414031327097409540a1759143a781547143717031) = box35034_13_gram53_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573827352739253a971534150414031327097409540a1759143a781547143717031 box35034_13_gram53_run0_eq (run_from_eq row35034Orientation.signs 8 17 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573827352739253a9715341504140313270 box35034_13_gram53_run8_eq (run_from_eq row35034Orientation.signs 8 9 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573 box35034_13_gram53_run16_eq (run_from_eq row35034Orientation.signs 8 1 0x21a821a72187a296a175a783a973a7539253 box35034_13_gram53_run24_eq (box35034_13_gram53_run32_eq))))

def box35034_13_gram53 : Tree 11 := .close 33 0x21a821a72187a296a175a783a973a7539253a352954092a6a296a785a285a3758573827352739253a971534150414031327097409540a1759143a781547143717031
private theorem box35034_13_gram53_checked : box35034_13_gram53.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram53_run (by decide +kernel)

private def box35034_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram52_right.bind (run row35034Orientation.signs 8 0x92a6a9839253a35298409540a296a28585738273527350739253a971847153414031327097409540a1758173807391435471437150717031))).map Grid.toRows)
private def box35034_13_gram54_run0 : Option (Grid 11) := box35034_13_gram54_run0Rows.map Grid.ofRows
private theorem box35034_13_gram54_run0_eq : (box35034_13_gram52_right.bind (run row35034Orientation.signs 8 0x92a6a9839253a35298409540a296a28585738273527350739253a971847153414031327097409540a1758173807391435471437150717031)) = box35034_13_gram54_run0 := by decide +kernel

private def box35034_13_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram54_run0.bind (run row35034Orientation.signs 8 0x92a6a9839253a35298409540a296a28585738273527350739253a971847153414031327097409540))).map Grid.toRows)
private def box35034_13_gram54_run8 : Option (Grid 11) := box35034_13_gram54_run8Rows.map Grid.ofRows
private theorem box35034_13_gram54_run8_eq : (box35034_13_gram54_run0.bind (run row35034Orientation.signs 8 0x92a6a9839253a35298409540a296a28585738273527350739253a971847153414031327097409540)) = box35034_13_gram54_run8 := by decide +kernel

private def box35034_13_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram54_run8.bind (run row35034Orientation.signs 8 0x92a6a9839253a35298409540a296a2858573827352735073))).map Grid.toRows)
private def box35034_13_gram54_run16 : Option (Grid 11) := box35034_13_gram54_run16Rows.map Grid.ofRows
private theorem box35034_13_gram54_run16_eq : (box35034_13_gram54_run8.bind (run row35034Orientation.signs 8 0x92a6a9839253a35298409540a296a2858573827352735073)) = box35034_13_gram54_run16 := by decide +kernel

private def box35034_13_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram54_run16.bind (run row35034Orientation.signs 4 0x92a6a9839253a352))).map Grid.toRows)
private def box35034_13_gram54_run24 : Option (Grid 11) := box35034_13_gram54_run24Rows.map Grid.ofRows
private theorem box35034_13_gram54_run24_eq : (box35034_13_gram54_run16.bind (run row35034Orientation.signs 4 0x92a6a9839253a352)) = box35034_13_gram54_run24 := by decide +kernel

private theorem box35034_13_gram54_run : box35034_13_gram52_right.bind (run row35034Orientation.signs 28 0x92a6a9839253a35298409540a296a28585738273527350739253a971847153414031327097409540a1758173807391435471437150717031) = box35034_13_gram54_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0x92a6a9839253a35298409540a296a28585738273527350739253a971847153414031327097409540a1758173807391435471437150717031 box35034_13_gram54_run0_eq (run_from_eq row35034Orientation.signs 8 12 0x92a6a9839253a35298409540a296a28585738273527350739253a971847153414031327097409540 box35034_13_gram54_run8_eq (run_from_eq row35034Orientation.signs 8 4 0x92a6a9839253a35298409540a296a2858573827352735073 box35034_13_gram54_run16_eq (box35034_13_gram54_run24_eq)))

def box35034_13_gram54 : Tree 11 := .close 28 0x92a6a9839253a35298409540a296a28585738273527350739253a971847153414031327097409540a1758173807391435471437150717031
private theorem box35034_13_gram54_checked : box35034_13_gram54.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram54_run (by decide +kernel)

def box35034_13_gram52 : Tree 11 := .split 14 0xa781a1759140a7858573527397535341403195404371327043757031 1 7 (-88835589508002) box35034_13_gram53 box35034_13_gram54
private theorem box35034_13_gram52_checked : box35034_13_gram52.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram52_run box35034_13_gram52_left_eq box35034_13_gram52_right_eq box35034_13_gram53_checked box35034_13_gram54_checked

private theorem box35034_13_gram55_run : box35034_13_gram51_right.bind (run row35034Orientation.signs 0 0x0) = box35034_13_gram51_right :=
  run_from_zero row35034Orientation.signs 0 box35034_13_gram51_right

private def box35034_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram51_right 0 0 3 7 (88835589508000) false).map Grid.toRows)
private def box35034_13_gram55_left : Option (Grid 11) := box35034_13_gram55_leftRows.map Grid.ofRows
private theorem box35034_13_gram55_left_eq : splitChild? row35034Orientation.signs box35034_13_gram51_right 0 0 3 7 (88835589508000) false = box35034_13_gram55_left := by decide +kernel

private def box35034_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram51_right 0 0 3 7 (88835589508000) true).map Grid.toRows)
private def box35034_13_gram55_right : Option (Grid 11) := box35034_13_gram55_rightRows.map Grid.ofRows
private theorem box35034_13_gram55_right_eq : splitChild? row35034Orientation.signs box35034_13_gram51_right 0 0 3 7 (88835589508000) true = box35034_13_gram55_right := by decide +kernel

private def box35034_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram55_left.bind (run row35034Orientation.signs 8 0xa785a1758573a7815341403121804371a785437595738573827381738073975353717031))).map Grid.toRows)
private def box35034_13_gram56_run0 : Option (Grid 11) := box35034_13_gram56_run0Rows.map Grid.ofRows
private theorem box35034_13_gram56_run0_eq : (box35034_13_gram55_left.bind (run row35034Orientation.signs 8 0xa785a1758573a7815341403121804371a785437595738573827381738073975353717031)) = box35034_13_gram56_run0 := by decide +kernel

private def box35034_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram56_run0.bind (run row35034Orientation.signs 8 0xa785a1758573a7815341403121804371a7854375))).map Grid.toRows)
private def box35034_13_gram56_run8 : Option (Grid 11) := box35034_13_gram56_run8Rows.map Grid.ofRows
private theorem box35034_13_gram56_run8_eq : (box35034_13_gram56_run0.bind (run row35034Orientation.signs 8 0xa785a1758573a7815341403121804371a7854375)) = box35034_13_gram56_run8 := by decide +kernel

private def box35034_13_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram56_run8.bind (run row35034Orientation.signs 2 0xa785a175))).map Grid.toRows)
private def box35034_13_gram56_run16 : Option (Grid 11) := box35034_13_gram56_run16Rows.map Grid.ofRows
private theorem box35034_13_gram56_run16_eq : (box35034_13_gram56_run8.bind (run row35034Orientation.signs 2 0xa785a175)) = box35034_13_gram56_run16 := by decide +kernel

private theorem box35034_13_gram56_run : box35034_13_gram55_left.bind (run row35034Orientation.signs 18 0xa785a1758573a7815341403121804371a785437595738573827381738073975353717031) = box35034_13_gram56_run16 :=
  run_from_eq row35034Orientation.signs 8 10 0xa785a1758573a7815341403121804371a785437595738573827381738073975353717031 box35034_13_gram56_run0_eq (run_from_eq row35034Orientation.signs 8 2 0xa785a1758573a7815341403121804371a7854375 box35034_13_gram56_run8_eq (box35034_13_gram56_run16_eq))

private def box35034_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram56_run16 0 0 1 7 (-88835589508002) false).map Grid.toRows)
private def box35034_13_gram56_left : Option (Grid 11) := box35034_13_gram56_leftRows.map Grid.ofRows
private theorem box35034_13_gram56_left_eq : splitChild? row35034Orientation.signs box35034_13_gram56_run16 0 0 1 7 (-88835589508002) false = box35034_13_gram56_left := by decide +kernel

private def box35034_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram56_run16 0 0 1 7 (-88835589508002) true).map Grid.toRows)
private def box35034_13_gram56_right : Option (Grid 11) := box35034_13_gram56_rightRows.map Grid.ofRows
private theorem box35034_13_gram56_right_eq : splitChild? row35034Orientation.signs box35034_13_gram56_run16 0 0 1 7 (-88835589508002) true = box35034_13_gram56_right := by decide +kernel

private def box35034_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram56_left.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827195415341218032709740a175827352739173817380739143a781547143718271327170313210))).map Grid.toRows)
private def box35034_13_gram57_run0 : Option (Grid 11) := box35034_13_gram57_run0Rows.map Grid.ofRows
private theorem box35034_13_gram57_run0_eq : (box35034_13_gram56_left.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827195415341218032709740a175827352739173817380739143a781547143718271327170313210)) = box35034_13_gram57_run0 := by decide +kernel

private def box35034_13_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram57_run0.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827195415341218032709740a17582735273917381738073))).map Grid.toRows)
private def box35034_13_gram57_run8 : Option (Grid 11) := box35034_13_gram57_run8Rows.map Grid.ofRows
private theorem box35034_13_gram57_run8_eq : (box35034_13_gram57_run0.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827195415341218032709740a17582735273917381738073)) = box35034_13_gram57_run8 := by decide +kernel

private def box35034_13_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram57_run8.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a9718271954153412180))).map Grid.toRows)
private def box35034_13_gram57_run16 : Option (Grid 11) := box35034_13_gram57_run16Rows.map Grid.ofRows
private theorem box35034_13_gram57_run16_eq : (box35034_13_gram57_run8.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a9718271954153412180)) = box35034_13_gram57_run16 := by decide +kernel

private def box35034_13_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram57_run16.bind (run row35034Orientation.signs 2 0x52a8a296))).map Grid.toRows)
private def box35034_13_gram57_run24 : Option (Grid 11) := box35034_13_gram57_run24Rows.map Grid.ofRows
private theorem box35034_13_gram57_run24_eq : (box35034_13_gram57_run16.bind (run row35034Orientation.signs 2 0x52a8a296)) = box35034_13_gram57_run24 := by decide +kernel

private theorem box35034_13_gram57_run : box35034_13_gram56_left.bind (run row35034Orientation.signs 26 0x52a8a296857352739253a971827195415341218032709740a175827352739173817380739143a781547143718271327170313210) = box35034_13_gram57_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x52a8a296857352739253a971827195415341218032709740a175827352739173817380739143a781547143718271327170313210 box35034_13_gram57_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x52a8a296857352739253a971827195415341218032709740a17582735273917381738073 box35034_13_gram57_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x52a8a296857352739253a9718271954153412180 box35034_13_gram57_run16_eq (box35034_13_gram57_run24_eq)))

def box35034_13_gram57 : Tree 11 := .close 26 0x52a8a296857352739253a971827195415341218032709740a175827352739173817380739143a781547143718271327170313210
private theorem box35034_13_gram57_checked : box35034_13_gram57.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram57_run (by decide +kernel)

private def box35034_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram56_right.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827153412180327097409540a785a175857352738173807350739143547153714371827170313210))).map Grid.toRows)
private def box35034_13_gram58_run0 : Option (Grid 11) := box35034_13_gram58_run0Rows.map Grid.ofRows
private theorem box35034_13_gram58_run0_eq : (box35034_13_gram56_right.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827153412180327097409540a785a175857352738173807350739143547153714371827170313210)) = box35034_13_gram58_run0 := by decide +kernel

private def box35034_13_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram58_run0.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827153412180327097409540a785a1758573527381738073))).map Grid.toRows)
private def box35034_13_gram58_run8 : Option (Grid 11) := box35034_13_gram58_run8Rows.map Grid.ofRows
private theorem box35034_13_gram58_run8_eq : (box35034_13_gram58_run0.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827153412180327097409540a785a1758573527381738073)) = box35034_13_gram58_run8 := by decide +kernel

private def box35034_13_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram58_run8.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a9718271534121803270))).map Grid.toRows)
private def box35034_13_gram58_run16 : Option (Grid 11) := box35034_13_gram58_run16Rows.map Grid.ofRows
private theorem box35034_13_gram58_run16_eq : (box35034_13_gram58_run8.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a9718271534121803270)) = box35034_13_gram58_run16 := by decide +kernel

private def box35034_13_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram58_run16.bind (run row35034Orientation.signs 2 0x52a8a296))).map Grid.toRows)
private def box35034_13_gram58_run24 : Option (Grid 11) := box35034_13_gram58_run24Rows.map Grid.ofRows
private theorem box35034_13_gram58_run24_eq : (box35034_13_gram58_run16.bind (run row35034Orientation.signs 2 0x52a8a296)) = box35034_13_gram58_run24 := by decide +kernel

private theorem box35034_13_gram58_run : box35034_13_gram56_right.bind (run row35034Orientation.signs 26 0x52a8a296857352739253a971827153412180327097409540a785a175857352738173807350739143547153714371827170313210) = box35034_13_gram58_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x52a8a296857352739253a971827153412180327097409540a785a175857352738173807350739143547153714371827170313210 box35034_13_gram58_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x52a8a296857352739253a971827153412180327097409540a785a1758573527381738073 box35034_13_gram58_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x52a8a296857352739253a9718271534121803270 box35034_13_gram58_run16_eq (box35034_13_gram58_run24_eq)))

def box35034_13_gram58 : Tree 11 := .close 26 0x52a8a296857352739253a971827153412180327097409540a785a175857352738173807350739143547153714371827170313210
private theorem box35034_13_gram58_checked : box35034_13_gram58.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram58_run (by decide +kernel)

def box35034_13_gram56 : Tree 11 := .split 18 0xa785a1758573a7815341403121804371a785437595738573827381738073975353717031 1 7 (-88835589508002) box35034_13_gram57 box35034_13_gram58
private theorem box35034_13_gram56_checked : box35034_13_gram56.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram56_run box35034_13_gram56_left_eq box35034_13_gram56_right_eq box35034_13_gram57_checked box35034_13_gram58_checked

private def box35034_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram55_right.bind (run row35034Orientation.signs 8 0x4375a17553212180a785857382735321321021808273321021809573827381738073a753975332717031))).map Grid.toRows)
private def box35034_13_gram59_run0 : Option (Grid 11) := box35034_13_gram59_run0Rows.map Grid.ofRows
private theorem box35034_13_gram59_run0_eq : (box35034_13_gram55_right.bind (run row35034Orientation.signs 8 0x4375a17553212180a785857382735321321021808273321021809573827381738073a753975332717031)) = box35034_13_gram59_run0 := by decide +kernel

private def box35034_13_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram59_run0.bind (run row35034Orientation.signs 8 0x4375a17553212180a78585738273532132102180827332102180))).map Grid.toRows)
private def box35034_13_gram59_run8 : Option (Grid 11) := box35034_13_gram59_run8Rows.map Grid.ofRows
private theorem box35034_13_gram59_run8_eq : (box35034_13_gram59_run0.bind (run row35034Orientation.signs 8 0x4375a17553212180a78585738273532132102180827332102180)) = box35034_13_gram59_run8 := by decide +kernel

private def box35034_13_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram59_run8.bind (run row35034Orientation.signs 5 0x4375a17553212180a785))).map Grid.toRows)
private def box35034_13_gram59_run16 : Option (Grid 11) := box35034_13_gram59_run16Rows.map Grid.ofRows
private theorem box35034_13_gram59_run16_eq : (box35034_13_gram59_run8.bind (run row35034Orientation.signs 5 0x4375a17553212180a785)) = box35034_13_gram59_run16 := by decide +kernel

private theorem box35034_13_gram59_run : box35034_13_gram55_right.bind (run row35034Orientation.signs 21 0x4375a17553212180a785857382735321321021808273321021809573827381738073a753975332717031) = box35034_13_gram59_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0x4375a17553212180a785857382735321321021808273321021809573827381738073a753975332717031 box35034_13_gram59_run0_eq (run_from_eq row35034Orientation.signs 8 5 0x4375a17553212180a78585738273532132102180827332102180 box35034_13_gram59_run8_eq (box35034_13_gram59_run16_eq))

private def box35034_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram59_run16 0 0 1 7 (-88835589508002) false).map Grid.toRows)
private def box35034_13_gram59_left : Option (Grid 11) := box35034_13_gram59_leftRows.map Grid.ofRows
private theorem box35034_13_gram59_left_eq : splitChild? row35034Orientation.signs box35034_13_gram59_run16 0 0 1 7 (-88835589508002) false = box35034_13_gram59_left := by decide +kernel

private def box35034_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram59_run16 0 0 1 7 (-88835589508002) true).map Grid.toRows)
private def box35034_13_gram59_right : Option (Grid 11) := box35034_13_gram59_rightRows.map Grid.ofRows
private theorem box35034_13_gram59_right_eq : splitChild? row35034Orientation.signs box35034_13_gram59_run16 0 0 1 7 (-88835589508002) true = box35034_13_gram59_right := by decide +kernel

private def box35034_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram59_left.bind (run row35034Orientation.signs 8 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785a175857382739173817380739143a78140818471547153714371827132717031))).map Grid.toRows)
private def box35034_13_gram60_run0 : Option (Grid 11) := box35034_13_gram60_run0Rows.map Grid.ofRows
private theorem box35034_13_gram60_run0_eq : (box35034_13_gram59_left.bind (run row35034Orientation.signs 8 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785a175857382739173817380739143a78140818471547153714371827132717031)) = box35034_13_gram60_run0 := by decide +kernel

private def box35034_13_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram60_run0.bind (run row35034Orientation.signs 8 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785a175857382739173817380739143a781))).map Grid.toRows)
private def box35034_13_gram60_run8 : Option (Grid 11) := box35034_13_gram60_run8Rows.map Grid.ofRows
private theorem box35034_13_gram60_run8_eq : (box35034_13_gram60_run0.bind (run row35034Orientation.signs 8 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785a175857382739173817380739143a781)) = box35034_13_gram60_run8 := by decide +kernel

private def box35034_13_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram60_run8.bind (run row35034Orientation.signs 8 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785))).map Grid.toRows)
private def box35034_13_gram60_run16 : Option (Grid 11) := box35034_13_gram60_run16Rows.map Grid.ofRows
private theorem box35034_13_gram60_run16_eq : (box35034_13_gram60_run8.bind (run row35034Orientation.signs 8 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785)) = box35034_13_gram60_run16 := by decide +kernel

private def box35034_13_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram60_run16.bind (run row35034Orientation.signs 8 0xa296a98398739253a962a35297403210a2969253a281a971))).map Grid.toRows)
private def box35034_13_gram60_run24 : Option (Grid 11) := box35034_13_gram60_run24Rows.map Grid.ofRows
private theorem box35034_13_gram60_run24_eq : (box35034_13_gram60_run16.bind (run row35034Orientation.signs 8 0xa296a98398739253a962a35297403210a2969253a281a971)) = box35034_13_gram60_run24 := by decide +kernel

private def box35034_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram60_run24.bind (run row35034Orientation.signs 4 0xa296a98398739253))).map Grid.toRows)
private def box35034_13_gram60_run32 : Option (Grid 11) := box35034_13_gram60_run32Rows.map Grid.ofRows
private theorem box35034_13_gram60_run32_eq : (box35034_13_gram60_run24.bind (run row35034Orientation.signs 4 0xa296a98398739253)) = box35034_13_gram60_run32 := by decide +kernel

private theorem box35034_13_gram60_run : box35034_13_gram59_left.bind (run row35034Orientation.signs 36 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785a175857382739173817380739143a78140818471547153714371827132717031) = box35034_13_gram60_run32 :=
  run_from_eq row35034Orientation.signs 8 28 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785a175857382739173817380739143a78140818471547153714371827132717031 box35034_13_gram60_run0_eq (run_from_eq row35034Orientation.signs 8 20 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785a175857382739173817380739143a781 box35034_13_gram60_run8_eq (run_from_eq row35034Orientation.signs 8 12 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785 box35034_13_gram60_run16_eq (run_from_eq row35034Orientation.signs 8 4 0xa296a98398739253a962a35297403210a2969253a281a971 box35034_13_gram60_run24_eq (box35034_13_gram60_run32_eq))))

def box35034_13_gram60 : Tree 11 := .close 36 0xa296a98398739253a962a35297403210a2969253a281a9715271534140312180984097409540a785a175857382739173817380739143a78140818471547153714371827132717031
private theorem box35034_13_gram60_checked : box35034_13_gram60.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram60_run (by decide +kernel)

private def box35034_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram59_right.bind (run row35034Orientation.signs 8 0xa296a285a9839253a962a352a296857352739253a281a9718271527195415341218098409740a78585738173807391434081847154715371437170313210))).map Grid.toRows)
private def box35034_13_gram61_run0 : Option (Grid 11) := box35034_13_gram61_run0Rows.map Grid.ofRows
private theorem box35034_13_gram61_run0_eq : (box35034_13_gram59_right.bind (run row35034Orientation.signs 8 0xa296a285a9839253a962a352a296857352739253a281a9718271527195415341218098409740a78585738173807391434081847154715371437170313210)) = box35034_13_gram61_run0 := by decide +kernel

private def box35034_13_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram61_run0.bind (run row35034Orientation.signs 8 0xa296a285a9839253a962a352a296857352739253a281a9718271527195415341218098409740a785857381738073))).map Grid.toRows)
private def box35034_13_gram61_run8 : Option (Grid 11) := box35034_13_gram61_run8Rows.map Grid.ofRows
private theorem box35034_13_gram61_run8_eq : (box35034_13_gram61_run0.bind (run row35034Orientation.signs 8 0xa296a285a9839253a962a352a296857352739253a281a9718271527195415341218098409740a785857381738073)) = box35034_13_gram61_run8 := by decide +kernel

private def box35034_13_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram61_run8.bind (run row35034Orientation.signs 8 0xa296a285a9839253a962a352a296857352739253a281a971827152719541))).map Grid.toRows)
private def box35034_13_gram61_run16 : Option (Grid 11) := box35034_13_gram61_run16Rows.map Grid.ofRows
private theorem box35034_13_gram61_run16_eq : (box35034_13_gram61_run8.bind (run row35034Orientation.signs 8 0xa296a285a9839253a962a352a296857352739253a281a971827152719541)) = box35034_13_gram61_run16 := by decide +kernel

private def box35034_13_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram61_run16.bind (run row35034Orientation.signs 7 0xa296a285a9839253a962a352a296))).map Grid.toRows)
private def box35034_13_gram61_run24 : Option (Grid 11) := box35034_13_gram61_run24Rows.map Grid.ofRows
private theorem box35034_13_gram61_run24_eq : (box35034_13_gram61_run16.bind (run row35034Orientation.signs 7 0xa296a285a9839253a962a352a296)) = box35034_13_gram61_run24 := by decide +kernel

private theorem box35034_13_gram61_run : box35034_13_gram59_right.bind (run row35034Orientation.signs 31 0xa296a285a9839253a962a352a296857352739253a281a9718271527195415341218098409740a78585738173807391434081847154715371437170313210) = box35034_13_gram61_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0xa296a285a9839253a962a352a296857352739253a281a9718271527195415341218098409740a78585738173807391434081847154715371437170313210 box35034_13_gram61_run0_eq (run_from_eq row35034Orientation.signs 8 15 0xa296a285a9839253a962a352a296857352739253a281a9718271527195415341218098409740a785857381738073 box35034_13_gram61_run8_eq (run_from_eq row35034Orientation.signs 8 7 0xa296a285a9839253a962a352a296857352739253a281a971827152719541 box35034_13_gram61_run16_eq (box35034_13_gram61_run24_eq)))

def box35034_13_gram61 : Tree 11 := .close 31 0xa296a285a9839253a962a352a296857352739253a281a9718271527195415341218098409740a78585738173807391434081847154715371437170313210
private theorem box35034_13_gram61_checked : box35034_13_gram61.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram61_run (by decide +kernel)

def box35034_13_gram59 : Tree 11 := .split 21 0x4375a17553212180a785857382735321321021808273321021809573827381738073a753975332717031 1 7 (-88835589508002) box35034_13_gram60 box35034_13_gram61
private theorem box35034_13_gram59_checked : box35034_13_gram59.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram59_run box35034_13_gram59_left_eq box35034_13_gram59_right_eq box35034_13_gram60_checked box35034_13_gram61_checked

def box35034_13_gram55 : Tree 11 := .split 0 0x0 3 7 (88835589508000) box35034_13_gram56 box35034_13_gram59
private theorem box35034_13_gram55_checked : box35034_13_gram55.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram55_run box35034_13_gram55_left_eq box35034_13_gram55_right_eq box35034_13_gram56_checked box35034_13_gram59_checked

def box35034_13_gram51 : Tree 11 := .split 2 0x54718271 3 7 (76457783358413) box35034_13_gram52 box35034_13_gram55
private theorem box35034_13_gram51_checked : box35034_13_gram51.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram51_run box35034_13_gram51_left_eq box35034_13_gram51_right_eq box35034_13_gram52_checked box35034_13_gram55_checked

private def box35034_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram50_right.bind (run row35034Orientation.signs 1 0x5471))).map Grid.toRows)
private def box35034_13_gram62_run0 : Option (Grid 11) := box35034_13_gram62_run0Rows.map Grid.ofRows
private theorem box35034_13_gram62_run0_eq : (box35034_13_gram50_right.bind (run row35034Orientation.signs 1 0x5471)) = box35034_13_gram62_run0 := by decide +kernel

private theorem box35034_13_gram62_run : box35034_13_gram50_right.bind (run row35034Orientation.signs 1 0x5471) = box35034_13_gram62_run0 :=
  box35034_13_gram62_run0_eq

private def box35034_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram62_run0 0 0 3 7 (76457783358413) false).map Grid.toRows)
private def box35034_13_gram62_left : Option (Grid 11) := box35034_13_gram62_leftRows.map Grid.ofRows
private theorem box35034_13_gram62_left_eq : splitChild? row35034Orientation.signs box35034_13_gram62_run0 0 0 3 7 (76457783358413) false = box35034_13_gram62_left := by decide +kernel

private def box35034_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram62_run0 0 0 3 7 (76457783358413) true).map Grid.toRows)
private def box35034_13_gram62_right : Option (Grid 11) := box35034_13_gram62_rightRows.map Grid.ofRows
private theorem box35034_13_gram62_right_eq : splitChild? row35034Orientation.signs box35034_13_gram62_run0 0 0 3 7 (76457783358413) true = box35034_13_gram62_right := by decide +kernel

private def box35034_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram62_left.bind (run row35034Orientation.signs 8 0xa475a781a175a052a78585735273534140314371327043757031))).map Grid.toRows)
private def box35034_13_gram63_run0 : Option (Grid 11) := box35034_13_gram63_run0Rows.map Grid.ofRows
private theorem box35034_13_gram63_run0_eq : (box35034_13_gram62_left.bind (run row35034Orientation.signs 8 0xa475a781a175a052a78585735273534140314371327043757031)) = box35034_13_gram63_run0 := by decide +kernel

private def box35034_13_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram63_run0.bind (run row35034Orientation.signs 5 0xa475a781a175a052a785))).map Grid.toRows)
private def box35034_13_gram63_run8 : Option (Grid 11) := box35034_13_gram63_run8Rows.map Grid.ofRows
private theorem box35034_13_gram63_run8_eq : (box35034_13_gram63_run0.bind (run row35034Orientation.signs 5 0xa475a781a175a052a785)) = box35034_13_gram63_run8 := by decide +kernel

private theorem box35034_13_gram63_run : box35034_13_gram62_left.bind (run row35034Orientation.signs 13 0xa475a781a175a052a78585735273534140314371327043757031) = box35034_13_gram63_run8 :=
  run_from_eq row35034Orientation.signs 8 5 0xa475a781a175a052a78585735273534140314371327043757031 box35034_13_gram63_run0_eq (box35034_13_gram63_run8_eq)

private def box35034_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram63_run8 0 0 1 7 (-64079977208828) false).map Grid.toRows)
private def box35034_13_gram63_left : Option (Grid 11) := box35034_13_gram63_leftRows.map Grid.ofRows
private theorem box35034_13_gram63_left_eq : splitChild? row35034Orientation.signs box35034_13_gram63_run8 0 0 1 7 (-64079977208828) false = box35034_13_gram63_left := by decide +kernel

private def box35034_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram63_run8 0 0 1 7 (-64079977208828) true).map Grid.toRows)
private def box35034_13_gram63_right : Option (Grid 11) := box35034_13_gram63_rightRows.map Grid.ofRows
private theorem box35034_13_gram63_right_eq : splitChild? row35034Orientation.signs box35034_13_gram63_run8 0 0 1 7 (-64079977208828) true = box35034_13_gram63_right := by decide +kernel

private def box35034_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram63_left.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a783a753a352a29682735273925353413270a94098409540a475a08452738073a7815471537143717031))).map Grid.toRows)
private def box35034_13_gram64_run0 : Option (Grid 11) := box35034_13_gram64_run0Rows.map Grid.ofRows
private theorem box35034_13_gram64_run0_eq : (box35034_13_gram63_left.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a783a753a352a29682735273925353413270a94098409540a475a08452738073a7815471537143717031)) = box35034_13_gram64_run0 := by decide +kernel

private def box35034_13_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram64_run0.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a783a753a352a29682735273925353413270a94098409540a475))).map Grid.toRows)
private def box35034_13_gram64_run8 : Option (Grid 11) := box35034_13_gram64_run8Rows.map Grid.ofRows
private theorem box35034_13_gram64_run8_eq : (box35034_13_gram64_run0.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a783a753a352a29682735273925353413270a94098409540a475)) = box35034_13_gram64_run8 := by decide +kernel

private def box35034_13_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram64_run8.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a783a753a352a2968273))).map Grid.toRows)
private def box35034_13_gram64_run16 : Option (Grid 11) := box35034_13_gram64_run16Rows.map Grid.ofRows
private theorem box35034_13_gram64_run16_eq : (box35034_13_gram64_run8.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a783a753a352a2968273)) = box35034_13_gram64_run16 := by decide +kernel

private def box35034_13_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram64_run16.bind (run row35034Orientation.signs 2 0x32a832a7))).map Grid.toRows)
private def box35034_13_gram64_run24 : Option (Grid 11) := box35034_13_gram64_run24Rows.map Grid.ofRows
private theorem box35034_13_gram64_run24_eq : (box35034_13_gram64_run16.bind (run row35034Orientation.signs 2 0x32a832a7)) = box35034_13_gram64_run24 := by decide +kernel

private theorem box35034_13_gram64_run : box35034_13_gram63_left.bind (run row35034Orientation.signs 26 0x32a832a7a387a296a983a783a753a352a29682735273925353413270a94098409540a475a08452738073a7815471537143717031) = box35034_13_gram64_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x32a832a7a387a296a983a783a753a352a29682735273925353413270a94098409540a475a08452738073a7815471537143717031 box35034_13_gram64_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x32a832a7a387a296a983a783a753a352a29682735273925353413270a94098409540a475 box35034_13_gram64_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x32a832a7a387a296a983a783a753a352a2968273 box35034_13_gram64_run16_eq (box35034_13_gram64_run24_eq)))

def box35034_13_gram64 : Tree 11 := .close 26 0x32a832a7a387a296a983a783a753a352a29682735273925353413270a94098409540a475a08452738073a7815471537143717031
private theorem box35034_13_gram64_checked : box35034_13_gram64.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram64_run (by decide +kernel)

private def box35034_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram63_right.bind (run row35034Orientation.signs 8 0x805385a28271a29682735273925385713270a9509540a08481738073547150717031))).map Grid.toRows)
private def box35034_13_gram65_run0 : Option (Grid 11) := box35034_13_gram65_run0Rows.map Grid.ofRows
private theorem box35034_13_gram65_run0_eq : (box35034_13_gram63_right.bind (run row35034Orientation.signs 8 0x805385a28271a29682735273925385713270a9509540a08481738073547150717031)) = box35034_13_gram65_run0 := by decide +kernel

private def box35034_13_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram65_run0.bind (run row35034Orientation.signs 8 0x805385a28271a29682735273925385713270))).map Grid.toRows)
private def box35034_13_gram65_run8 : Option (Grid 11) := box35034_13_gram65_run8Rows.map Grid.ofRows
private theorem box35034_13_gram65_run8_eq : (box35034_13_gram65_run0.bind (run row35034Orientation.signs 8 0x805385a28271a29682735273925385713270)) = box35034_13_gram65_run8 := by decide +kernel

private def box35034_13_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram65_run8.bind (run row35034Orientation.signs 1 0x8053))).map Grid.toRows)
private def box35034_13_gram65_run16 : Option (Grid 11) := box35034_13_gram65_run16Rows.map Grid.ofRows
private theorem box35034_13_gram65_run16_eq : (box35034_13_gram65_run8.bind (run row35034Orientation.signs 1 0x8053)) = box35034_13_gram65_run16 := by decide +kernel

private theorem box35034_13_gram65_run : box35034_13_gram63_right.bind (run row35034Orientation.signs 17 0x805385a28271a29682735273925385713270a9509540a08481738073547150717031) = box35034_13_gram65_run16 :=
  run_from_eq row35034Orientation.signs 8 9 0x805385a28271a29682735273925385713270a9509540a08481738073547150717031 box35034_13_gram65_run0_eq (run_from_eq row35034Orientation.signs 8 1 0x805385a28271a29682735273925385713270 box35034_13_gram65_run8_eq (box35034_13_gram65_run16_eq))

def box35034_13_gram65 : Tree 11 := .close 17 0x805385a28271a29682735273925385713270a9509540a08481738073547150717031
private theorem box35034_13_gram65_checked : box35034_13_gram65.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram65_run (by decide +kernel)

def box35034_13_gram63 : Tree 11 := .split 13 0xa475a781a175a052a78585735273534140314371327043757031 1 7 (-64079977208828) box35034_13_gram64 box35034_13_gram65
private theorem box35034_13_gram63_checked : box35034_13_gram63.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram63_run box35034_13_gram63_left_eq box35034_13_gram63_right_eq box35034_13_gram64_checked box35034_13_gram65_checked

private def box35034_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram62_right.bind (run row35034Orientation.signs 8 0xa78585735341437143758173a7535371))).map Grid.toRows)
private def box35034_13_gram66_run0 : Option (Grid 11) := box35034_13_gram66_run0Rows.map Grid.ofRows
private theorem box35034_13_gram66_run0_eq : (box35034_13_gram62_right.bind (run row35034Orientation.signs 8 0xa78585735341437143758173a7535371)) = box35034_13_gram66_run0 := by decide +kernel

private theorem box35034_13_gram66_run : box35034_13_gram62_right.bind (run row35034Orientation.signs 8 0xa78585735341437143758173a7535371) = box35034_13_gram66_run0 :=
  box35034_13_gram66_run0_eq

private def box35034_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram66_run0 0 0 1 7 (-64079977208828) false).map Grid.toRows)
private def box35034_13_gram66_left : Option (Grid 11) := box35034_13_gram66_leftRows.map Grid.ofRows
private theorem box35034_13_gram66_left_eq : splitChild? row35034Orientation.signs box35034_13_gram66_run0 0 0 1 7 (-64079977208828) false = box35034_13_gram66_left := by decide +kernel

private def box35034_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram66_run0 0 0 1 7 (-64079977208828) true).map Grid.toRows)
private def box35034_13_gram66_right : Option (Grid 11) := box35034_13_gram66_rightRows.map Grid.ofRows
private theorem box35034_13_gram66_right_eq : splitChild? row35034Orientation.signs box35034_13_gram66_run0 0 0 1 7 (-64079977208828) true = box35034_13_gram66_right := by decide +kernel

private def box35034_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram66_left.bind (run row35034Orientation.signs 8 0x85a282712180a296a983a352a2969253a94098409540a475a0848273534140313270a087a785a47581738073857154714371827150717031))).map Grid.toRows)
private def box35034_13_gram67_run0 : Option (Grid 11) := box35034_13_gram67_run0Rows.map Grid.ofRows
private theorem box35034_13_gram67_run0_eq : (box35034_13_gram66_left.bind (run row35034Orientation.signs 8 0x85a282712180a296a983a352a2969253a94098409540a475a0848273534140313270a087a785a47581738073857154714371827150717031)) = box35034_13_gram67_run0 := by decide +kernel

private def box35034_13_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram67_run0.bind (run row35034Orientation.signs 8 0x85a282712180a296a983a352a2969253a94098409540a475a0848273534140313270a087a785a475))).map Grid.toRows)
private def box35034_13_gram67_run8 : Option (Grid 11) := box35034_13_gram67_run8Rows.map Grid.ofRows
private theorem box35034_13_gram67_run8_eq : (box35034_13_gram67_run0.bind (run row35034Orientation.signs 8 0x85a282712180a296a983a352a2969253a94098409540a475a0848273534140313270a087a785a475)) = box35034_13_gram67_run8 := by decide +kernel

private def box35034_13_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram67_run8.bind (run row35034Orientation.signs 8 0x85a282712180a296a983a352a2969253a94098409540a475))).map Grid.toRows)
private def box35034_13_gram67_run16 : Option (Grid 11) := box35034_13_gram67_run16Rows.map Grid.ofRows
private theorem box35034_13_gram67_run16_eq : (box35034_13_gram67_run8.bind (run row35034Orientation.signs 8 0x85a282712180a296a983a352a2969253a94098409540a475)) = box35034_13_gram67_run16 := by decide +kernel

private def box35034_13_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram67_run16.bind (run row35034Orientation.signs 4 0x85a282712180a296))).map Grid.toRows)
private def box35034_13_gram67_run24 : Option (Grid 11) := box35034_13_gram67_run24Rows.map Grid.ofRows
private theorem box35034_13_gram67_run24_eq : (box35034_13_gram67_run16.bind (run row35034Orientation.signs 4 0x85a282712180a296)) = box35034_13_gram67_run24 := by decide +kernel

private theorem box35034_13_gram67_run : box35034_13_gram66_left.bind (run row35034Orientation.signs 28 0x85a282712180a296a983a352a2969253a94098409540a475a0848273534140313270a087a785a47581738073857154714371827150717031) = box35034_13_gram67_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0x85a282712180a296a983a352a2969253a94098409540a475a0848273534140313270a087a785a47581738073857154714371827150717031 box35034_13_gram67_run0_eq (run_from_eq row35034Orientation.signs 8 12 0x85a282712180a296a983a352a2969253a94098409540a475a0848273534140313270a087a785a475 box35034_13_gram67_run8_eq (run_from_eq row35034Orientation.signs 8 4 0x85a282712180a296a983a352a2969253a94098409540a475 box35034_13_gram67_run16_eq (box35034_13_gram67_run24_eq)))

def box35034_13_gram67 : Tree 11 := .close 28 0x85a282712180a296a983a352a2969253a94098409540a475a0848273534140313270a087a785a47581738073857154714371827150717031
private theorem box35034_13_gram67_checked : box35034_13_gram67.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram67_run (by decide +kernel)

private def box35034_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram66_right.bind (run row35034Orientation.signs 8 0x32a7a387a296a983a783a753a352a2969253a94098409540a475a375a084534140313270a087a785a475807385715471437150717031))).map Grid.toRows)
private def box35034_13_gram68_run0 : Option (Grid 11) := box35034_13_gram68_run0Rows.map Grid.ofRows
private theorem box35034_13_gram68_run0_eq : (box35034_13_gram66_right.bind (run row35034Orientation.signs 8 0x32a7a387a296a983a783a753a352a2969253a94098409540a475a375a084534140313270a087a785a475807385715471437150717031)) = box35034_13_gram68_run0 := by decide +kernel

private def box35034_13_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram68_run0.bind (run row35034Orientation.signs 8 0x32a7a387a296a983a783a753a352a2969253a94098409540a475a375a084534140313270a087))).map Grid.toRows)
private def box35034_13_gram68_run8 : Option (Grid 11) := box35034_13_gram68_run8Rows.map Grid.ofRows
private theorem box35034_13_gram68_run8_eq : (box35034_13_gram68_run0.bind (run row35034Orientation.signs 8 0x32a7a387a296a983a783a753a352a2969253a94098409540a475a375a084534140313270a087)) = box35034_13_gram68_run8 := by decide +kernel

private def box35034_13_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram68_run8.bind (run row35034Orientation.signs 8 0x32a7a387a296a983a783a753a352a2969253a9409840))).map Grid.toRows)
private def box35034_13_gram68_run16 : Option (Grid 11) := box35034_13_gram68_run16Rows.map Grid.ofRows
private theorem box35034_13_gram68_run16_eq : (box35034_13_gram68_run8.bind (run row35034Orientation.signs 8 0x32a7a387a296a983a783a753a352a2969253a9409840)) = box35034_13_gram68_run16 := by decide +kernel

private def box35034_13_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram68_run16.bind (run row35034Orientation.signs 3 0x32a7a387a296))).map Grid.toRows)
private def box35034_13_gram68_run24 : Option (Grid 11) := box35034_13_gram68_run24Rows.map Grid.ofRows
private theorem box35034_13_gram68_run24_eq : (box35034_13_gram68_run16.bind (run row35034Orientation.signs 3 0x32a7a387a296)) = box35034_13_gram68_run24 := by decide +kernel

private theorem box35034_13_gram68_run : box35034_13_gram66_right.bind (run row35034Orientation.signs 27 0x32a7a387a296a983a783a753a352a2969253a94098409540a475a375a084534140313270a087a785a475807385715471437150717031) = box35034_13_gram68_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0x32a7a387a296a983a783a753a352a2969253a94098409540a475a375a084534140313270a087a785a475807385715471437150717031 box35034_13_gram68_run0_eq (run_from_eq row35034Orientation.signs 8 11 0x32a7a387a296a983a783a753a352a2969253a94098409540a475a375a084534140313270a087 box35034_13_gram68_run8_eq (run_from_eq row35034Orientation.signs 8 3 0x32a7a387a296a983a783a753a352a2969253a9409840 box35034_13_gram68_run16_eq (box35034_13_gram68_run24_eq)))

def box35034_13_gram68 : Tree 11 := .close 27 0x32a7a387a296a983a783a753a352a2969253a94098409540a475a375a084534140313270a087a785a475807385715471437150717031
private theorem box35034_13_gram68_checked : box35034_13_gram68.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram68_run (by decide +kernel)

def box35034_13_gram66 : Tree 11 := .split 8 0xa78585735341437143758173a7535371 1 7 (-64079977208828) box35034_13_gram67 box35034_13_gram68
private theorem box35034_13_gram66_checked : box35034_13_gram66.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram66_run box35034_13_gram66_left_eq box35034_13_gram66_right_eq box35034_13_gram67_checked box35034_13_gram68_checked

def box35034_13_gram62 : Tree 11 := .split 1 0x5471 3 7 (76457783358413) box35034_13_gram63 box35034_13_gram66
private theorem box35034_13_gram62_checked : box35034_13_gram62.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram62_run box35034_13_gram62_left_eq box35034_13_gram62_right_eq box35034_13_gram63_checked box35034_13_gram66_checked

def box35034_13_gram50 : Tree 11 := .split 0 0x0 1 7 (-76457783358415) box35034_13_gram51 box35034_13_gram62
private theorem box35034_13_gram50_checked : box35034_13_gram50.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram50_run box35034_13_gram50_left_eq box35034_13_gram50_right_eq box35034_13_gram51_checked box35034_13_gram62_checked

def box35034_13_gram36 : Tree 11 := .split 1 0x8541 3 7 (51702171059239) box35034_13_gram37 box35034_13_gram50
private theorem box35034_13_gram36_checked : box35034_13_gram36.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram36_run box35034_13_gram36_left_eq box35034_13_gram36_right_eq box35034_13_gram37_checked box35034_13_gram50_checked

private def box35034_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram35_right.bind (run row35034Orientation.signs 8 0x50717031a785a4754375a1757154a78185715471a785a175715485715471a785715485715471854171545471))).map Grid.toRows)
private def box35034_13_gram69_run0 : Option (Grid 11) := box35034_13_gram69_run0Rows.map Grid.ofRows
private theorem box35034_13_gram69_run0_eq : (box35034_13_gram35_right.bind (run row35034Orientation.signs 8 0x50717031a785a4754375a1757154a78185715471a785a175715485715471a785715485715471854171545471)) = box35034_13_gram69_run0 := by decide +kernel

private def box35034_13_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram69_run0.bind (run row35034Orientation.signs 8 0x50717031a785a4754375a1757154a78185715471a785a17571548571))).map Grid.toRows)
private def box35034_13_gram69_run8 : Option (Grid 11) := box35034_13_gram69_run8Rows.map Grid.ofRows
private theorem box35034_13_gram69_run8_eq : (box35034_13_gram69_run0.bind (run row35034Orientation.signs 8 0x50717031a785a4754375a1757154a78185715471a785a17571548571)) = box35034_13_gram69_run8 := by decide +kernel

private def box35034_13_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram69_run8.bind (run row35034Orientation.signs 6 0x50717031a785a4754375a175))).map Grid.toRows)
private def box35034_13_gram69_run16 : Option (Grid 11) := box35034_13_gram69_run16Rows.map Grid.ofRows
private theorem box35034_13_gram69_run16_eq : (box35034_13_gram69_run8.bind (run row35034Orientation.signs 6 0x50717031a785a4754375a175)) = box35034_13_gram69_run16 := by decide +kernel

private theorem box35034_13_gram69_run : box35034_13_gram35_right.bind (run row35034Orientation.signs 22 0x50717031a785a4754375a1757154a78185715471a785a175715485715471a785715485715471854171545471) = box35034_13_gram69_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x50717031a785a4754375a1757154a78185715471a785a175715485715471a785715485715471854171545471 box35034_13_gram69_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x50717031a785a4754375a1757154a78185715471a785a17571548571 box35034_13_gram69_run8_eq (box35034_13_gram69_run16_eq))

private def box35034_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram69_run16 0 0 3 7 (51702171059239) false).map Grid.toRows)
private def box35034_13_gram69_left : Option (Grid 11) := box35034_13_gram69_leftRows.map Grid.ofRows
private theorem box35034_13_gram69_left_eq : splitChild? row35034Orientation.signs box35034_13_gram69_run16 0 0 3 7 (51702171059239) false = box35034_13_gram69_left := by decide +kernel

private def box35034_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram69_run16 0 0 3 7 (51702171059239) true).map Grid.toRows)
private def box35034_13_gram69_right : Option (Grid 11) := box35034_13_gram69_rightRows.map Grid.ofRows
private theorem box35034_13_gram69_right_eq : splitChild? row35034Orientation.signs box35034_13_gram69_run16 0 0 3 7 (51702171059239) true = box35034_13_gram69_right := by decide +kernel

private def box35034_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram69_left.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a95032509540213032105087a0847154217380739053547153715071a051703132509540))).map Grid.toRows)
private def box35034_13_gram70_run0 : Option (Grid 11) := box35034_13_gram70_run0Rows.map Grid.ofRows
private theorem box35034_13_gram70_run0_eq : (box35034_13_gram69_left.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a95032509540213032105087a0847154217380739053547153715071a051703132509540)) = box35034_13_gram70_run0 := by decide +kernel

private def box35034_13_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram70_run0.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a95032509540213032105087a084715421738073))).map Grid.toRows)
private def box35034_13_gram70_run8 : Option (Grid 11) := box35034_13_gram70_run8Rows.map Grid.ofRows
private theorem box35034_13_gram70_run8_eq : (box35034_13_gram70_run0.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a95032509540213032105087a084715421738073)) = box35034_13_gram70_run8 := by decide +kernel

private def box35034_13_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram70_run8.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a9503250))).map Grid.toRows)
private def box35034_13_gram70_run16 : Option (Grid 11) := box35034_13_gram70_run16Rows.map Grid.ofRows
private theorem box35034_13_gram70_run16_eq : (box35034_13_gram70_run8.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a9503250)) = box35034_13_gram70_run16 := by decide +kernel

private def box35034_13_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram70_run16.bind (run row35034Orientation.signs 1 0x52a8))).map Grid.toRows)
private def box35034_13_gram70_run24 : Option (Grid 11) := box35034_13_gram70_run24Rows.map Grid.ofRows
private theorem box35034_13_gram70_run24_eq : (box35034_13_gram70_run16.bind (run row35034Orientation.signs 1 0x52a8)) = box35034_13_gram70_run24 := by decide +kernel

private theorem box35034_13_gram70_run : box35034_13_gram69_left.bind (run row35034Orientation.signs 25 0x52a8a29682735273925385718271a95032509540213032105087a0847154217380739053547153715071a051703132509540) = box35034_13_gram70_run24 :=
  run_from_eq row35034Orientation.signs 8 17 0x52a8a29682735273925385718271a95032509540213032105087a0847154217380739053547153715071a051703132509540 box35034_13_gram70_run0_eq (run_from_eq row35034Orientation.signs 8 9 0x52a8a29682735273925385718271a95032509540213032105087a084715421738073 box35034_13_gram70_run8_eq (run_from_eq row35034Orientation.signs 8 1 0x52a8a29682735273925385718271a9503250 box35034_13_gram70_run16_eq (box35034_13_gram70_run24_eq)))

def box35034_13_gram70 : Tree 11 := .close 25 0x52a8a29682735273925385718271a95032509540213032105087a0847154217380739053547153715071a051703132509540
private theorem box35034_13_gram70_checked : box35034_13_gram70.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram70_run (by decide +kernel)

private def box35034_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram69_right.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a0849053a781a051534140319540a785a475a1758073a78185718471437150717031))).map Grid.toRows)
private def box35034_13_gram71_run0 : Option (Grid 11) := box35034_13_gram71_run0Rows.map Grid.ofRows
private theorem box35034_13_gram71_run0_eq : (box35034_13_gram69_right.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a0849053a781a051534140319540a785a475a1758073a78185718471437150717031)) = box35034_13_gram71_run0 := by decide +kernel

private def box35034_13_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram71_run0.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a0849053a781a051534140319540a785a475))).map Grid.toRows)
private def box35034_13_gram71_run8 : Option (Grid 11) := box35034_13_gram71_run8Rows.map Grid.ofRows
private theorem box35034_13_gram71_run8_eq : (box35034_13_gram71_run0.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a0849053a781a051534140319540a785a475)) = box35034_13_gram71_run8 := by decide +kernel

private def box35034_13_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram71_run8.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a084))).map Grid.toRows)
private def box35034_13_gram71_run16 : Option (Grid 11) := box35034_13_gram71_run16Rows.map Grid.ofRows
private theorem box35034_13_gram71_run16_eq : (box35034_13_gram71_run8.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a084)) = box35034_13_gram71_run16 := by decide +kernel

private def box35034_13_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram71_run16.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a4759253))).map Grid.toRows)
private def box35034_13_gram71_run24 : Option (Grid 11) := box35034_13_gram71_run24Rows.map Grid.ofRows
private theorem box35034_13_gram71_run24_eq : (box35034_13_gram71_run16.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a4759253)) = box35034_13_gram71_run24 := by decide +kernel

private def box35034_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram71_run24.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a952))).map Grid.toRows)
private def box35034_13_gram71_run32 : Option (Grid 11) := box35034_13_gram71_run32Rows.map Grid.ofRows
private theorem box35034_13_gram71_run32_eq : (box35034_13_gram71_run24.bind (run row35034Orientation.signs 8 0x32a83287a29682a5a983a352a296a952)) = box35034_13_gram71_run32 := by decide +kernel

private theorem box35034_13_gram71_run : box35034_13_gram69_right.bind (run row35034Orientation.signs 40 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a0849053a781a051534140319540a785a475a1758073a78185718471437150717031) = box35034_13_gram71_run32 :=
  run_from_eq row35034Orientation.signs 8 32 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a0849053a781a051534140319540a785a475a1758073a78185718471437150717031 box35034_13_gram71_run0_eq (run_from_eq row35034Orientation.signs 8 24 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a0849053a781a051534140319540a785a475 box35034_13_gram71_run8_eq (run_from_eq row35034Orientation.signs 8 16 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a084 box35034_13_gram71_run16_eq (run_from_eq row35034Orientation.signs 8 8 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a4759253 box35034_13_gram71_run24_eq (box35034_13_gram71_run32_eq))))

def box35034_13_gram71 : Tree 11 := .close 40 0x32a83287a29682a5a983a352a296a9528271a940984095402130a296a47592539053a7813250a9409540a475a175a0849053a781a051534140319540a785a475a1758073a78185718471437150717031
private theorem box35034_13_gram71_checked : box35034_13_gram71.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram71_run (by decide +kernel)

def box35034_13_gram69 : Tree 11 := .split 22 0x50717031a785a4754375a1757154a78185715471a785a175715485715471a785715485715471854171545471 3 7 (51702171059239) box35034_13_gram70 box35034_13_gram71
private theorem box35034_13_gram69_checked : box35034_13_gram69.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram69_run box35034_13_gram69_left_eq box35034_13_gram69_right_eq box35034_13_gram70_checked box35034_13_gram71_checked

def box35034_13_gram35 : Tree 11 := .split 0 0x0 1 7 (-51702171059240) box35034_13_gram36 box35034_13_gram69
private theorem box35034_13_gram35_checked : box35034_13_gram35.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram35_run box35034_13_gram35_left_eq box35034_13_gram35_right_eq box35034_13_gram36_checked box35034_13_gram69_checked

private def box35034_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram34_right.bind (run row35034Orientation.signs 1 0xa753))).map Grid.toRows)
private def box35034_13_gram72_run0 : Option (Grid 11) := box35034_13_gram72_run0Rows.map Grid.ofRows
private theorem box35034_13_gram72_run0_eq : (box35034_13_gram34_right.bind (run row35034Orientation.signs 1 0xa753)) = box35034_13_gram72_run0 := by decide +kernel

private theorem box35034_13_gram72_run : box35034_13_gram34_right.bind (run row35034Orientation.signs 1 0xa753) = box35034_13_gram72_run0 :=
  box35034_13_gram72_run0_eq

private def box35034_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram72_run0 0 0 1 7 (-51702171059240) false).map Grid.toRows)
private def box35034_13_gram72_left : Option (Grid 11) := box35034_13_gram72_leftRows.map Grid.ofRows
private theorem box35034_13_gram72_left_eq : splitChild? row35034Orientation.signs box35034_13_gram72_run0 0 0 1 7 (-51702171059240) false = box35034_13_gram72_left := by decide +kernel

private def box35034_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram72_run0 0 0 1 7 (-51702171059240) true).map Grid.toRows)
private def box35034_13_gram72_right : Option (Grid 11) := box35034_13_gram72_rightRows.map Grid.ofRows
private theorem box35034_13_gram72_right_eq : splitChild? row35034Orientation.signs box35034_13_gram72_run0 0 0 1 7 (-51702171059240) true = box35034_13_gram72_right := by decide +kernel

private def box35034_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram72_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_13_gram73_run0 : Option (Grid 11) := box35034_13_gram73_run0Rows.map Grid.ofRows
private theorem box35034_13_gram73_run0_eq : (box35034_13_gram72_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_13_gram73_run0 := by decide +kernel

private theorem box35034_13_gram73_run : box35034_13_gram72_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_13_gram73_run0 :=
  box35034_13_gram73_run0_eq

private def box35034_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram73_run0 0 0 3 7 (150724620255937) false).map Grid.toRows)
private def box35034_13_gram73_left : Option (Grid 11) := box35034_13_gram73_leftRows.map Grid.ofRows
private theorem box35034_13_gram73_left_eq : splitChild? row35034Orientation.signs box35034_13_gram73_run0 0 0 3 7 (150724620255937) false = box35034_13_gram73_left := by decide +kernel

private def box35034_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram73_run0 0 0 3 7 (150724620255937) true).map Grid.toRows)
private def box35034_13_gram73_right : Option (Grid 11) := box35034_13_gram73_rightRows.map Grid.ofRows
private theorem box35034_13_gram73_right_eq : splitChild? row35034Orientation.signs box35034_13_gram73_run0 0 0 3 7 (150724620255937) true = box35034_13_gram73_right := by decide +kernel

private theorem box35034_13_gram74_run : box35034_13_gram73_left.bind (run row35034Orientation.signs 0 0x0) = box35034_13_gram73_left :=
  run_from_zero row35034Orientation.signs 0 box35034_13_gram73_left

private def box35034_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram73_left 0 0 1 7 (-76457783358415) false).map Grid.toRows)
private def box35034_13_gram74_left : Option (Grid 11) := box35034_13_gram74_leftRows.map Grid.ofRows
private theorem box35034_13_gram74_left_eq : splitChild? row35034Orientation.signs box35034_13_gram73_left 0 0 1 7 (-76457783358415) false = box35034_13_gram74_left := by decide +kernel

private def box35034_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram73_left 0 0 1 7 (-76457783358415) true).map Grid.toRows)
private def box35034_13_gram74_right : Option (Grid 11) := box35034_13_gram74_rightRows.map Grid.ofRows
private theorem box35034_13_gram74_right_eq : splitChild? row35034Orientation.signs box35034_13_gram73_left 0 0 1 7 (-76457783358415) true = box35034_13_gram74_right := by decide +kernel

private def box35034_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram74_left.bind (run row35034Orientation.signs 8 0x321070325321502198409540213032102130321021303210217380735471827132717031))).map Grid.toRows)
private def box35034_13_gram75_run0 : Option (Grid 11) := box35034_13_gram75_run0Rows.map Grid.ofRows
private theorem box35034_13_gram75_run0_eq : (box35034_13_gram74_left.bind (run row35034Orientation.signs 8 0x321070325321502198409540213032102130321021303210217380735471827132717031)) = box35034_13_gram75_run0 := by decide +kernel

private def box35034_13_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram75_run0.bind (run row35034Orientation.signs 8 0x3210703253215021984095402130321021303210))).map Grid.toRows)
private def box35034_13_gram75_run8 : Option (Grid 11) := box35034_13_gram75_run8Rows.map Grid.ofRows
private theorem box35034_13_gram75_run8_eq : (box35034_13_gram75_run0.bind (run row35034Orientation.signs 8 0x3210703253215021984095402130321021303210)) = box35034_13_gram75_run8 := by decide +kernel

private def box35034_13_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram75_run8.bind (run row35034Orientation.signs 2 0x32107032))).map Grid.toRows)
private def box35034_13_gram75_run16 : Option (Grid 11) := box35034_13_gram75_run16Rows.map Grid.ofRows
private theorem box35034_13_gram75_run16_eq : (box35034_13_gram75_run8.bind (run row35034Orientation.signs 2 0x32107032)) = box35034_13_gram75_run16 := by decide +kernel

private theorem box35034_13_gram75_run : box35034_13_gram74_left.bind (run row35034Orientation.signs 18 0x321070325321502198409540213032102130321021303210217380735471827132717031) = box35034_13_gram75_run16 :=
  run_from_eq row35034Orientation.signs 8 10 0x321070325321502198409540213032102130321021303210217380735471827132717031 box35034_13_gram75_run0_eq (run_from_eq row35034Orientation.signs 8 2 0x3210703253215021984095402130321021303210 box35034_13_gram75_run8_eq (box35034_13_gram75_run16_eq))

private def box35034_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram75_run16 0 0 3 7 (125969007956762) false).map Grid.toRows)
private def box35034_13_gram75_left : Option (Grid 11) := box35034_13_gram75_leftRows.map Grid.ofRows
private theorem box35034_13_gram75_left_eq : splitChild? row35034Orientation.signs box35034_13_gram75_run16 0 0 3 7 (125969007956762) false = box35034_13_gram75_left := by decide +kernel

private def box35034_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram75_run16 0 0 3 7 (125969007956762) true).map Grid.toRows)
private def box35034_13_gram75_right : Option (Grid 11) := box35034_13_gram75_rightRows.map Grid.ofRows
private theorem box35034_13_gram75_right_eq : splitChild? row35034Orientation.signs box35034_13_gram75_run16 0 0 3 7 (125969007956762) true = box35034_13_gram75_right := by decide +kernel

private def box35034_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram75_left.bind (run row35034Orientation.signs 8 0x9540408181329573827391736173807397537031))).map Grid.toRows)
private def box35034_13_gram76_run0 : Option (Grid 11) := box35034_13_gram76_run0Rows.map Grid.ofRows
private theorem box35034_13_gram76_run0_eq : (box35034_13_gram75_left.bind (run row35034Orientation.signs 8 0x9540408181329573827391736173807397537031)) = box35034_13_gram76_run0 := by decide +kernel

private def box35034_13_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram76_run0.bind (run row35034Orientation.signs 2 0x95404081))).map Grid.toRows)
private def box35034_13_gram76_run8 : Option (Grid 11) := box35034_13_gram76_run8Rows.map Grid.ofRows
private theorem box35034_13_gram76_run8_eq : (box35034_13_gram76_run0.bind (run row35034Orientation.signs 2 0x95404081)) = box35034_13_gram76_run8 := by decide +kernel

private theorem box35034_13_gram76_run : box35034_13_gram75_left.bind (run row35034Orientation.signs 10 0x9540408181329573827391736173807397537031) = box35034_13_gram76_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0x9540408181329573827391736173807397537031 box35034_13_gram76_run0_eq (box35034_13_gram76_run8_eq)

private def box35034_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram76_run8 0 0 1 7 (-88835589508002) false).map Grid.toRows)
private def box35034_13_gram76_left : Option (Grid 11) := box35034_13_gram76_leftRows.map Grid.ofRows
private theorem box35034_13_gram76_left_eq : splitChild? row35034Orientation.signs box35034_13_gram76_run8 0 0 1 7 (-88835589508002) false = box35034_13_gram76_left := by decide +kernel

private def box35034_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram76_run8 0 0 1 7 (-88835589508002) true).map Grid.toRows)
private def box35034_13_gram76_right : Option (Grid 11) := box35034_13_gram76_rightRows.map Grid.ofRows
private theorem box35034_13_gram76_right_eq : splitChild? row35034Orientation.signs box35034_13_gram76_run8 0 0 1 7 (-88835589508002) true = box35034_13_gram76_right := by decide +kernel

private def box35034_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram76_left.bind (run row35034Orientation.signs 8 0x52a66592a281527195402130a1759283827392538132547182713271))).map Grid.toRows)
private def box35034_13_gram77_run0 : Option (Grid 11) := box35034_13_gram77_run0Rows.map Grid.ofRows
private theorem box35034_13_gram77_run0_eq : (box35034_13_gram76_left.bind (run row35034Orientation.signs 8 0x52a66592a281527195402130a1759283827392538132547182713271)) = box35034_13_gram77_run0 := by decide +kernel

private def box35034_13_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram77_run0.bind (run row35034Orientation.signs 6 0x52a66592a281527195402130))).map Grid.toRows)
private def box35034_13_gram77_run8 : Option (Grid 11) := box35034_13_gram77_run8Rows.map Grid.ofRows
private theorem box35034_13_gram77_run8_eq : (box35034_13_gram77_run0.bind (run row35034Orientation.signs 6 0x52a66592a281527195402130)) = box35034_13_gram77_run8 := by decide +kernel

private theorem box35034_13_gram77_run : box35034_13_gram76_left.bind (run row35034Orientation.signs 14 0x52a66592a281527195402130a1759283827392538132547182713271) = box35034_13_gram77_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0x52a66592a281527195402130a1759283827392538132547182713271 box35034_13_gram77_run0_eq (box35034_13_gram77_run8_eq)

def box35034_13_gram77 : Tree 11 := .close 14 0x52a66592a281527195402130a1759283827392538132547182713271
private theorem box35034_13_gram77_checked : box35034_13_gram77.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram77_run (by decide +kernel)

private def box35034_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram76_right.bind (run row35034Orientation.signs 8 0x6197762161977621619797407692405197409540612060979753925350437692405153214390984097409540a785925350434081857184715471437152717031))).map Grid.toRows)
private def box35034_13_gram78_run0 : Option (Grid 11) := box35034_13_gram78_run0Rows.map Grid.ofRows
private theorem box35034_13_gram78_run0_eq : (box35034_13_gram76_right.bind (run row35034Orientation.signs 8 0x6197762161977621619797407692405197409540612060979753925350437692405153214390984097409540a785925350434081857184715471437152717031)) = box35034_13_gram78_run0 := by decide +kernel

private def box35034_13_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram78_run0.bind (run row35034Orientation.signs 8 0x6197762161977621619797407692405197409540612060979753925350437692405153214390984097409540a7859253))).map Grid.toRows)
private def box35034_13_gram78_run8 : Option (Grid 11) := box35034_13_gram78_run8Rows.map Grid.ofRows
private theorem box35034_13_gram78_run8_eq : (box35034_13_gram78_run0.bind (run row35034Orientation.signs 8 0x6197762161977621619797407692405197409540612060979753925350437692405153214390984097409540a7859253)) = box35034_13_gram78_run8 := by decide +kernel

private def box35034_13_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram78_run8.bind (run row35034Orientation.signs 8 0x6197762161977621619797407692405197409540612060979753925350437692))).map Grid.toRows)
private def box35034_13_gram78_run16 : Option (Grid 11) := box35034_13_gram78_run16Rows.map Grid.ofRows
private theorem box35034_13_gram78_run16_eq : (box35034_13_gram78_run8.bind (run row35034Orientation.signs 8 0x6197762161977621619797407692405197409540612060979753925350437692)) = box35034_13_gram78_run16 := by decide +kernel

private def box35034_13_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram78_run16.bind (run row35034Orientation.signs 8 0x61977621619776216197974076924051))).map Grid.toRows)
private def box35034_13_gram78_run24 : Option (Grid 11) := box35034_13_gram78_run24Rows.map Grid.ofRows
private theorem box35034_13_gram78_run24_eq : (box35034_13_gram78_run16.bind (run row35034Orientation.signs 8 0x61977621619776216197974076924051)) = box35034_13_gram78_run24 := by decide +kernel

private theorem box35034_13_gram78_run : box35034_13_gram76_right.bind (run row35034Orientation.signs 32 0x6197762161977621619797407692405197409540612060979753925350437692405153214390984097409540a785925350434081857184715471437152717031) = box35034_13_gram78_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0x6197762161977621619797407692405197409540612060979753925350437692405153214390984097409540a785925350434081857184715471437152717031 box35034_13_gram78_run0_eq (run_from_eq row35034Orientation.signs 8 16 0x6197762161977621619797407692405197409540612060979753925350437692405153214390984097409540a7859253 box35034_13_gram78_run8_eq (run_from_eq row35034Orientation.signs 8 8 0x6197762161977621619797407692405197409540612060979753925350437692 box35034_13_gram78_run16_eq (box35034_13_gram78_run24_eq)))

private def box35034_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram78_run24 0 0 3 7 (113591201807175) false).map Grid.toRows)
private def box35034_13_gram78_left : Option (Grid 11) := box35034_13_gram78_leftRows.map Grid.ofRows
private theorem box35034_13_gram78_left_eq : splitChild? row35034Orientation.signs box35034_13_gram78_run24 0 0 3 7 (113591201807175) false = box35034_13_gram78_left := by decide +kernel

private def box35034_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram78_run24 0 0 3 7 (113591201807175) true).map Grid.toRows)
private def box35034_13_gram78_right : Option (Grid 11) := box35034_13_gram78_rightRows.map Grid.ofRows
private theorem box35034_13_gram78_right_eq : splitChild? row35034Orientation.signs box35034_13_gram78_run24 0 0 3 7 (113591201807175) true = box35034_13_gram78_right := by decide +kernel

private def box35034_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram78_left.bind (run row35034Orientation.signs 8 0x85a686a565939562635286219540321065a865976197857392536152527153414031862176215021218065a8619795738573827381736173807391434371703186217621))).map Grid.toRows)
private def box35034_13_gram79_run0 : Option (Grid 11) := box35034_13_gram79_run0Rows.map Grid.ofRows
private theorem box35034_13_gram79_run0_eq : (box35034_13_gram78_left.bind (run row35034Orientation.signs 8 0x85a686a565939562635286219540321065a865976197857392536152527153414031862176215021218065a8619795738573827381736173807391434371703186217621)) = box35034_13_gram79_run0 := by decide +kernel

private def box35034_13_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram79_run0.bind (run row35034Orientation.signs 8 0x85a686a565939562635286219540321065a865976197857392536152527153414031862176215021218065a86197957385738273))).map Grid.toRows)
private def box35034_13_gram79_run8 : Option (Grid 11) := box35034_13_gram79_run8Rows.map Grid.ofRows
private theorem box35034_13_gram79_run8_eq : (box35034_13_gram79_run0.bind (run row35034Orientation.signs 8 0x85a686a565939562635286219540321065a865976197857392536152527153414031862176215021218065a86197957385738273)) = box35034_13_gram79_run8 := by decide +kernel

private def box35034_13_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram79_run8.bind (run row35034Orientation.signs 8 0x85a686a565939562635286219540321065a8659761978573925361525271534140318621))).map Grid.toRows)
private def box35034_13_gram79_run16 : Option (Grid 11) := box35034_13_gram79_run16Rows.map Grid.ofRows
private theorem box35034_13_gram79_run16_eq : (box35034_13_gram79_run8.bind (run row35034Orientation.signs 8 0x85a686a565939562635286219540321065a8659761978573925361525271534140318621)) = box35034_13_gram79_run16 := by decide +kernel

private def box35034_13_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram79_run16.bind (run row35034Orientation.signs 8 0x85a686a565939562635286219540321065a86597))).map Grid.toRows)
private def box35034_13_gram79_run24 : Option (Grid 11) := box35034_13_gram79_run24Rows.map Grid.ofRows
private theorem box35034_13_gram79_run24_eq : (box35034_13_gram79_run16.bind (run row35034Orientation.signs 8 0x85a686a565939562635286219540321065a86597)) = box35034_13_gram79_run24 := by decide +kernel

private def box35034_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram79_run24.bind (run row35034Orientation.signs 2 0x85a686a5))).map Grid.toRows)
private def box35034_13_gram79_run32 : Option (Grid 11) := box35034_13_gram79_run32Rows.map Grid.ofRows
private theorem box35034_13_gram79_run32_eq : (box35034_13_gram79_run24.bind (run row35034Orientation.signs 2 0x85a686a5)) = box35034_13_gram79_run32 := by decide +kernel

private theorem box35034_13_gram79_run : box35034_13_gram78_left.bind (run row35034Orientation.signs 34 0x85a686a565939562635286219540321065a865976197857392536152527153414031862176215021218065a8619795738573827381736173807391434371703186217621) = box35034_13_gram79_run32 :=
  run_from_eq row35034Orientation.signs 8 26 0x85a686a565939562635286219540321065a865976197857392536152527153414031862176215021218065a8619795738573827381736173807391434371703186217621 box35034_13_gram79_run0_eq (run_from_eq row35034Orientation.signs 8 18 0x85a686a565939562635286219540321065a865976197857392536152527153414031862176215021218065a86197957385738273 box35034_13_gram79_run8_eq (run_from_eq row35034Orientation.signs 8 10 0x85a686a565939562635286219540321065a8659761978573925361525271534140318621 box35034_13_gram79_run16_eq (run_from_eq row35034Orientation.signs 8 2 0x85a686a565939562635286219540321065a86597 box35034_13_gram79_run24_eq (box35034_13_gram79_run32_eq))))

def box35034_13_gram79 : Tree 11 := .close 34 0x85a686a565939562635286219540321065a865976197857392536152527153414031862176215021218065a8619795738573827381736173807391434371703186217621
private theorem box35034_13_gram79_checked : box35034_13_gram79.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram79_run (by decide +kernel)

private def box35034_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram78_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a175928395738273a753975381323271))).map Grid.toRows)
private def box35034_13_gram80_run0 : Option (Grid 11) := box35034_13_gram80_run0Rows.map Grid.ofRows
private theorem box35034_13_gram80_run0_eq : (box35034_13_gram78_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a175928395738273a753975381323271)) = box35034_13_gram80_run0 := by decide +kernel

private def box35034_13_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram80_run0.bind (run row35034Orientation.signs 3 0x21a8a296a975))).map Grid.toRows)
private def box35034_13_gram80_run8 : Option (Grid 11) := box35034_13_gram80_run8Rows.map Grid.ofRows
private theorem box35034_13_gram80_run8_eq : (box35034_13_gram80_run0.bind (run row35034Orientation.signs 3 0x21a8a296a975)) = box35034_13_gram80_run8 := by decide +kernel

private theorem box35034_13_gram80_run : box35034_13_gram78_right.bind (run row35034Orientation.signs 11 0x21a8a296a975a175928395738273a753975381323271) = box35034_13_gram80_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0x21a8a296a975a175928395738273a753975381323271 box35034_13_gram80_run0_eq (box35034_13_gram80_run8_eq)

def box35034_13_gram80 : Tree 11 := .close 11 0x21a8a296a975a175928395738273a753975381323271
private theorem box35034_13_gram80_checked : box35034_13_gram80.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram80_run (by decide +kernel)

def box35034_13_gram78 : Tree 11 := .split 32 0x6197762161977621619797407692405197409540612060979753925350437692405153214390984097409540a785925350434081857184715471437152717031 3 7 (113591201807175) box35034_13_gram79 box35034_13_gram80
private theorem box35034_13_gram78_checked : box35034_13_gram78.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram78_run box35034_13_gram78_left_eq box35034_13_gram78_right_eq box35034_13_gram79_checked box35034_13_gram80_checked

def box35034_13_gram76 : Tree 11 := .split 10 0x9540408181329573827391736173807397537031 1 7 (-88835589508002) box35034_13_gram77 box35034_13_gram78
private theorem box35034_13_gram76_checked : box35034_13_gram76.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram76_run box35034_13_gram76_left_eq box35034_13_gram76_right_eq box35034_13_gram77_checked box35034_13_gram78_checked

private def box35034_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram75_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a175928395738273a75397533271))).map Grid.toRows)
private def box35034_13_gram81_run0 : Option (Grid 11) := box35034_13_gram81_run0Rows.map Grid.ofRows
private theorem box35034_13_gram81_run0_eq : (box35034_13_gram75_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a175928395738273a75397533271)) = box35034_13_gram81_run0 := by decide +kernel

private def box35034_13_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram81_run0.bind (run row35034Orientation.signs 2 0x21a8a296))).map Grid.toRows)
private def box35034_13_gram81_run8 : Option (Grid 11) := box35034_13_gram81_run8Rows.map Grid.ofRows
private theorem box35034_13_gram81_run8_eq : (box35034_13_gram81_run0.bind (run row35034Orientation.signs 2 0x21a8a296)) = box35034_13_gram81_run8 := by decide +kernel

private theorem box35034_13_gram81_run : box35034_13_gram75_right.bind (run row35034Orientation.signs 10 0x21a8a296a975a175928395738273a75397533271) = box35034_13_gram81_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0x21a8a296a975a175928395738273a75397533271 box35034_13_gram81_run0_eq (box35034_13_gram81_run8_eq)

def box35034_13_gram81 : Tree 11 := .close 10 0x21a8a296a975a175928395738273a75397533271
private theorem box35034_13_gram81_checked : box35034_13_gram81.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram81_run (by decide +kernel)

def box35034_13_gram75 : Tree 11 := .split 18 0x321070325321502198409540213032102130321021303210217380735471827132717031 3 7 (125969007956762) box35034_13_gram76 box35034_13_gram81
private theorem box35034_13_gram75_checked : box35034_13_gram75.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram75_run box35034_13_gram75_left_eq box35034_13_gram75_right_eq box35034_13_gram76_checked box35034_13_gram81_checked

private theorem box35034_13_gram82_run : box35034_13_gram74_right.bind (run row35034Orientation.signs 0 0x0) = box35034_13_gram74_right :=
  run_from_zero row35034Orientation.signs 0 box35034_13_gram74_right

private def box35034_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram74_right 0 0 3 7 (125969007956762) false).map Grid.toRows)
private def box35034_13_gram82_left : Option (Grid 11) := box35034_13_gram82_leftRows.map Grid.ofRows
private theorem box35034_13_gram82_left_eq : splitChild? row35034Orientation.signs box35034_13_gram74_right 0 0 3 7 (125969007956762) false = box35034_13_gram82_left := by decide +kernel

private def box35034_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram74_right 0 0 3 7 (125969007956762) true).map Grid.toRows)
private def box35034_13_gram82_right : Option (Grid 11) := box35034_13_gram82_rightRows.map Grid.ofRows
private theorem box35034_13_gram82_right_eq : splitChild? row35034Orientation.signs box35034_13_gram74_right 0 0 3 7 (125969007956762) true = box35034_13_gram82_right := by decide +kernel

private def box35034_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram82_left.bind (run row35034Orientation.signs 2 0xa3878273))).map Grid.toRows)
private def box35034_13_gram83_run0 : Option (Grid 11) := box35034_13_gram83_run0Rows.map Grid.ofRows
private theorem box35034_13_gram83_run0_eq : (box35034_13_gram82_left.bind (run row35034Orientation.signs 2 0xa3878273)) = box35034_13_gram83_run0 := by decide +kernel

private theorem box35034_13_gram83_run : box35034_13_gram82_left.bind (run row35034Orientation.signs 2 0xa3878273) = box35034_13_gram83_run0 :=
  box35034_13_gram83_run0_eq

private def box35034_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram83_run0 0 0 1 7 (-64079977208828) false).map Grid.toRows)
private def box35034_13_gram83_left : Option (Grid 11) := box35034_13_gram83_leftRows.map Grid.ofRows
private theorem box35034_13_gram83_left_eq : splitChild? row35034Orientation.signs box35034_13_gram83_run0 0 0 1 7 (-64079977208828) false = box35034_13_gram83_left := by decide +kernel

private def box35034_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram83_run0 0 0 1 7 (-64079977208828) true).map Grid.toRows)
private def box35034_13_gram83_right : Option (Grid 11) := box35034_13_gram83_rightRows.map Grid.ofRows
private theorem box35034_13_gram83_right_eq : splitChild? row35034Orientation.signs box35034_13_gram83_run0 0 0 1 7 (-64079977208828) true = box35034_13_gram83_right := by decide +kernel

private def box35034_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram83_left.bind (run row35034Orientation.signs 8 0x8271218082712180827121808271218082712180a785a4754081857182712180a083827381738073547132717031))).map Grid.toRows)
private def box35034_13_gram84_run0 : Option (Grid 11) := box35034_13_gram84_run0Rows.map Grid.ofRows
private theorem box35034_13_gram84_run0_eq : (box35034_13_gram83_left.bind (run row35034Orientation.signs 8 0x8271218082712180827121808271218082712180a785a4754081857182712180a083827381738073547132717031)) = box35034_13_gram84_run0 := by decide +kernel

private def box35034_13_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram84_run0.bind (run row35034Orientation.signs 8 0x8271218082712180827121808271218082712180a785a475408185718271))).map Grid.toRows)
private def box35034_13_gram84_run8 : Option (Grid 11) := box35034_13_gram84_run8Rows.map Grid.ofRows
private theorem box35034_13_gram84_run8_eq : (box35034_13_gram84_run0.bind (run row35034Orientation.signs 8 0x8271218082712180827121808271218082712180a785a475408185718271)) = box35034_13_gram84_run8 := by decide +kernel

private def box35034_13_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram84_run8.bind (run row35034Orientation.signs 7 0x8271218082712180827121808271))).map Grid.toRows)
private def box35034_13_gram84_run16 : Option (Grid 11) := box35034_13_gram84_run16Rows.map Grid.ofRows
private theorem box35034_13_gram84_run16_eq : (box35034_13_gram84_run8.bind (run row35034Orientation.signs 7 0x8271218082712180827121808271)) = box35034_13_gram84_run16 := by decide +kernel

private theorem box35034_13_gram84_run : box35034_13_gram83_left.bind (run row35034Orientation.signs 23 0x8271218082712180827121808271218082712180a785a4754081857182712180a083827381738073547132717031) = box35034_13_gram84_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x8271218082712180827121808271218082712180a785a4754081857182712180a083827381738073547132717031 box35034_13_gram84_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x8271218082712180827121808271218082712180a785a475408185718271 box35034_13_gram84_run8_eq (box35034_13_gram84_run16_eq))

private def box35034_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram84_run16 0 0 3 7 (113591201807175) false).map Grid.toRows)
private def box35034_13_gram84_left : Option (Grid 11) := box35034_13_gram84_leftRows.map Grid.ofRows
private theorem box35034_13_gram84_left_eq : splitChild? row35034Orientation.signs box35034_13_gram84_run16 0 0 3 7 (113591201807175) false = box35034_13_gram84_left := by decide +kernel

private def box35034_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram84_run16 0 0 3 7 (113591201807175) true).map Grid.toRows)
private def box35034_13_gram84_right : Option (Grid 11) := box35034_13_gram84_rightRows.map Grid.ofRows
private theorem box35034_13_gram84_right_eq : splitChild? row35034Orientation.signs box35034_13_gram84_run16 0 0 3 7 (113591201807175) true = box35034_13_gram84_right := by decide +kernel

private def box35034_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram84_left.bind (run row35034Orientation.signs 8 0xa182a152a281a296a17592538271a94095403210a475a08450738471534140312180a785857381738073537143717031))).map Grid.toRows)
private def box35034_13_gram85_run0 : Option (Grid 11) := box35034_13_gram85_run0Rows.map Grid.ofRows
private theorem box35034_13_gram85_run0_eq : (box35034_13_gram84_left.bind (run row35034Orientation.signs 8 0xa182a152a281a296a17592538271a94095403210a475a08450738471534140312180a785857381738073537143717031)) = box35034_13_gram85_run0 := by decide +kernel

private def box35034_13_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram85_run0.bind (run row35034Orientation.signs 8 0xa182a152a281a296a17592538271a94095403210a475a0845073847153414031))).map Grid.toRows)
private def box35034_13_gram85_run8 : Option (Grid 11) := box35034_13_gram85_run8Rows.map Grid.ofRows
private theorem box35034_13_gram85_run8_eq : (box35034_13_gram85_run0.bind (run row35034Orientation.signs 8 0xa182a152a281a296a17592538271a94095403210a475a0845073847153414031)) = box35034_13_gram85_run8 := by decide +kernel

private def box35034_13_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram85_run8.bind (run row35034Orientation.signs 8 0xa182a152a281a296a17592538271a940))).map Grid.toRows)
private def box35034_13_gram85_run16 : Option (Grid 11) := box35034_13_gram85_run16Rows.map Grid.ofRows
private theorem box35034_13_gram85_run16_eq : (box35034_13_gram85_run8.bind (run row35034Orientation.signs 8 0xa182a152a281a296a17592538271a940)) = box35034_13_gram85_run16 := by decide +kernel

private theorem box35034_13_gram85_run : box35034_13_gram84_left.bind (run row35034Orientation.signs 24 0xa182a152a281a296a17592538271a94095403210a475a08450738471534140312180a785857381738073537143717031) = box35034_13_gram85_run16 :=
  run_from_eq row35034Orientation.signs 8 16 0xa182a152a281a296a17592538271a94095403210a475a08450738471534140312180a785857381738073537143717031 box35034_13_gram85_run0_eq (run_from_eq row35034Orientation.signs 8 8 0xa182a152a281a296a17592538271a94095403210a475a0845073847153414031 box35034_13_gram85_run8_eq (box35034_13_gram85_run16_eq))

def box35034_13_gram85 : Tree 11 := .close 24 0xa182a152a281a296a17592538271a94095403210a475a08450738471534140312180a785857381738073537143717031
private theorem box35034_13_gram85_checked : box35034_13_gram85.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram85_run (by decide +kernel)

private def box35034_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram84_right.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a940984095403210a475a0849573827381738073a75350435371437132717031502121803210))).map Grid.toRows)
private def box35034_13_gram86_run0 : Option (Grid 11) := box35034_13_gram86_run0Rows.map Grid.ofRows
private theorem box35034_13_gram86_run0_eq : (box35034_13_gram84_right.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a940984095403210a475a0849573827381738073a75350435371437132717031502121803210)) = box35034_13_gram86_run0 := by decide +kernel

private def box35034_13_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram86_run0.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a940984095403210a475a0849573827381738073a753))).map Grid.toRows)
private def box35034_13_gram86_run8 : Option (Grid 11) := box35034_13_gram86_run8Rows.map Grid.ofRows
private theorem box35034_13_gram86_run8_eq : (box35034_13_gram86_run0.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a940984095403210a475a0849573827381738073a753)) = box35034_13_gram86_run8 := by decide +kernel

private def box35034_13_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram86_run8.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a94098409540))).map Grid.toRows)
private def box35034_13_gram86_run16 : Option (Grid 11) := box35034_13_gram86_run16Rows.map Grid.ofRows
private theorem box35034_13_gram86_run16_eq : (box35034_13_gram86_run8.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a94098409540)) = box35034_13_gram86_run16 := by decide +kernel

private def box35034_13_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram86_run16.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a97597839253))).map Grid.toRows)
private def box35034_13_gram86_run24 : Option (Grid 11) := box35034_13_gram86_run24Rows.map Grid.ofRows
private theorem box35034_13_gram86_run24_eq : (box35034_13_gram86_run16.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a97597839253)) = box35034_13_gram86_run24 := by decide +kernel

private def box35034_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram86_run24.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a15282715271))).map Grid.toRows)
private def box35034_13_gram86_run32 : Option (Grid 11) := box35034_13_gram86_run32Rows.map Grid.ofRows
private theorem box35034_13_gram86_run32_eq : (box35034_13_gram86_run24.bind (run row35034Orientation.signs 8 0x7152527152a821a8a296a9839253a352a15282715271)) = box35034_13_gram86_run32 := by decide +kernel

private def box35034_13_gram86_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram86_run32.bind (run row35034Orientation.signs 3 0x7152527152a8))).map Grid.toRows)
private def box35034_13_gram86_run40 : Option (Grid 11) := box35034_13_gram86_run40Rows.map Grid.ofRows
private theorem box35034_13_gram86_run40_eq : (box35034_13_gram86_run32.bind (run row35034Orientation.signs 3 0x7152527152a8)) = box35034_13_gram86_run40 := by decide +kernel

private theorem box35034_13_gram86_run : box35034_13_gram84_right.bind (run row35034Orientation.signs 43 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a940984095403210a475a0849573827381738073a75350435371437132717031502121803210) = box35034_13_gram86_run40 :=
  run_from_eq row35034Orientation.signs 8 35 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a940984095403210a475a0849573827381738073a75350435371437132717031502121803210 box35034_13_gram86_run0_eq (run_from_eq row35034Orientation.signs 8 27 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a940984095403210a475a0849573827381738073a753 box35034_13_gram86_run8_eq (run_from_eq row35034Orientation.signs 8 19 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a94098409540 box35034_13_gram86_run16_eq (run_from_eq row35034Orientation.signs 8 11 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a97597839253 box35034_13_gram86_run24_eq (run_from_eq row35034Orientation.signs 8 3 0x7152527152a821a8a296a9839253a352a15282715271 box35034_13_gram86_run32_eq (box35034_13_gram86_run40_eq)))))

def box35034_13_gram86 : Tree 11 := .close 43 0x7152527152a821a8a296a9839253a352a152827152715321218098403210a296a9759783925385718271527140312180a940984095403210a475a0849573827381738073a75350435371437132717031502121803210
private theorem box35034_13_gram86_checked : box35034_13_gram86.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram86_run (by decide +kernel)

def box35034_13_gram84 : Tree 11 := .split 23 0x8271218082712180827121808271218082712180a785a4754081857182712180a083827381738073547132717031 3 7 (113591201807175) box35034_13_gram85 box35034_13_gram86
private theorem box35034_13_gram84_checked : box35034_13_gram84.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram84_run box35034_13_gram84_left_eq box35034_13_gram84_right_eq box35034_13_gram85_checked box35034_13_gram86_checked

private def box35034_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram83_right.bind (run row35034Orientation.signs 8 0xa940a0843210a475827121809540a387a7858571827140312180a08381738073547143717031))).map Grid.toRows)
private def box35034_13_gram87_run0 : Option (Grid 11) := box35034_13_gram87_run0Rows.map Grid.ofRows
private theorem box35034_13_gram87_run0_eq : (box35034_13_gram83_right.bind (run row35034Orientation.signs 8 0xa940a0843210a475827121809540a387a7858571827140312180a08381738073547143717031)) = box35034_13_gram87_run0 := by decide +kernel

private def box35034_13_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram87_run0.bind (run row35034Orientation.signs 8 0xa940a0843210a475827121809540a387a78585718271))).map Grid.toRows)
private def box35034_13_gram87_run8 : Option (Grid 11) := box35034_13_gram87_run8Rows.map Grid.ofRows
private theorem box35034_13_gram87_run8_eq : (box35034_13_gram87_run0.bind (run row35034Orientation.signs 8 0xa940a0843210a475827121809540a387a78585718271)) = box35034_13_gram87_run8 := by decide +kernel

private def box35034_13_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram87_run8.bind (run row35034Orientation.signs 3 0xa940a0843210))).map Grid.toRows)
private def box35034_13_gram87_run16 : Option (Grid 11) := box35034_13_gram87_run16Rows.map Grid.ofRows
private theorem box35034_13_gram87_run16_eq : (box35034_13_gram87_run8.bind (run row35034Orientation.signs 3 0xa940a0843210)) = box35034_13_gram87_run16 := by decide +kernel

private theorem box35034_13_gram87_run : box35034_13_gram83_right.bind (run row35034Orientation.signs 19 0xa940a0843210a475827121809540a387a7858571827140312180a08381738073547143717031) = box35034_13_gram87_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0xa940a0843210a475827121809540a387a7858571827140312180a08381738073547143717031 box35034_13_gram87_run0_eq (run_from_eq row35034Orientation.signs 8 3 0xa940a0843210a475827121809540a387a78585718271 box35034_13_gram87_run8_eq (box35034_13_gram87_run16_eq))

private def box35034_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram87_run16 0 0 3 7 (113591201807175) false).map Grid.toRows)
private def box35034_13_gram87_left : Option (Grid 11) := box35034_13_gram87_leftRows.map Grid.ofRows
private theorem box35034_13_gram87_left_eq : splitChild? row35034Orientation.signs box35034_13_gram87_run16 0 0 3 7 (113591201807175) false = box35034_13_gram87_left := by decide +kernel

private def box35034_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram87_run16 0 0 3 7 (113591201807175) true).map Grid.toRows)
private def box35034_13_gram87_right : Option (Grid 11) := box35034_13_gram87_rightRows.map Grid.ofRows
private theorem box35034_13_gram87_right_eq : splitChild? row35034Orientation.signs box35034_13_gram87_run16 0 0 3 7 (113591201807175) true = box35034_13_gram87_right := by decide +kernel

private def box35034_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram87_left.bind (run row35034Orientation.signs 8 0xa296a953a2539253a382a352827121803270a387a296a78585738173807392539543537143717031))).map Grid.toRows)
private def box35034_13_gram88_run0 : Option (Grid 11) := box35034_13_gram88_run0Rows.map Grid.ofRows
private theorem box35034_13_gram88_run0_eq : (box35034_13_gram87_left.bind (run row35034Orientation.signs 8 0xa296a953a2539253a382a352827121803270a387a296a78585738173807392539543537143717031)) = box35034_13_gram88_run0 := by decide +kernel

private def box35034_13_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram88_run0.bind (run row35034Orientation.signs 8 0xa296a953a2539253a382a352827121803270a387a296a785))).map Grid.toRows)
private def box35034_13_gram88_run8 : Option (Grid 11) := box35034_13_gram88_run8Rows.map Grid.ofRows
private theorem box35034_13_gram88_run8_eq : (box35034_13_gram88_run0.bind (run row35034Orientation.signs 8 0xa296a953a2539253a382a352827121803270a387a296a785)) = box35034_13_gram88_run8 := by decide +kernel

private def box35034_13_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram88_run8.bind (run row35034Orientation.signs 4 0xa296a953a2539253))).map Grid.toRows)
private def box35034_13_gram88_run16 : Option (Grid 11) := box35034_13_gram88_run16Rows.map Grid.ofRows
private theorem box35034_13_gram88_run16_eq : (box35034_13_gram88_run8.bind (run row35034Orientation.signs 4 0xa296a953a2539253)) = box35034_13_gram88_run16 := by decide +kernel

private theorem box35034_13_gram88_run : box35034_13_gram87_left.bind (run row35034Orientation.signs 20 0xa296a953a2539253a382a352827121803270a387a296a78585738173807392539543537143717031) = box35034_13_gram88_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0xa296a953a2539253a382a352827121803270a387a296a78585738173807392539543537143717031 box35034_13_gram88_run0_eq (run_from_eq row35034Orientation.signs 8 4 0xa296a953a2539253a382a352827121803270a387a296a785 box35034_13_gram88_run8_eq (box35034_13_gram88_run16_eq))

def box35034_13_gram88 : Tree 11 := .close 20 0xa296a953a2539253a382a352827121803270a387a296a78585738173807392539543537143717031
private theorem box35034_13_gram88_checked : box35034_13_gram88.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram88_run (by decide +kernel)

private def box35034_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram87_right.bind (run row35034Orientation.signs 8 0x21a8a296a9539253a382a1528271327121809540a296a3848173807392535371437150717031))).map Grid.toRows)
private def box35034_13_gram89_run0 : Option (Grid 11) := box35034_13_gram89_run0Rows.map Grid.ofRows
private theorem box35034_13_gram89_run0_eq : (box35034_13_gram87_right.bind (run row35034Orientation.signs 8 0x21a8a296a9539253a382a1528271327121809540a296a3848173807392535371437150717031)) = box35034_13_gram89_run0 := by decide +kernel

private def box35034_13_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram89_run0.bind (run row35034Orientation.signs 8 0x21a8a296a9539253a382a1528271327121809540a296))).map Grid.toRows)
private def box35034_13_gram89_run8 : Option (Grid 11) := box35034_13_gram89_run8Rows.map Grid.ofRows
private theorem box35034_13_gram89_run8_eq : (box35034_13_gram89_run0.bind (run row35034Orientation.signs 8 0x21a8a296a9539253a382a1528271327121809540a296)) = box35034_13_gram89_run8 := by decide +kernel

private def box35034_13_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram89_run8.bind (run row35034Orientation.signs 3 0x21a8a296a953))).map Grid.toRows)
private def box35034_13_gram89_run16 : Option (Grid 11) := box35034_13_gram89_run16Rows.map Grid.ofRows
private theorem box35034_13_gram89_run16_eq : (box35034_13_gram89_run8.bind (run row35034Orientation.signs 3 0x21a8a296a953)) = box35034_13_gram89_run16 := by decide +kernel

private theorem box35034_13_gram89_run : box35034_13_gram87_right.bind (run row35034Orientation.signs 19 0x21a8a296a9539253a382a1528271327121809540a296a3848173807392535371437150717031) = box35034_13_gram89_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0x21a8a296a9539253a382a1528271327121809540a296a3848173807392535371437150717031 box35034_13_gram89_run0_eq (run_from_eq row35034Orientation.signs 8 3 0x21a8a296a9539253a382a1528271327121809540a296 box35034_13_gram89_run8_eq (box35034_13_gram89_run16_eq))

def box35034_13_gram89 : Tree 11 := .close 19 0x21a8a296a9539253a382a1528271327121809540a296a3848173807392535371437150717031
private theorem box35034_13_gram89_checked : box35034_13_gram89.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram89_run (by decide +kernel)

def box35034_13_gram87 : Tree 11 := .split 19 0xa940a0843210a475827121809540a387a7858571827140312180a08381738073547143717031 3 7 (113591201807175) box35034_13_gram88 box35034_13_gram89
private theorem box35034_13_gram87_checked : box35034_13_gram87.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram87_run box35034_13_gram87_left_eq box35034_13_gram87_right_eq box35034_13_gram88_checked box35034_13_gram89_checked

def box35034_13_gram83 : Tree 11 := .split 2 0xa3878273 1 7 (-64079977208828) box35034_13_gram84 box35034_13_gram87
private theorem box35034_13_gram83_checked : box35034_13_gram83.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram83_run box35034_13_gram83_left_eq box35034_13_gram83_right_eq box35034_13_gram84_checked box35034_13_gram87_checked

private def box35034_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram82_right.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a975978380739253703240818271532198402130321080739541213032107093957391732173a75332717031))).map Grid.toRows)
private def box35034_13_gram90_run0 : Option (Grid 11) := box35034_13_gram90_run0Rows.map Grid.ofRows
private theorem box35034_13_gram90_run0_eq : (box35034_13_gram82_right.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a975978380739253703240818271532198402130321080739541213032107093957391732173a75332717031)) = box35034_13_gram90_run0 := by decide +kernel

private def box35034_13_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram90_run0.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a9759783807392537032408182715321984021303210807395412130))).map Grid.toRows)
private def box35034_13_gram90_run8 : Option (Grid 11) := box35034_13_gram90_run8Rows.map Grid.ofRows
private theorem box35034_13_gram90_run8_eq : (box35034_13_gram90_run0.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a9759783807392537032408182715321984021303210807395412130)) = box35034_13_gram90_run8 := by decide +kernel

private def box35034_13_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram90_run8.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a97597838073925370324081))).map Grid.toRows)
private def box35034_13_gram90_run16 : Option (Grid 11) := box35034_13_gram90_run16Rows.map Grid.ofRows
private theorem box35034_13_gram90_run16_eq : (box35034_13_gram90_run8.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a97597838073925370324081)) = box35034_13_gram90_run16 := by decide +kernel

private def box35034_13_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram90_run16.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a1528132532198402130))).map Grid.toRows)
private def box35034_13_gram90_run24 : Option (Grid 11) := box35034_13_gram90_run24Rows.map Grid.ofRows
private theorem box35034_13_gram90_run24_eq : (box35034_13_gram90_run16.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a1528132532198402130)) = box35034_13_gram90_run24 := by decide +kernel

private def box35034_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram90_run24.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975))).map Grid.toRows)
private def box35034_13_gram90_run32 : Option (Grid 11) := box35034_13_gram90_run32Rows.map Grid.ofRows
private theorem box35034_13_gram90_run32_eq : (box35034_13_gram90_run24.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975)) = box35034_13_gram90_run32 := by decide +kernel

private def box35034_13_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram90_run32.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a152))).map Grid.toRows)
private def box35034_13_gram90_run40 : Option (Grid 11) := box35034_13_gram90_run40Rows.map Grid.ofRows
private theorem box35034_13_gram90_run40_eq : (box35034_13_gram90_run32.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a152)) = box35034_13_gram90_run40 := by decide +kernel

private def box35034_13_gram90_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram90_run40.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281))).map Grid.toRows)
private def box35034_13_gram90_run48 : Option (Grid 11) := box35034_13_gram90_run48Rows.map Grid.ofRows
private theorem box35034_13_gram90_run48_eq : (box35034_13_gram90_run40.bind (run row35034Orientation.signs 8 0xa296a983925395a2a962a952a352a281)) = box35034_13_gram90_run48 := by decide +kernel

private theorem box35034_13_gram90_run : box35034_13_gram82_right.bind (run row35034Orientation.signs 56 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a975978380739253703240818271532198402130321080739541213032107093957391732173a75332717031) = box35034_13_gram90_run48 :=
  run_from_eq row35034Orientation.signs 8 48 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a975978380739253703240818271532198402130321080739541213032107093957391732173a75332717031 box35034_13_gram90_run0_eq (run_from_eq row35034Orientation.signs 8 40 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a9759783807392537032408182715321984021303210807395412130 box35034_13_gram90_run8_eq (run_from_eq row35034Orientation.signs 8 32 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a97597838073925370324081 box35034_13_gram90_run16_eq (run_from_eq row35034Orientation.signs 8 24 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a1528132532198402130 box35034_13_gram90_run24_eq (run_from_eq row35034Orientation.signs 8 16 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975 box35034_13_gram90_run32_eq (run_from_eq row35034Orientation.signs 8 8 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a152 box35034_13_gram90_run40_eq (box35034_13_gram90_run48_eq))))))

def box35034_13_gram90 : Tree 11 := .close 56 0xa296a983925395a2a962a952a352a281984092a6a296a975a7539253a352a1528132a2814081532121303210a296a975978382739253a15281325321984021303210a296a975978380739253703240818271532198402130321080739541213032107093957391732173a75332717031
private theorem box35034_13_gram90_checked : box35034_13_gram90.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram90_run (by decide +kernel)

def box35034_13_gram82 : Tree 11 := .split 0 0x0 3 7 (125969007956762) box35034_13_gram83 box35034_13_gram90
private theorem box35034_13_gram82_checked : box35034_13_gram82.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram82_run box35034_13_gram82_left_eq box35034_13_gram82_right_eq box35034_13_gram83_checked box35034_13_gram90_checked

def box35034_13_gram74 : Tree 11 := .split 0 0x0 1 7 (-76457783358415) box35034_13_gram75 box35034_13_gram82
private theorem box35034_13_gram74_checked : box35034_13_gram74.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram74_run box35034_13_gram74_left_eq box35034_13_gram74_right_eq box35034_13_gram75_checked box35034_13_gram82_checked

private def box35034_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram73_right.bind (run row35034Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box35034_13_gram91_run0 : Option (Grid 11) := box35034_13_gram91_run0Rows.map Grid.ofRows
private theorem box35034_13_gram91_run0_eq : (box35034_13_gram73_right.bind (run row35034Orientation.signs 2 0x31203271)) = box35034_13_gram91_run0 := by decide +kernel

private theorem box35034_13_gram91_run : box35034_13_gram73_right.bind (run row35034Orientation.signs 2 0x31203271) = box35034_13_gram91_run0 :=
  box35034_13_gram91_run0_eq

def box35034_13_gram91 : Tree 11 := .close 2 0x31203271
private theorem box35034_13_gram91_checked : box35034_13_gram91.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram91_run (by decide +kernel)

def box35034_13_gram73 : Tree 11 := .split 1 0x8541 3 7 (150724620255937) box35034_13_gram74 box35034_13_gram91
private theorem box35034_13_gram73_checked : box35034_13_gram73.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram73_run box35034_13_gram73_left_eq box35034_13_gram73_right_eq box35034_13_gram74_checked box35034_13_gram91_checked

private def box35034_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram72_right.bind (run row35034Orientation.signs 8 0xa47571545471215071545043547143717154a05254717395a7857154857154718541954071545471))).map Grid.toRows)
private def box35034_13_gram92_run0 : Option (Grid 11) := box35034_13_gram92_run0Rows.map Grid.ofRows
private theorem box35034_13_gram92_run0_eq : (box35034_13_gram72_right.bind (run row35034Orientation.signs 8 0xa47571545471215071545043547143717154a05254717395a7857154857154718541954071545471)) = box35034_13_gram92_run0 := by decide +kernel

private def box35034_13_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram92_run0.bind (run row35034Orientation.signs 8 0xa47571545471215071545043547143717154a05254717395))).map Grid.toRows)
private def box35034_13_gram92_run8 : Option (Grid 11) := box35034_13_gram92_run8Rows.map Grid.ofRows
private theorem box35034_13_gram92_run8_eq : (box35034_13_gram92_run0.bind (run row35034Orientation.signs 8 0xa47571545471215071545043547143717154a05254717395)) = box35034_13_gram92_run8 := by decide +kernel

private def box35034_13_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram92_run8.bind (run row35034Orientation.signs 4 0xa475715454712150))).map Grid.toRows)
private def box35034_13_gram92_run16 : Option (Grid 11) := box35034_13_gram92_run16Rows.map Grid.ofRows
private theorem box35034_13_gram92_run16_eq : (box35034_13_gram92_run8.bind (run row35034Orientation.signs 4 0xa475715454712150)) = box35034_13_gram92_run16 := by decide +kernel

private theorem box35034_13_gram92_run : box35034_13_gram72_right.bind (run row35034Orientation.signs 20 0xa47571545471215071545043547143717154a05254717395a7857154857154718541954071545471) = box35034_13_gram92_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0xa47571545471215071545043547143717154a05254717395a7857154857154718541954071545471 box35034_13_gram92_run0_eq (run_from_eq row35034Orientation.signs 8 4 0xa47571545471215071545043547143717154a05254717395 box35034_13_gram92_run8_eq (box35034_13_gram92_run16_eq))

private def box35034_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram92_run16 0 0 3 7 (147195796544743) false).map Grid.toRows)
private def box35034_13_gram92_left : Option (Grid 11) := box35034_13_gram92_leftRows.map Grid.ofRows
private theorem box35034_13_gram92_left_eq : splitChild? row35034Orientation.signs box35034_13_gram92_run16 0 0 3 7 (147195796544743) false = box35034_13_gram92_left := by decide +kernel

private def box35034_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram92_run16 0 0 3 7 (147195796544743) true).map Grid.toRows)
private def box35034_13_gram92_right : Option (Grid 11) := box35034_13_gram92_rightRows.map Grid.ofRows
private theorem box35034_13_gram92_right_eq : splitChild? row35034Orientation.signs box35034_13_gram92_run16 0 0 3 7 (147195796544743) true = box35034_13_gram92_right := by decide +kernel

private def box35034_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram92_left.bind (run row35034Orientation.signs 8 0x32102180a475a37582712180a78580438571437182718073))).map Grid.toRows)
private def box35034_13_gram93_run0 : Option (Grid 11) := box35034_13_gram93_run0Rows.map Grid.ofRows
private theorem box35034_13_gram93_run0_eq : (box35034_13_gram92_left.bind (run row35034Orientation.signs 8 0x32102180a475a37582712180a78580438571437182718073)) = box35034_13_gram93_run0 := by decide +kernel

private def box35034_13_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram93_run0.bind (run row35034Orientation.signs 4 0x32102180a475a375))).map Grid.toRows)
private def box35034_13_gram93_run8 : Option (Grid 11) := box35034_13_gram93_run8Rows.map Grid.ofRows
private theorem box35034_13_gram93_run8_eq : (box35034_13_gram93_run0.bind (run row35034Orientation.signs 4 0x32102180a475a375)) = box35034_13_gram93_run8 := by decide +kernel

private theorem box35034_13_gram93_run : box35034_13_gram92_left.bind (run row35034Orientation.signs 12 0x32102180a475a37582712180a78580438571437182718073) = box35034_13_gram93_run8 :=
  run_from_eq row35034Orientation.signs 8 4 0x32102180a475a37582712180a78580438571437182718073 box35034_13_gram93_run0_eq (box35034_13_gram93_run8_eq)

private def box35034_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram93_run8 0 0 3 7 (124204596101165) false).map Grid.toRows)
private def box35034_13_gram93_left : Option (Grid 11) := box35034_13_gram93_leftRows.map Grid.ofRows
private theorem box35034_13_gram93_left_eq : splitChild? row35034Orientation.signs box35034_13_gram93_run8 0 0 3 7 (124204596101165) false = box35034_13_gram93_left := by decide +kernel

private def box35034_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_13_gram93_run8 0 0 3 7 (124204596101165) true).map Grid.toRows)
private def box35034_13_gram93_right : Option (Grid 11) := box35034_13_gram93_rightRows.map Grid.ofRows
private theorem box35034_13_gram93_right_eq : splitChild? row35034Orientation.signs box35034_13_gram93_run8 0 0 3 7 (124204596101165) true = box35034_13_gram93_right := by decide +kernel

private def box35034_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram93_left.bind (run row35034Orientation.signs 8 0x85a2a296a2859253857182713270a9409540a08481738073537150717031))).map Grid.toRows)
private def box35034_13_gram94_run0 : Option (Grid 11) := box35034_13_gram94_run0Rows.map Grid.ofRows
private theorem box35034_13_gram94_run0_eq : (box35034_13_gram93_left.bind (run row35034Orientation.signs 8 0x85a2a296a2859253857182713270a9409540a08481738073537150717031)) = box35034_13_gram94_run0 := by decide +kernel

private def box35034_13_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram94_run0.bind (run row35034Orientation.signs 7 0x85a2a296a2859253857182713270))).map Grid.toRows)
private def box35034_13_gram94_run8 : Option (Grid 11) := box35034_13_gram94_run8Rows.map Grid.ofRows
private theorem box35034_13_gram94_run8_eq : (box35034_13_gram94_run0.bind (run row35034Orientation.signs 7 0x85a2a296a2859253857182713270)) = box35034_13_gram94_run8 := by decide +kernel

private theorem box35034_13_gram94_run : box35034_13_gram93_left.bind (run row35034Orientation.signs 15 0x85a2a296a2859253857182713270a9409540a08481738073537150717031) = box35034_13_gram94_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0x85a2a296a2859253857182713270a9409540a08481738073537150717031 box35034_13_gram94_run0_eq (box35034_13_gram94_run8_eq)

def box35034_13_gram94 : Tree 11 := .close 15 0x85a2a296a2859253857182713270a9409540a08481738073537150717031
private theorem box35034_13_gram94_checked : box35034_13_gram94.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box35034_13_gram94_run (by decide +kernel)

private def box35034_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram93_right.bind (run row35034Orientation.signs 8 0xa182a15282712180a296a953a2539253954353718271954153212180a3849143804343713271))).map Grid.toRows)
private def box35034_13_gram95_run0 : Option (Grid 11) := box35034_13_gram95_run0Rows.map Grid.ofRows
private theorem box35034_13_gram95_run0_eq : (box35034_13_gram93_right.bind (run row35034Orientation.signs 8 0xa182a15282712180a296a953a2539253954353718271954153212180a3849143804343713271)) = box35034_13_gram95_run0 := by decide +kernel

private def box35034_13_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram95_run0.bind (run row35034Orientation.signs 8 0xa182a15282712180a296a953a2539253954353718271))).map Grid.toRows)
private def box35034_13_gram95_run8 : Option (Grid 11) := box35034_13_gram95_run8Rows.map Grid.ofRows
private theorem box35034_13_gram95_run8_eq : (box35034_13_gram95_run0.bind (run row35034Orientation.signs 8 0xa182a15282712180a296a953a2539253954353718271)) = box35034_13_gram95_run8 := by decide +kernel

private def box35034_13_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram95_run8.bind (run row35034Orientation.signs 3 0xa182a1528271))).map Grid.toRows)
private def box35034_13_gram95_run16 : Option (Grid 11) := box35034_13_gram95_run16Rows.map Grid.ofRows
private theorem box35034_13_gram95_run16_eq : (box35034_13_gram95_run8.bind (run row35034Orientation.signs 3 0xa182a1528271)) = box35034_13_gram95_run16 := by decide +kernel

private theorem box35034_13_gram95_run : box35034_13_gram93_right.bind (run row35034Orientation.signs 19 0xa182a15282712180a296a953a2539253954353718271954153212180a3849143804343713271) = box35034_13_gram95_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0xa182a15282712180a296a953a2539253954353718271954153212180a3849143804343713271 box35034_13_gram95_run0_eq (run_from_eq row35034Orientation.signs 8 3 0xa182a15282712180a296a953a2539253954353718271 box35034_13_gram95_run8_eq (box35034_13_gram95_run16_eq))

def box35034_13_gram95 : Tree 11 := .close 19 0xa182a15282712180a296a953a2539253954353718271954153212180a3849143804343713271
private theorem box35034_13_gram95_checked : box35034_13_gram95.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram95_run (by decide +kernel)

def box35034_13_gram93 : Tree 11 := .split 12 0x32102180a475a37582712180a78580438571437182718073 3 7 (124204596101165) box35034_13_gram94 box35034_13_gram95
private theorem box35034_13_gram93_checked : box35034_13_gram93.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box35034_13_gram93_run box35034_13_gram93_left_eq box35034_13_gram93_right_eq box35034_13_gram94_checked box35034_13_gram95_checked

private def box35034_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram92_right.bind (run row35034Orientation.signs 8 0x2186817686a5617565a363528671827152717621652121303210659761975387a384619391732173765395436352857184714371327197313210))).map Grid.toRows)
private def box35034_13_gram96_run0 : Option (Grid 11) := box35034_13_gram96_run0Rows.map Grid.ofRows
private theorem box35034_13_gram96_run0_eq : (box35034_13_gram92_right.bind (run row35034Orientation.signs 8 0x2186817686a5617565a363528671827152717621652121303210659761975387a384619391732173765395436352857184714371327197313210)) = box35034_13_gram96_run0 := by decide +kernel

private def box35034_13_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram96_run0.bind (run row35034Orientation.signs 8 0x2186817686a5617565a363528671827152717621652121303210659761975387a3846193917321737653))).map Grid.toRows)
private def box35034_13_gram96_run8 : Option (Grid 11) := box35034_13_gram96_run8Rows.map Grid.ofRows
private theorem box35034_13_gram96_run8_eq : (box35034_13_gram96_run0.bind (run row35034Orientation.signs 8 0x2186817686a5617565a363528671827152717621652121303210659761975387a3846193917321737653)) = box35034_13_gram96_run8 := by decide +kernel

private def box35034_13_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram96_run8.bind (run row35034Orientation.signs 8 0x2186817686a5617565a363528671827152717621652121303210))).map Grid.toRows)
private def box35034_13_gram96_run16 : Option (Grid 11) := box35034_13_gram96_run16Rows.map Grid.ofRows
private theorem box35034_13_gram96_run16_eq : (box35034_13_gram96_run8.bind (run row35034Orientation.signs 8 0x2186817686a5617565a363528671827152717621652121303210)) = box35034_13_gram96_run16 := by decide +kernel

private def box35034_13_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_13_gram96_run16.bind (run row35034Orientation.signs 5 0x2186817686a5617565a3))).map Grid.toRows)
private def box35034_13_gram96_run24 : Option (Grid 11) := box35034_13_gram96_run24Rows.map Grid.ofRows
private theorem box35034_13_gram96_run24_eq : (box35034_13_gram96_run16.bind (run row35034Orientation.signs 5 0x2186817686a5617565a3)) = box35034_13_gram96_run24 := by decide +kernel

private theorem box35034_13_gram96_run : box35034_13_gram92_right.bind (run row35034Orientation.signs 29 0x2186817686a5617565a363528671827152717621652121303210659761975387a384619391732173765395436352857184714371327197313210) = box35034_13_gram96_run24 :=
  run_from_eq row35034Orientation.signs 8 21 0x2186817686a5617565a363528671827152717621652121303210659761975387a384619391732173765395436352857184714371327197313210 box35034_13_gram96_run0_eq (run_from_eq row35034Orientation.signs 8 13 0x2186817686a5617565a363528671827152717621652121303210659761975387a3846193917321737653 box35034_13_gram96_run8_eq (run_from_eq row35034Orientation.signs 8 5 0x2186817686a5617565a363528671827152717621652121303210 box35034_13_gram96_run16_eq (box35034_13_gram96_run24_eq)))

def box35034_13_gram96 : Tree 11 := .close 29 0x2186817686a5617565a363528671827152717621652121303210659761975387a384619391732173765395436352857184714371327197313210
private theorem box35034_13_gram96_checked : box35034_13_gram96.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box35034_13_gram96_run (by decide +kernel)

def box35034_13_gram92 : Tree 11 := .split 20 0xa47571545471215071545043547143717154a05254717395a7857154857154718541954071545471 3 7 (147195796544743) box35034_13_gram93 box35034_13_gram96
private theorem box35034_13_gram92_checked : box35034_13_gram92.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram92_run box35034_13_gram92_left_eq box35034_13_gram92_right_eq box35034_13_gram93_checked box35034_13_gram96_checked

def box35034_13_gram72 : Tree 11 := .split 1 0xa753 1 7 (-51702171059240) box35034_13_gram73 box35034_13_gram92
private theorem box35034_13_gram72_checked : box35034_13_gram72.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram72_run box35034_13_gram72_left_eq box35034_13_gram72_right_eq box35034_13_gram73_checked box35034_13_gram92_checked

def box35034_13_gram34 : Tree 11 := .split 2 0x95415471 3 7 (101213395657588) box35034_13_gram35 box35034_13_gram72
private theorem box35034_13_gram34_checked : box35034_13_gram34.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box35034_13_gram34_run box35034_13_gram34_left_eq box35034_13_gram34_right_eq box35034_13_gram35_checked box35034_13_gram72_checked

def box35034_13_gram0 : Tree 11 := .split 7 0x3210a4815021a152439021509140 1 7 (-101213395657589) box35034_13_gram1 box35034_13_gram34
private theorem box35034_13_gram0_checked : box35034_13_gram0.checkToFrom row35034Orientation.signs (fun _ => false) box35034_13_start = true :=
  Tree.checkToFrom_split_eq box35034_13_gram0_run box35034_13_gram0_left_eq box35034_13_gram0_right_eq box35034_13_gram1_checked box35034_13_gram34_checked

def box35034_13 : CoherenceTree 11 := .box box35034_13_gram0

theorem box35034_13_checked : box35034_13.withAngles row35034Pattern row35034Orientation.signs row35034Cuts
    (fun _ _ => false) (199805979788291, 200235844854287) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35034Pattern) (s := row35034Orientation.signs) (cuts := row35034Cuts)
    (finish := (fun _ _ => false)) (b := (199805979788291, 200235844854287)) (t := box35034_13_gram0)
    box35034_13_start_eq box35034_13_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
