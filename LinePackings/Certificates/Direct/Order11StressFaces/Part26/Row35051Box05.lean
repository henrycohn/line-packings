module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
private def box35051_5_start : Option (Grid 11) := box35051_5_startRows.map Grid.ofRows
private theorem box35051_5_start_eq : (some (angleStart row35051Pattern row35051Cuts (196367059260328, 196796924326324))) = box35051_5_start := by decide +kernel

private def box35051_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_start.bind (run row35051Orientation.signs 8 0x526332102130321021303210213032102130321095636153914021303210))).map Grid.toRows)
private def box35051_5_gram0_run0 : Option (Grid 11) := box35051_5_gram0_run0Rows.map Grid.ofRows
private theorem box35051_5_gram0_run0_eq : (box35051_5_start.bind (run row35051Orientation.signs 8 0x526332102130321021303210213032102130321095636153914021303210)) = box35051_5_gram0_run0 := by decide +kernel

private def box35051_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram0_run0.bind (run row35051Orientation.signs 7 0x5263321021303210213032102130))).map Grid.toRows)
private def box35051_5_gram0_run8 : Option (Grid 11) := box35051_5_gram0_run8Rows.map Grid.ofRows
private theorem box35051_5_gram0_run8_eq : (box35051_5_gram0_run0.bind (run row35051Orientation.signs 7 0x5263321021303210213032102130)) = box35051_5_gram0_run8 := by decide +kernel

private theorem box35051_5_gram0_run : box35051_5_start.bind (run row35051Orientation.signs 15 0x526332102130321021303210213032102130321095636153914021303210) = box35051_5_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x526332102130321021303210213032102130321095636153914021303210 box35051_5_gram0_run0_eq (box35051_5_gram0_run8_eq)

private def box35051_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram0_run8 0 0 5 9 (-100723812390429) false).map Grid.toRows)
private def box35051_5_gram0_left : Option (Grid 11) := box35051_5_gram0_leftRows.map Grid.ofRows
private theorem box35051_5_gram0_left_eq : splitChild? row35051Orientation.signs box35051_5_gram0_run8 0 0 5 9 (-100723812390429) false = box35051_5_gram0_left := by decide +kernel

private def box35051_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram0_run8 0 0 5 9 (-100723812390429) true).map Grid.toRows)
private def box35051_5_gram0_right : Option (Grid 11) := box35051_5_gram0_rightRows.map Grid.ofRows
private theorem box35051_5_gram0_right_eq : splitChild? row35051Orientation.signs box35051_5_gram0_run8 0 0 5 9 (-100723812390429) true = box35051_5_gram0_right := by decide +kernel

private theorem box35051_5_gram1_run : box35051_5_gram0_left.bind (run row35051Orientation.signs 0 0x0) = box35051_5_gram0_left :=
  run_from_zero row35051Orientation.signs 0 box35051_5_gram0_left

private def box35051_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram0_left 0 0 1 9 (89755781052688) false).map Grid.toRows)
private def box35051_5_gram1_left : Option (Grid 11) := box35051_5_gram1_leftRows.map Grid.ofRows
private theorem box35051_5_gram1_left_eq : splitChild? row35051Orientation.signs box35051_5_gram0_left 0 0 1 9 (89755781052688) false = box35051_5_gram1_left := by decide +kernel

private def box35051_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram0_left 0 0 1 9 (89755781052688) true).map Grid.toRows)
private def box35051_5_gram1_right : Option (Grid 11) := box35051_5_gram1_rightRows.map Grid.ofRows
private theorem box35051_5_gram1_right_eq : splitChild? row35051Orientation.signs box35051_5_gram0_left 0 0 1 9 (89755781052688) true = box35051_5_gram1_right := by decide +kernel

private def box35051_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram1_left.bind (run row35051Orientation.signs 2 0x85318193))).map Grid.toRows)
private def box35051_5_gram2_run0 : Option (Grid 11) := box35051_5_gram2_run0Rows.map Grid.ofRows
private theorem box35051_5_gram2_run0_eq : (box35051_5_gram1_left.bind (run row35051Orientation.signs 2 0x85318193)) = box35051_5_gram2_run0 := by decide +kernel

private theorem box35051_5_gram2_run : box35051_5_gram1_left.bind (run row35051Orientation.signs 2 0x85318193) = box35051_5_gram2_run0 :=
  box35051_5_gram2_run0_eq

private def box35051_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram2_run0 0 0 5 9 (-148760368358377) false).map Grid.toRows)
private def box35051_5_gram2_left : Option (Grid 11) := box35051_5_gram2_leftRows.map Grid.ofRows
private theorem box35051_5_gram2_left_eq : splitChild? row35051Orientation.signs box35051_5_gram2_run0 0 0 5 9 (-148760368358377) false = box35051_5_gram2_left := by decide +kernel

private def box35051_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram2_run0 0 0 5 9 (-148760368358377) true).map Grid.toRows)
private def box35051_5_gram2_right : Option (Grid 11) := box35051_5_gram2_rightRows.map Grid.ofRows
private theorem box35051_5_gram2_right_eq : splitChild? row35051Orientation.signs box35051_5_gram2_run0 0 0 5 9 (-148760368358377) true = box35051_5_gram2_right := by decide +kernel

private def box35051_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram2_left.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a453a398a983a398a983a398a983a398a9835490a398a983a398a983a398a983a398a983a398a965))).map Grid.toRows)
private def box35051_5_gram3_run0 : Option (Grid 11) := box35051_5_gram3_run0Rows.map Grid.ofRows
private theorem box35051_5_gram3_run0_eq : (box35051_5_gram2_left.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a453a398a983a398a983a398a983a398a9835490a398a983a398a983a398a983a398a983a398a965)) = box35051_5_gram3_run0 := by decide +kernel

private def box35051_5_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram3_run0.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a453a398a983a398a983a398a983a398a9835490a398a983))).map Grid.toRows)
private def box35051_5_gram3_run8 : Option (Grid 11) := box35051_5_gram3_run8Rows.map Grid.ofRows
private theorem box35051_5_gram3_run8_eq : (box35051_5_gram3_run0.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a453a398a983a398a983a398a983a398a9835490a398a983)) = box35051_5_gram3_run8 := by decide +kernel

private def box35051_5_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram3_run8.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a453a398a983a398))).map Grid.toRows)
private def box35051_5_gram3_run16 : Option (Grid 11) := box35051_5_gram3_run16Rows.map Grid.ofRows
private theorem box35051_5_gram3_run16_eq : (box35051_5_gram3_run8.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a453a398a983a398)) = box35051_5_gram3_run16 := by decide +kernel

private def box35051_5_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram3_run16.bind (run row35051Orientation.signs 1 0xa398))).map Grid.toRows)
private def box35051_5_gram3_run24 : Option (Grid 11) := box35051_5_gram3_run24Rows.map Grid.ofRows
private theorem box35051_5_gram3_run24_eq : (box35051_5_gram3_run16.bind (run row35051Orientation.signs 1 0xa398)) = box35051_5_gram3_run24 := by decide +kernel

private theorem box35051_5_gram3_run : box35051_5_gram2_left.bind (run row35051Orientation.signs 25 0xa39842a7a983a263a653a453a398a983a398a983a398a983a398a9835490a398a983a398a983a398a983a398a983a398a965) = box35051_5_gram3_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0xa39842a7a983a263a653a453a398a983a398a983a398a983a398a9835490a398a983a398a983a398a983a398a983a398a965 box35051_5_gram3_run0_eq (run_from_eq row35051Orientation.signs 8 9 0xa39842a7a983a263a653a453a398a983a398a983a398a983a398a9835490a398a983 box35051_5_gram3_run8_eq (run_from_eq row35051Orientation.signs 8 1 0xa39842a7a983a263a653a453a398a983a398 box35051_5_gram3_run16_eq (box35051_5_gram3_run24_eq)))

private def box35051_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram3_run24 0 0 1 9 (58129398014004) false).map Grid.toRows)
private def box35051_5_gram3_left : Option (Grid 11) := box35051_5_gram3_leftRows.map Grid.ofRows
private theorem box35051_5_gram3_left_eq : splitChild? row35051Orientation.signs box35051_5_gram3_run24 0 0 1 9 (58129398014004) false = box35051_5_gram3_left := by decide +kernel

private def box35051_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram3_run24 0 0 1 9 (58129398014004) true).map Grid.toRows)
private def box35051_5_gram3_right : Option (Grid 11) := box35051_5_gram3_rightRows.map Grid.ofRows
private theorem box35051_5_gram3_right_eq : splitChild? row35051Orientation.signs box35051_5_gram3_run24 0 0 1 9 (58129398014004) true = box35051_5_gram3_right := by decide +kernel

private def box35051_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram3_left.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a453645342538491549143918091903140318230a398918484938193a98343918091))).map Grid.toRows)
private def box35051_5_gram4_run0 : Option (Grid 11) := box35051_5_gram4_run0Rows.map Grid.ofRows
private theorem box35051_5_gram4_run0_eq : (box35051_5_gram3_left.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a453645342538491549143918091903140318230a398918484938193a98343918091)) = box35051_5_gram4_run0 := by decide +kernel

private def box35051_5_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a45364534253849154914391809190314031))).map Grid.toRows)
private def box35051_5_gram4_run8 : Option (Grid 11) := box35051_5_gram4_run8Rows.map Grid.ofRows
private theorem box35051_5_gram4_run8_eq : (box35051_5_gram4_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a45364534253849154914391809190314031)) = box35051_5_gram4_run8 := by decide +kernel

private def box35051_5_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a453))).map Grid.toRows)
private def box35051_5_gram4_run16 : Option (Grid 11) := box35051_5_gram4_run16Rows.map Grid.ofRows
private theorem box35051_5_gram4_run16_eq : (box35051_5_gram4_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a453)) = box35051_5_gram4_run16 := by decide +kernel

private def box35051_5_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run16.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a453425384915491809140316420))).map Grid.toRows)
private def box35051_5_gram4_run24 : Option (Grid 11) := box35051_5_gram4_run24Rows.map Grid.ofRows
private theorem box35051_5_gram4_run24_eq : (box35051_5_gram4_run16.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a453425384915491809140316420)) = box35051_5_gram4_run24 := by decide +kernel

private def box35051_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run24.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a7549691848193))).map Grid.toRows)
private def box35051_5_gram4_run32 : Option (Grid 11) := box35051_5_gram4_run32Rows.map Grid.ofRows
private theorem box35051_5_gram4_run32_eq : (box35051_5_gram4_run24.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a7549691848193)) = box35051_5_gram4_run32 := by decide +kernel

private def box35051_5_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run32.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253))).map Grid.toRows)
private def box35051_5_gram4_run40 : Option (Grid 11) := box35051_5_gram4_run40Rows.map Grid.ofRows
private theorem box35051_5_gram4_run40_eq : (box35051_5_gram4_run32.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253)) = box35051_5_gram4_run40 := by decide +kernel

private def box35051_5_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run40.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a45340314280))).map Grid.toRows)
private def box35051_5_gram4_run48 : Option (Grid 11) := box35051_5_gram4_run48Rows.map Grid.ofRows
private theorem box35051_5_gram4_run48_eq : (box35051_5_gram4_run40.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a45340314280)) = box35051_5_gram4_run48 := by decide +kernel

private def box35051_5_gram4_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run48.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a45350422130))).map Grid.toRows)
private def box35051_5_gram4_run56 : Option (Grid 11) := box35051_5_gram4_run56Rows.map Grid.ofRows
private theorem box35051_5_gram4_run56_eq : (box35051_5_gram4_run48.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a45350422130)) = box35051_5_gram4_run56 := by decide +kernel

private def box35051_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run56.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a4724281524021303210))).map Grid.toRows)
private def box35051_5_gram4_run64 : Option (Grid 11) := box35051_5_gram4_run64Rows.map Grid.ofRows
private theorem box35051_5_gram4_run64_eq : (box35051_5_gram4_run56.bind (run row35051Orientation.signs 8 0x32404230321042a7a2743254a453a2534253a4724281524021303210)) = box35051_5_gram4_run64 := by decide +kernel

private def box35051_5_gram4_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram4_run64.bind (run row35051Orientation.signs 6 0x32404230321042a7a2743254))).map Grid.toRows)
private def box35051_5_gram4_run72 : Option (Grid 11) := box35051_5_gram4_run72Rows.map Grid.ofRows
private theorem box35051_5_gram4_run72_eq : (box35051_5_gram4_run64.bind (run row35051Orientation.signs 6 0x32404230321042a7a2743254)) = box35051_5_gram4_run72 := by decide +kernel

private theorem box35051_5_gram4_run : box35051_5_gram3_left.bind (run row35051Orientation.signs 78 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a453645342538491549143918091903140318230a398918484938193a98343918091) = box35051_5_gram4_run72 :=
  run_from_eq row35051Orientation.signs 8 70 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a453645342538491549143918091903140318230a398918484938193a98343918091 box35051_5_gram4_run0_eq (run_from_eq row35051Orientation.signs 8 62 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a45364534253849154914391809190314031 box35051_5_gram4_run8_eq (run_from_eq row35051Orientation.signs 8 54 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a453 box35051_5_gram4_run16_eq (run_from_eq row35051Orientation.signs 8 46 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a453425384915491809140316420 box35051_5_gram4_run24_eq (run_from_eq row35051Orientation.signs 8 38 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a7549691848193 box35051_5_gram4_run32_eq (run_from_eq row35051Orientation.signs 8 30 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253 box35051_5_gram4_run40_eq (run_from_eq row35051Orientation.signs 8 22 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a45340314280 box35051_5_gram4_run48_eq (run_from_eq row35051Orientation.signs 8 14 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a45350422130 box35051_5_gram4_run56_eq (run_from_eq row35051Orientation.signs 8 6 0x32404230321042a7a2743254a453a2534253a4724281524021303210 box35051_5_gram4_run64_eq (box35051_5_gram4_run72_eq)))))))))

def box35051_5_gram4 : Tree 11 := .close 78 0x32404230321042a7a2743254a453a2534253a472428152402130321042a754963254a2635263a453504221306420321042a754963254a453403142802130642042a7549682543254a4534253439180915041642042a75496918481939083a45342538491549180914031642042a76094918481939083a263a653a453645342538491549143918091903140318230a398918484938193a98343918091
private theorem box35051_5_gram4_checked : box35051_5_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram4_run (by decide +kernel)

private def box35051_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram3_right.bind (run row35051Orientation.signs 8 0x32102194325442539281824152408230213042a73254a4535491439180915091))).map Grid.toRows)
private def box35051_5_gram5_run0 : Option (Grid 11) := box35051_5_gram5_run0Rows.map Grid.ofRows
private theorem box35051_5_gram5_run0_eq : (box35051_5_gram3_right.bind (run row35051Orientation.signs 8 0x32102194325442539281824152408230213042a73254a4535491439180915091)) = box35051_5_gram5_run0 := by decide +kernel

private def box35051_5_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram5_run0.bind (run row35051Orientation.signs 8 0x32102194325442539281824152408230))).map Grid.toRows)
private def box35051_5_gram5_run8 : Option (Grid 11) := box35051_5_gram5_run8Rows.map Grid.ofRows
private theorem box35051_5_gram5_run8_eq : (box35051_5_gram5_run0.bind (run row35051Orientation.signs 8 0x32102194325442539281824152408230)) = box35051_5_gram5_run8 := by decide +kernel

private theorem box35051_5_gram5_run : box35051_5_gram3_right.bind (run row35051Orientation.signs 16 0x32102194325442539281824152408230213042a73254a4535491439180915091) = box35051_5_gram5_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x32102194325442539281824152408230213042a73254a4535491439180915091 box35051_5_gram5_run0_eq (box35051_5_gram5_run8_eq)

def box35051_5_gram5 : Tree 11 := .close 16 0x32102194325442539281824152408230213042a73254a4535491439180915091
private theorem box35051_5_gram5_checked : box35051_5_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram5_run (by decide +kernel)

def box35051_5_gram3 : Tree 11 := .split 25 0xa39842a7a983a263a653a453a398a983a398a983a398a983a398a9835490a398a983a398a983a398a983a398a983a398a965 1 9 (58129398014004) box35051_5_gram4 box35051_5_gram5
private theorem box35051_5_gram3_checked : box35051_5_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram3_run box35051_5_gram3_left_eq box35051_5_gram3_right_eq box35051_5_gram4_checked box35051_5_gram5_checked

private theorem box35051_5_gram6_run : box35051_5_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_5_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_5_gram2_right

private def box35051_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram2_right 0 0 1 9 (58129398014004) false).map Grid.toRows)
private def box35051_5_gram6_left : Option (Grid 11) := box35051_5_gram6_leftRows.map Grid.ofRows
private theorem box35051_5_gram6_left_eq : splitChild? row35051Orientation.signs box35051_5_gram2_right 0 0 1 9 (58129398014004) false = box35051_5_gram6_left := by decide +kernel

private def box35051_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram2_right 0 0 1 9 (58129398014004) true).map Grid.toRows)
private def box35051_5_gram6_right : Option (Grid 11) := box35051_5_gram6_rightRows.map Grid.ofRows
private theorem box35051_5_gram6_right_eq : splitChild? row35051Orientation.signs box35051_5_gram2_right 0 0 1 9 (58129398014004) true = box35051_5_gram6_right := by decide +kernel

private def box35051_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram6_left.bind (run row35051Orientation.signs 8 0x9083809190838091504181939083849154918091403191848193a083849143918091))).map Grid.toRows)
private def box35051_5_gram7_run0 : Option (Grid 11) := box35051_5_gram7_run0Rows.map Grid.ofRows
private theorem box35051_5_gram7_run0_eq : (box35051_5_gram6_left.bind (run row35051Orientation.signs 8 0x9083809190838091504181939083849154918091403191848193a083849143918091)) = box35051_5_gram7_run0 := by decide +kernel

private def box35051_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram7_run0.bind (run row35051Orientation.signs 8 0x908380919083809150418193908384915491))).map Grid.toRows)
private def box35051_5_gram7_run8 : Option (Grid 11) := box35051_5_gram7_run8Rows.map Grid.ofRows
private theorem box35051_5_gram7_run8_eq : (box35051_5_gram7_run0.bind (run row35051Orientation.signs 8 0x908380919083809150418193908384915491)) = box35051_5_gram7_run8 := by decide +kernel

private def box35051_5_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram7_run8.bind (run row35051Orientation.signs 1 0x9083))).map Grid.toRows)
private def box35051_5_gram7_run16 : Option (Grid 11) := box35051_5_gram7_run16Rows.map Grid.ofRows
private theorem box35051_5_gram7_run16_eq : (box35051_5_gram7_run8.bind (run row35051Orientation.signs 1 0x9083)) = box35051_5_gram7_run16 := by decide +kernel

private theorem box35051_5_gram7_run : box35051_5_gram6_left.bind (run row35051Orientation.signs 17 0x9083809190838091504181939083849154918091403191848193a083849143918091) = box35051_5_gram7_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x9083809190838091504181939083849154918091403191848193a083849143918091 box35051_5_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x908380919083809150418193908384915491 box35051_5_gram7_run8_eq (box35051_5_gram7_run16_eq))

private def box35051_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram7_run16 0 0 5 9 (-124742090374403) false).map Grid.toRows)
private def box35051_5_gram7_left : Option (Grid 11) := box35051_5_gram7_leftRows.map Grid.ofRows
private theorem box35051_5_gram7_left_eq : splitChild? row35051Orientation.signs box35051_5_gram7_run16 0 0 5 9 (-124742090374403) false = box35051_5_gram7_left := by decide +kernel

private def box35051_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram7_run16 0 0 5 9 (-124742090374403) true).map Grid.toRows)
private def box35051_5_gram7_right : Option (Grid 11) := box35051_5_gram7_rightRows.map Grid.ofRows
private theorem box35051_5_gram7_right_eq : splitChild? row35051Orientation.signs box35051_5_gram7_run16 0 0 5 9 (-124742090374403) true = box35051_5_gram7_right := by decide +kernel

private def box35051_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram7_left.bind (run row35051Orientation.signs 2 0xa3988593))).map Grid.toRows)
private def box35051_5_gram8_run0 : Option (Grid 11) := box35051_5_gram8_run0Rows.map Grid.ofRows
private theorem box35051_5_gram8_run0_eq : (box35051_5_gram7_left.bind (run row35051Orientation.signs 2 0xa3988593)) = box35051_5_gram8_run0 := by decide +kernel

private theorem box35051_5_gram8_run : box35051_5_gram7_left.bind (run row35051Orientation.signs 2 0xa3988593) = box35051_5_gram8_run0 :=
  box35051_5_gram8_run0_eq

private def box35051_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram8_run0 0 0 1 9 (43325033471790) false).map Grid.toRows)
private def box35051_5_gram8_left : Option (Grid 11) := box35051_5_gram8_leftRows.map Grid.ofRows
private theorem box35051_5_gram8_left_eq : splitChild? row35051Orientation.signs box35051_5_gram8_run0 0 0 1 9 (43325033471790) false = box35051_5_gram8_left := by decide +kernel

private def box35051_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram8_run0 0 0 1 9 (43325033471790) true).map Grid.toRows)
private def box35051_5_gram8_right : Option (Grid 11) := box35051_5_gram8_rightRows.map Grid.ofRows
private theorem box35051_5_gram8_right_eq : splitChild? row35051Orientation.signs box35051_5_gram8_run0 0 0 1 9 (43325033471790) true = box35051_5_gram8_right := by decide +kernel

private def box35051_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram8_left.bind (run row35051Orientation.signs 8 0x32a5a27452635391a48042503250a386a6958695a095a98580935263914385915491539143918091509140919041))).map Grid.toRows)
private def box35051_5_gram9_run0 : Option (Grid 11) := box35051_5_gram9_run0Rows.map Grid.ofRows
private theorem box35051_5_gram9_run0_eq : (box35051_5_gram8_left.bind (run row35051Orientation.signs 8 0x32a5a27452635391a48042503250a386a6958695a095a98580935263914385915491539143918091509140919041)) = box35051_5_gram9_run0 := by decide +kernel

private def box35051_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram9_run0.bind (run row35051Orientation.signs 8 0x32a5a27452635391a48042503250a386a6958695a095a985809352639143))).map Grid.toRows)
private def box35051_5_gram9_run8 : Option (Grid 11) := box35051_5_gram9_run8Rows.map Grid.ofRows
private theorem box35051_5_gram9_run8_eq : (box35051_5_gram9_run0.bind (run row35051Orientation.signs 8 0x32a5a27452635391a48042503250a386a6958695a095a985809352639143)) = box35051_5_gram9_run8 := by decide +kernel

private def box35051_5_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram9_run8.bind (run row35051Orientation.signs 7 0x32a5a27452635391a48042503250))).map Grid.toRows)
private def box35051_5_gram9_run16 : Option (Grid 11) := box35051_5_gram9_run16Rows.map Grid.ofRows
private theorem box35051_5_gram9_run16_eq : (box35051_5_gram9_run8.bind (run row35051Orientation.signs 7 0x32a5a27452635391a48042503250)) = box35051_5_gram9_run16 := by decide +kernel

private theorem box35051_5_gram9_run : box35051_5_gram8_left.bind (run row35051Orientation.signs 23 0x32a5a27452635391a48042503250a386a6958695a095a98580935263914385915491539143918091509140919041) = box35051_5_gram9_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x32a5a27452635391a48042503250a386a6958695a095a98580935263914385915491539143918091509140919041 box35051_5_gram9_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x32a5a27452635391a48042503250a386a6958695a095a985809352639143 box35051_5_gram9_run8_eq (box35051_5_gram9_run16_eq))

def box35051_5_gram9 : Tree 11 := .close 23 0x32a5a27452635391a48042503250a386a6958695a095a98580935263914385915491539143918091509140919041
private theorem box35051_5_gram9_checked : box35051_5_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram9_run (by decide +kernel)

private def box35051_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram8_right.bind (run row35051Orientation.signs 3 0x809181939031))).map Grid.toRows)
private def box35051_5_gram10_run0 : Option (Grid 11) := box35051_5_gram10_run0Rows.map Grid.ofRows
private theorem box35051_5_gram10_run0_eq : (box35051_5_gram8_right.bind (run row35051Orientation.signs 3 0x809181939031)) = box35051_5_gram10_run0 := by decide +kernel

private theorem box35051_5_gram10_run : box35051_5_gram8_right.bind (run row35051Orientation.signs 3 0x809181939031) = box35051_5_gram10_run0 :=
  box35051_5_gram10_run0_eq

private def box35051_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram10_run0 0 0 5 9 (-136751229366390) false).map Grid.toRows)
private def box35051_5_gram10_left : Option (Grid 11) := box35051_5_gram10_leftRows.map Grid.ofRows
private theorem box35051_5_gram10_left_eq : splitChild? row35051Orientation.signs box35051_5_gram10_run0 0 0 5 9 (-136751229366390) false = box35051_5_gram10_left := by decide +kernel

private def box35051_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram10_run0 0 0 5 9 (-136751229366390) true).map Grid.toRows)
private def box35051_5_gram10_right : Option (Grid 11) := box35051_5_gram10_rightRows.map Grid.ofRows
private theorem box35051_5_gram10_right_eq : splitChild? row35051Orientation.signs box35051_5_gram10_run0 0 0 5 9 (-136751229366390) true = box35051_5_gram10_right := by decide +kernel

private def box35051_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram10_left.bind (run row35051Orientation.signs 8 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653a453642042a7a486a386a263a653a386a6958695a98560948593645354915091))).map Grid.toRows)
private def box35051_5_gram11_run0 : Option (Grid 11) := box35051_5_gram11_run0Rows.map Grid.ofRows
private theorem box35051_5_gram11_run0_eq : (box35051_5_gram10_left.bind (run row35051Orientation.signs 8 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653a453642042a7a486a386a263a653a386a6958695a98560948593645354915091)) = box35051_5_gram11_run0 := by decide +kernel

private def box35051_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram11_run0.bind (run row35051Orientation.signs 8 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653a453642042a7a486a386a263a653a386))).map Grid.toRows)
private def box35051_5_gram11_run8 : Option (Grid 11) := box35051_5_gram11_run8Rows.map Grid.ofRows
private theorem box35051_5_gram11_run8_eq : (box35051_5_gram11_run0.bind (run row35051Orientation.signs 8 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653a453642042a7a486a386a263a653a386)) = box35051_5_gram11_run8 := by decide +kernel

private def box35051_5_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram11_run8.bind (run row35051Orientation.signs 8 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653))).map Grid.toRows)
private def box35051_5_gram11_run16 : Option (Grid 11) := box35051_5_gram11_run16Rows.map Grid.ofRows
private theorem box35051_5_gram11_run16_eq : (box35051_5_gram11_run8.bind (run row35051Orientation.signs 8 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653)) = box35051_5_gram11_run16 := by decide +kernel

private def box35051_5_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram11_run16.bind (run row35051Orientation.signs 8 0x504252915091924150212190928082405240823042a754963254))).map Grid.toRows)
private def box35051_5_gram11_run24 : Option (Grid 11) := box35051_5_gram11_run24Rows.map Grid.ofRows
private theorem box35051_5_gram11_run24_eq : (box35051_5_gram11_run16.bind (run row35051Orientation.signs 8 0x504252915091924150212190928082405240823042a754963254)) = box35051_5_gram11_run24 := by decide +kernel

private def box35051_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram11_run24.bind (run row35051Orientation.signs 5 0x50425291509192415021))).map Grid.toRows)
private def box35051_5_gram11_run32 : Option (Grid 11) := box35051_5_gram11_run32Rows.map Grid.ofRows
private theorem box35051_5_gram11_run32_eq : (box35051_5_gram11_run24.bind (run row35051Orientation.signs 5 0x50425291509192415021)) = box35051_5_gram11_run32 := by decide +kernel

private theorem box35051_5_gram11_run : box35051_5_gram10_left.bind (run row35051Orientation.signs 37 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653a453642042a7a486a386a263a653a386a6958695a98560948593645354915091) = box35051_5_gram11_run32 :=
  run_from_eq row35051Orientation.signs 8 29 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653a453642042a7a486a386a263a653a386a6958695a98560948593645354915091 box35051_5_gram11_run0_eq (run_from_eq row35051Orientation.signs 8 21 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653a453642042a7a486a386a263a653a386 box35051_5_gram11_run8_eq (run_from_eq row35051Orientation.signs 8 13 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653 box35051_5_gram11_run16_eq (run_from_eq row35051Orientation.signs 8 5 0x504252915091924150212190928082405240823042a754963254 box35051_5_gram11_run24_eq (box35051_5_gram11_run32_eq))))

def box35051_5_gram11 : Tree 11 := .close 37 0x504252915091924150212190928082405240823042a754963254a4535042642042a75496a386a263a653a453642042a7a486a386a263a653a386a6958695a98560948593645354915091
private theorem box35051_5_gram11_checked : box35051_5_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram11_run (by decide +kernel)

private def box35051_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram10_right.bind (run row35051Orientation.signs 8 0xa274a263a653a453549042503250a386a69586956395859153915091))).map Grid.toRows)
private def box35051_5_gram12_run0 : Option (Grid 11) := box35051_5_gram12_run0Rows.map Grid.ofRows
private theorem box35051_5_gram12_run0_eq : (box35051_5_gram10_right.bind (run row35051Orientation.signs 8 0xa274a263a653a453549042503250a386a69586956395859153915091)) = box35051_5_gram12_run0 := by decide +kernel

private def box35051_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram12_run0.bind (run row35051Orientation.signs 6 0xa274a263a653a45354904250))).map Grid.toRows)
private def box35051_5_gram12_run8 : Option (Grid 11) := box35051_5_gram12_run8Rows.map Grid.ofRows
private theorem box35051_5_gram12_run8_eq : (box35051_5_gram12_run0.bind (run row35051Orientation.signs 6 0xa274a263a653a45354904250)) = box35051_5_gram12_run8 := by decide +kernel

private theorem box35051_5_gram12_run : box35051_5_gram10_right.bind (run row35051Orientation.signs 14 0xa274a263a653a453549042503250a386a69586956395859153915091) = box35051_5_gram12_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa274a263a653a453549042503250a386a69586956395859153915091 box35051_5_gram12_run0_eq (box35051_5_gram12_run8_eq)

def box35051_5_gram12 : Tree 11 := .close 14 0xa274a263a653a453549042503250a386a69586956395859153915091
private theorem box35051_5_gram12_checked : box35051_5_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram12_run (by decide +kernel)

def box35051_5_gram10 : Tree 11 := .split 3 0x809181939031 5 9 (-136751229366390) box35051_5_gram11 box35051_5_gram12
private theorem box35051_5_gram10_checked : box35051_5_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram10_run box35051_5_gram10_left_eq box35051_5_gram10_right_eq box35051_5_gram11_checked box35051_5_gram12_checked

def box35051_5_gram8 : Tree 11 := .split 2 0xa3988593 1 9 (43325033471790) box35051_5_gram9 box35051_5_gram10
private theorem box35051_5_gram8_checked : box35051_5_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram8_run box35051_5_gram8_left_eq box35051_5_gram8_right_eq box35051_5_gram9_checked box35051_5_gram10_checked

private def box35051_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram7_right.bind (run row35051Orientation.signs 8 0x542042a75296a4859265a2635263a65392538541534150415490a4803250a398a695a09580915091))).map Grid.toRows)
private def box35051_5_gram13_run0 : Option (Grid 11) := box35051_5_gram13_run0Rows.map Grid.ofRows
private theorem box35051_5_gram13_run0_eq : (box35051_5_gram7_right.bind (run row35051Orientation.signs 8 0x542042a75296a4859265a2635263a65392538541534150415490a4803250a398a695a09580915091)) = box35051_5_gram13_run0 := by decide +kernel

private def box35051_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram13_run0.bind (run row35051Orientation.signs 8 0x542042a75296a4859265a2635263a6539253854153415041))).map Grid.toRows)
private def box35051_5_gram13_run8 : Option (Grid 11) := box35051_5_gram13_run8Rows.map Grid.ofRows
private theorem box35051_5_gram13_run8_eq : (box35051_5_gram13_run0.bind (run row35051Orientation.signs 8 0x542042a75296a4859265a2635263a6539253854153415041)) = box35051_5_gram13_run8 := by decide +kernel

private def box35051_5_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram13_run8.bind (run row35051Orientation.signs 4 0x542042a75296a485))).map Grid.toRows)
private def box35051_5_gram13_run16 : Option (Grid 11) := box35051_5_gram13_run16Rows.map Grid.ofRows
private theorem box35051_5_gram13_run16_eq : (box35051_5_gram13_run8.bind (run row35051Orientation.signs 4 0x542042a75296a485)) = box35051_5_gram13_run16 := by decide +kernel

private theorem box35051_5_gram13_run : box35051_5_gram7_right.bind (run row35051Orientation.signs 20 0x542042a75296a4859265a2635263a65392538541534150415490a4803250a398a695a09580915091) = box35051_5_gram13_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x542042a75296a4859265a2635263a65392538541534150415490a4803250a398a695a09580915091 box35051_5_gram13_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x542042a75296a4859265a2635263a6539253854153415041 box35051_5_gram13_run8_eq (box35051_5_gram13_run16_eq))

def box35051_5_gram13 : Tree 11 := .close 20 0x542042a75296a4859265a2635263a65392538541534150415490a4803250a398a695a09580915091
private theorem box35051_5_gram13_checked : box35051_5_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram13_run (by decide +kernel)

def box35051_5_gram7 : Tree 11 := .split 17 0x9083809190838091504181939083849154918091403191848193a083849143918091 5 9 (-124742090374403) box35051_5_gram8 box35051_5_gram13
private theorem box35051_5_gram7_checked : box35051_5_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram7_run box35051_5_gram7_left_eq box35051_5_gram7_right_eq box35051_5_gram8_checked box35051_5_gram13_checked

private def box35051_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram6_right.bind (run row35051Orientation.signs 3 0x403181934391))).map Grid.toRows)
private def box35051_5_gram14_run0 : Option (Grid 11) := box35051_5_gram14_run0Rows.map Grid.ofRows
private theorem box35051_5_gram14_run0_eq : (box35051_5_gram6_right.bind (run row35051Orientation.signs 3 0x403181934391)) = box35051_5_gram14_run0 := by decide +kernel

private theorem box35051_5_gram14_run : box35051_5_gram6_right.bind (run row35051Orientation.signs 3 0x403181934391) = box35051_5_gram14_run0 :=
  box35051_5_gram14_run0_eq

private def box35051_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram14_run0 0 0 5 9 (-124742090374403) false).map Grid.toRows)
private def box35051_5_gram14_left : Option (Grid 11) := box35051_5_gram14_leftRows.map Grid.ofRows
private theorem box35051_5_gram14_left_eq : splitChild? row35051Orientation.signs box35051_5_gram14_run0 0 0 5 9 (-124742090374403) false = box35051_5_gram14_left := by decide +kernel

private def box35051_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram14_run0 0 0 5 9 (-124742090374403) true).map Grid.toRows)
private def box35051_5_gram14_right : Option (Grid 11) := box35051_5_gram14_rightRows.map Grid.ofRows
private theorem box35051_5_gram14_right_eq : splitChild? row35051Orientation.signs box35051_5_gram14_run0 0 0 5 9 (-124742090374403) true = box35051_5_gram14_right := by decide +kernel

private def box35051_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram14_left.bind (run row35051Orientation.signs 5 0xa69586956195a9858593))).map Grid.toRows)
private def box35051_5_gram15_run0 : Option (Grid 11) := box35051_5_gram15_run0Rows.map Grid.ofRows
private theorem box35051_5_gram15_run0_eq : (box35051_5_gram14_left.bind (run row35051Orientation.signs 5 0xa69586956195a9858593)) = box35051_5_gram15_run0 := by decide +kernel

private theorem box35051_5_gram15_run : box35051_5_gram14_left.bind (run row35051Orientation.signs 5 0xa69586956195a9858593) = box35051_5_gram15_run0 :=
  box35051_5_gram15_run0_eq

private def box35051_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram15_run0 0 0 1 9 (73942589533346) false).map Grid.toRows)
private def box35051_5_gram15_left : Option (Grid 11) := box35051_5_gram15_leftRows.map Grid.ofRows
private theorem box35051_5_gram15_left_eq : splitChild? row35051Orientation.signs box35051_5_gram15_run0 0 0 1 9 (73942589533346) false = box35051_5_gram15_left := by decide +kernel

private def box35051_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram15_run0 0 0 1 9 (73942589533346) true).map Grid.toRows)
private def box35051_5_gram15_right : Option (Grid 11) := box35051_5_gram15_rightRows.map Grid.ofRows
private theorem box35051_5_gram15_right_eq : splitChild? row35051Orientation.signs box35051_5_gram15_run0 0 0 1 9 (73942589533346) true = box35051_5_gram15_right := by decide +kernel

private def box35051_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram15_left.bind (run row35051Orientation.signs 7 0xa381a18640318230439180919031))).map Grid.toRows)
private def box35051_5_gram16_run0 : Option (Grid 11) := box35051_5_gram16_run0Rows.map Grid.ofRows
private theorem box35051_5_gram16_run0_eq : (box35051_5_gram15_left.bind (run row35051Orientation.signs 7 0xa381a18640318230439180919031)) = box35051_5_gram16_run0 := by decide +kernel

private theorem box35051_5_gram16_run : box35051_5_gram15_left.bind (run row35051Orientation.signs 7 0xa381a18640318230439180919031) = box35051_5_gram16_run0 :=
  box35051_5_gram16_run0_eq

private def box35051_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram16_run0 0 0 5 9 (-136751229366390) false).map Grid.toRows)
private def box35051_5_gram16_left : Option (Grid 11) := box35051_5_gram16_leftRows.map Grid.ofRows
private theorem box35051_5_gram16_left_eq : splitChild? row35051Orientation.signs box35051_5_gram16_run0 0 0 5 9 (-136751229366390) false = box35051_5_gram16_left := by decide +kernel

private def box35051_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram16_run0 0 0 5 9 (-136751229366390) true).map Grid.toRows)
private def box35051_5_gram16_right : Option (Grid 11) := box35051_5_gram16_rightRows.map Grid.ofRows
private theorem box35051_5_gram16_right_eq : splitChild? row35051Orientation.signs box35051_5_gram16_run0 0 0 5 9 (-136751229366390) true = box35051_5_gram16_right := by decide +kernel

private def box35051_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram16_left.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a45382612160a386a69586956195a9856094859364535491))).map Grid.toRows)
private def box35051_5_gram17_run0 : Option (Grid 11) := box35051_5_gram17_run0Rows.map Grid.ofRows
private theorem box35051_5_gram17_run0_eq : (box35051_5_gram16_left.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a45382612160a386a69586956195a9856094859364535491)) = box35051_5_gram17_run0 := by decide +kernel

private def box35051_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram17_run0.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a45382612160a386))).map Grid.toRows)
private def box35051_5_gram17_run8 : Option (Grid 11) := box35051_5_gram17_run8Rows.map Grid.ofRows
private theorem box35051_5_gram17_run8_eq : (box35051_5_gram17_run0.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a45382612160a386)) = box35051_5_gram17_run8 := by decide +kernel

private def box35051_5_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram17_run8.bind (run row35051Orientation.signs 2 0x92809240))).map Grid.toRows)
private def box35051_5_gram17_run16 : Option (Grid 11) := box35051_5_gram17_run16Rows.map Grid.ofRows
private theorem box35051_5_gram17_run16_eq : (box35051_5_gram17_run8.bind (run row35051Orientation.signs 2 0x92809240)) = box35051_5_gram17_run16 := by decide +kernel

private theorem box35051_5_gram17_run : box35051_5_gram16_left.bind (run row35051Orientation.signs 18 0x92809240824042a7a263a653a45382612160a386a69586956195a9856094859364535491) = box35051_5_gram17_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x92809240824042a7a263a653a45382612160a386a69586956195a9856094859364535491 box35051_5_gram17_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x92809240824042a7a263a653a45382612160a386 box35051_5_gram17_run8_eq (box35051_5_gram17_run16_eq))

def box35051_5_gram17 : Tree 11 := .close 18 0x92809240824042a7a263a653a45382612160a386a69586956195a9856094859364535491
private theorem box35051_5_gram17_checked : box35051_5_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram17_run (by decide +kernel)

private def box35051_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram16_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a65350915031a490a38686956395a985859354935391))).map Grid.toRows)
private def box35051_5_gram18_run0 : Option (Grid 11) := box35051_5_gram18_run0Rows.map Grid.ofRows
private theorem box35051_5_gram18_run0_eq : (box35051_5_gram16_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a65350915031a490a38686956395a985859354935391)) = box35051_5_gram18_run0 := by decide +kernel

private def box35051_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram18_run0.bind (run row35051Orientation.signs 7 0x542042a7a2635263a65350915031))).map Grid.toRows)
private def box35051_5_gram18_run8 : Option (Grid 11) := box35051_5_gram18_run8Rows.map Grid.ofRows
private theorem box35051_5_gram18_run8_eq : (box35051_5_gram18_run0.bind (run row35051Orientation.signs 7 0x542042a7a2635263a65350915031)) = box35051_5_gram18_run8 := by decide +kernel

private theorem box35051_5_gram18_run : box35051_5_gram16_right.bind (run row35051Orientation.signs 15 0x542042a7a2635263a65350915031a490a38686956395a985859354935391) = box35051_5_gram18_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x542042a7a2635263a65350915031a490a38686956395a985859354935391 box35051_5_gram18_run0_eq (box35051_5_gram18_run8_eq)

def box35051_5_gram18 : Tree 11 := .close 15 0x542042a7a2635263a65350915031a490a38686956395a985859354935391
private theorem box35051_5_gram18_checked : box35051_5_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram18_run (by decide +kernel)

def box35051_5_gram16 : Tree 11 := .split 7 0xa381a18640318230439180919031 5 9 (-136751229366390) box35051_5_gram17 box35051_5_gram18
private theorem box35051_5_gram16_checked : box35051_5_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram16_run box35051_5_gram16_left_eq box35051_5_gram16_right_eq box35051_5_gram17_checked box35051_5_gram18_checked

private def box35051_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram15_right.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381a051543140312160a18661956094849381936453869154914391509140919031))).map Grid.toRows)
private def box35051_5_gram19_run0 : Option (Grid 11) := box35051_5_gram19_run0Rows.map Grid.ofRows
private theorem box35051_5_gram19_run0_eq : (box35051_5_gram15_right.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381a051543140312160a18661956094849381936453869154914391509140919031)) = box35051_5_gram19_run0 := by decide +kernel

private def box35051_5_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram19_run0.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381a051543140312160a186619560948493))).map Grid.toRows)
private def box35051_5_gram19_run8 : Option (Grid 11) := box35051_5_gram19_run8Rows.map Grid.ofRows
private theorem box35051_5_gram19_run8_eq : (box35051_5_gram19_run0.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381a051543140312160a186619560948493)) = box35051_5_gram19_run8 := by decide +kernel

private def box35051_5_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram19_run8.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381))).map Grid.toRows)
private def box35051_5_gram19_run16 : Option (Grid 11) := box35051_5_gram19_run16Rows.map Grid.ofRows
private theorem box35051_5_gram19_run16_eq : (box35051_5_gram19_run8.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381)) = box35051_5_gram19_run16 := by decide +kernel

private def box35051_5_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram19_run16.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a480216097408740))).map Grid.toRows)
private def box35051_5_gram19_run24 : Option (Grid 11) := box35051_5_gram19_run24Rows.map Grid.ofRows
private theorem box35051_5_gram19_run24_eq : (box35051_5_gram19_run16.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a480216097408740)) = box35051_5_gram19_run24 := by decide +kernel

private def box35051_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram19_run24.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386))).map Grid.toRows)
private def box35051_5_gram19_run32 : Option (Grid 11) := box35051_5_gram19_run32Rows.map Grid.ofRows
private theorem box35051_5_gram19_run32_eq : (box35051_5_gram19_run24.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386)) = box35051_5_gram19_run32 := by decide +kernel

private def box35051_5_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram19_run32.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190))).map Grid.toRows)
private def box35051_5_gram19_run40 : Option (Grid 11) := box35051_5_gram19_run40Rows.map Grid.ofRows
private theorem box35051_5_gram19_run40_eq : (box35051_5_gram19_run32.bind (run row35051Orientation.signs 8 0x705475a354a370927382a4729742a2517341924132419231423150212190)) = box35051_5_gram19_run40 := by decide +kernel

private def box35051_5_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram19_run40.bind (run row35051Orientation.signs 7 0x705475a354a370927382a4729742))).map Grid.toRows)
private def box35051_5_gram19_run48 : Option (Grid 11) := box35051_5_gram19_run48Rows.map Grid.ofRows
private theorem box35051_5_gram19_run48_eq : (box35051_5_gram19_run40.bind (run row35051Orientation.signs 7 0x705475a354a370927382a4729742)) = box35051_5_gram19_run48 := by decide +kernel

private theorem box35051_5_gram19_run : box35051_5_gram15_right.bind (run row35051Orientation.signs 55 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381a051543140312160a18661956094849381936453869154914391509140919031) = box35051_5_gram19_run48 :=
  run_from_eq row35051Orientation.signs 8 47 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381a051543140312160a18661956094849381936453869154914391509140919031 box35051_5_gram19_run0_eq (run_from_eq row35051Orientation.signs 8 39 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381a051543140312160a186619560948493 box35051_5_gram19_run8_eq (run_from_eq row35051Orientation.signs 8 31 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381 box35051_5_gram19_run16_eq (run_from_eq row35051Orientation.signs 8 23 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a480216097408740 box35051_5_gram19_run24_eq (run_from_eq row35051Orientation.signs 8 15 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386 box35051_5_gram19_run32_eq (run_from_eq row35051Orientation.signs 8 7 0x705475a354a370927382a4729742a2517341924132419231423150212190 box35051_5_gram19_run40_eq (box35051_5_gram19_run48_eq))))))

def box35051_5_gram19 : Tree 11 := .close 55 0x705475a354a370927382a4729742a2517341924132419231423150212190928082405240321075a882a742a7a386a1867194a263a653a48021609740874061203210a3866094706286918091a381a051543140312160a18661956094849381936453869154914391509140919031
private theorem box35051_5_gram19_checked : box35051_5_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram19_run (by decide +kernel)

def box35051_5_gram15 : Tree 11 := .split 5 0xa69586956195a9858593 1 9 (73942589533346) box35051_5_gram16 box35051_5_gram19
private theorem box35051_5_gram15_checked : box35051_5_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram15_run box35051_5_gram15_left_eq box35051_5_gram15_right_eq box35051_5_gram16_checked box35051_5_gram19_checked

private def box35051_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram14_right.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_5_gram20_run0 : Option (Grid 11) := box35051_5_gram20_run0Rows.map Grid.ofRows
private theorem box35051_5_gram20_run0_eq : (box35051_5_gram14_right.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_5_gram20_run0 := by decide +kernel

private theorem box35051_5_gram20_run : box35051_5_gram14_right.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_5_gram20_run0 :=
  box35051_5_gram20_run0_eq

private def box35051_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram20_run0 0 0 1 9 (73942589533346) false).map Grid.toRows)
private def box35051_5_gram20_left : Option (Grid 11) := box35051_5_gram20_leftRows.map Grid.ofRows
private theorem box35051_5_gram20_left_eq : splitChild? row35051Orientation.signs box35051_5_gram20_run0 0 0 1 9 (73942589533346) false = box35051_5_gram20_left := by decide +kernel

private def box35051_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram20_run0 0 0 1 9 (73942589533346) true).map Grid.toRows)
private def box35051_5_gram20_right : Option (Grid 11) := box35051_5_gram20_rightRows.map Grid.ofRows
private theorem box35051_5_gram20_right_eq : splitChild? row35051Orientation.signs box35051_5_gram20_run0 0 0 1 9 (73942589533346) true = box35051_5_gram20_right := by decide +kernel

private def box35051_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram20_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a48092504250a095a985a08385915491809150919031))).map Grid.toRows)
private def box35051_5_gram21_run0 : Option (Grid 11) := box35051_5_gram21_run0Rows.map Grid.ofRows
private theorem box35051_5_gram21_run0_eq : (box35051_5_gram20_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a48092504250a095a985a08385915491809150919031)) = box35051_5_gram21_run0 := by decide +kernel

private def box35051_5_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram21_run0.bind (run row35051Orientation.signs 6 0x42a7a296a695a48092504250))).map Grid.toRows)
private def box35051_5_gram21_run8 : Option (Grid 11) := box35051_5_gram21_run8Rows.map Grid.ofRows
private theorem box35051_5_gram21_run8_eq : (box35051_5_gram21_run0.bind (run row35051Orientation.signs 6 0x42a7a296a695a48092504250)) = box35051_5_gram21_run8 := by decide +kernel

private theorem box35051_5_gram21_run : box35051_5_gram20_left.bind (run row35051Orientation.signs 14 0x42a7a296a695a48092504250a095a985a08385915491809150919031) = box35051_5_gram21_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x42a7a296a695a48092504250a095a985a08385915491809150919031 box35051_5_gram21_run0_eq (box35051_5_gram21_run8_eq)

def box35051_5_gram21 : Tree 11 := .close 14 0x42a7a296a695a48092504250a095a985a08385915491809150919031
private theorem box35051_5_gram21_checked : box35051_5_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram21_run (by decide +kernel)

private def box35051_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram20_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26332102180a39882a7a6958741a48071949740a09570626094645380915481403184938193a08354914391809150919031))).map Grid.toRows)
private def box35051_5_gram22_run0 : Option (Grid 11) := box35051_5_gram22_run0Rows.map Grid.ofRows
private theorem box35051_5_gram22_run0_eq : (box35051_5_gram20_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26332102180a39882a7a6958741a48071949740a09570626094645380915481403184938193a08354914391809150919031)) = box35051_5_gram22_run0 := by decide +kernel

private def box35051_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram22_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26332102180a39882a7a6958741a48071949740a095706260946453809154814031))).map Grid.toRows)
private def box35051_5_gram22_run8 : Option (Grid 11) := box35051_5_gram22_run8Rows.map Grid.ofRows
private theorem box35051_5_gram22_run8_eq : (box35051_5_gram22_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26332102180a39882a7a6958741a48071949740a095706260946453809154814031)) = box35051_5_gram22_run8 := by decide +kernel

private def box35051_5_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram22_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26332102180a39882a7a6958741a4807194))).map Grid.toRows)
private def box35051_5_gram22_run16 : Option (Grid 11) := box35051_5_gram22_run16Rows.map Grid.ofRows
private theorem box35051_5_gram22_run16_eq : (box35051_5_gram22_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26332102180a39882a7a6958741a4807194)) = box35051_5_gram22_run16 := by decide +kernel

private def box35051_5_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram22_run16.bind (run row35051Orientation.signs 6 0x32808240324082a742a7a263))).map Grid.toRows)
private def box35051_5_gram22_run24 : Option (Grid 11) := box35051_5_gram22_run24Rows.map Grid.ofRows
private theorem box35051_5_gram22_run24_eq : (box35051_5_gram22_run16.bind (run row35051Orientation.signs 6 0x32808240324082a742a7a263)) = box35051_5_gram22_run24 := by decide +kernel

private theorem box35051_5_gram22_run : box35051_5_gram20_right.bind (run row35051Orientation.signs 30 0x32808240324082a742a7a26332102180a39882a7a6958741a48071949740a09570626094645380915481403184938193a08354914391809150919031) = box35051_5_gram22_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x32808240324082a742a7a26332102180a39882a7a6958741a48071949740a09570626094645380915481403184938193a08354914391809150919031 box35051_5_gram22_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x32808240324082a742a7a26332102180a39882a7a6958741a48071949740a095706260946453809154814031 box35051_5_gram22_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x32808240324082a742a7a26332102180a39882a7a6958741a4807194 box35051_5_gram22_run16_eq (box35051_5_gram22_run24_eq)))

def box35051_5_gram22 : Tree 11 := .close 30 0x32808240324082a742a7a26332102180a39882a7a6958741a48071949740a09570626094645380915481403184938193a08354914391809150919031
private theorem box35051_5_gram22_checked : box35051_5_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram22_run (by decide +kernel)

def box35051_5_gram20 : Tree 11 := .split 2 0xa9858593 1 9 (73942589533346) box35051_5_gram21 box35051_5_gram22
private theorem box35051_5_gram20_checked : box35051_5_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram20_run box35051_5_gram20_left_eq box35051_5_gram20_right_eq box35051_5_gram21_checked box35051_5_gram22_checked

def box35051_5_gram14 : Tree 11 := .split 3 0x403181934391 5 9 (-124742090374403) box35051_5_gram15 box35051_5_gram20
private theorem box35051_5_gram14_checked : box35051_5_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram14_run box35051_5_gram14_left_eq box35051_5_gram14_right_eq box35051_5_gram15_checked box35051_5_gram20_checked

def box35051_5_gram6 : Tree 11 := .split 0 0x0 1 9 (58129398014004) box35051_5_gram7 box35051_5_gram14
private theorem box35051_5_gram6_checked : box35051_5_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram6_run box35051_5_gram6_left_eq box35051_5_gram6_right_eq box35051_5_gram7_checked box35051_5_gram14_checked

def box35051_5_gram2 : Tree 11 := .split 2 0x85318193 5 9 (-148760368358377) box35051_5_gram3 box35051_5_gram6
private theorem box35051_5_gram2_checked : box35051_5_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram2_run box35051_5_gram2_left_eq box35051_5_gram2_right_eq box35051_5_gram3_checked box35051_5_gram6_checked

private theorem box35051_5_gram23_run : box35051_5_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_5_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_5_gram1_right

private def box35051_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram1_right 0 0 5 9 (-135573590971088) false).map Grid.toRows)
private def box35051_5_gram23_left : Option (Grid 11) := box35051_5_gram23_leftRows.map Grid.ofRows
private theorem box35051_5_gram23_left_eq : splitChild? row35051Orientation.signs box35051_5_gram1_right 0 0 5 9 (-135573590971088) false = box35051_5_gram23_left := by decide +kernel

private def box35051_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram1_right 0 0 5 9 (-135573590971088) true).map Grid.toRows)
private def box35051_5_gram23_right : Option (Grid 11) := box35051_5_gram23_rightRows.map Grid.ofRows
private theorem box35051_5_gram23_right_eq : splitChild? row35051Orientation.signs box35051_5_gram1_right 0 0 5 9 (-135573590971088) true = box35051_5_gram23_right := by decide +kernel

private def box35051_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram23_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_5_gram24_run0 : Option (Grid 11) := box35051_5_gram24_run0Rows.map Grid.ofRows
private theorem box35051_5_gram24_run0_eq : (box35051_5_gram23_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_5_gram24_run0 := by decide +kernel

private theorem box35051_5_gram24_run : box35051_5_gram23_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_5_gram24_run0 :=
  box35051_5_gram24_run0_eq

def box35051_5_gram24 : Tree 11 := .close 1 0x9051
private theorem box35051_5_gram24_checked : box35051_5_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram24_run (by decide +kernel)

private def box35051_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram23_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593))).map Grid.toRows)
private def box35051_5_gram25_run0 : Option (Grid 11) := box35051_5_gram25_run0Rows.map Grid.ofRows
private theorem box35051_5_gram25_run0_eq : (box35051_5_gram23_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593)) = box35051_5_gram25_run0 := by decide +kernel

private theorem box35051_5_gram25_run : box35051_5_gram23_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593) = box35051_5_gram25_run0 :=
  box35051_5_gram25_run0_eq

private def box35051_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram25_run0 0 0 1 9 (121382164091372) false).map Grid.toRows)
private def box35051_5_gram25_left : Option (Grid 11) := box35051_5_gram25_leftRows.map Grid.ofRows
private theorem box35051_5_gram25_left_eq : splitChild? row35051Orientation.signs box35051_5_gram25_run0 0 0 1 9 (121382164091372) false = box35051_5_gram25_left := by decide +kernel

private def box35051_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram25_run0 0 0 1 9 (121382164091372) true).map Grid.toRows)
private def box35051_5_gram25_right : Option (Grid 11) := box35051_5_gram25_rightRows.map Grid.ofRows
private theorem box35051_5_gram25_right_eq : splitChild? row35051Orientation.signs box35051_5_gram25_run0 0 0 1 9 (121382164091372) true = box35051_5_gram25_right := by decide +kernel

private def box35051_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram25_left.bind (run row35051Orientation.signs 8 0xa05154314031a1868193439150919031))).map Grid.toRows)
private def box35051_5_gram26_run0 : Option (Grid 11) := box35051_5_gram26_run0Rows.map Grid.ofRows
private theorem box35051_5_gram26_run0_eq : (box35051_5_gram25_left.bind (run row35051Orientation.signs 8 0xa05154314031a1868193439150919031)) = box35051_5_gram26_run0 := by decide +kernel

private theorem box35051_5_gram26_run : box35051_5_gram25_left.bind (run row35051Orientation.signs 8 0xa05154314031a1868193439150919031) = box35051_5_gram26_run0 :=
  box35051_5_gram26_run0_eq

private def box35051_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram26_run0 0 0 5 9 (-118148701680759) false).map Grid.toRows)
private def box35051_5_gram26_left : Option (Grid 11) := box35051_5_gram26_leftRows.map Grid.ofRows
private theorem box35051_5_gram26_left_eq : splitChild? row35051Orientation.signs box35051_5_gram26_run0 0 0 5 9 (-118148701680759) false = box35051_5_gram26_left := by decide +kernel

private def box35051_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram26_run0 0 0 5 9 (-118148701680759) true).map Grid.toRows)
private def box35051_5_gram26_right : Option (Grid 11) := box35051_5_gram26_rightRows.map Grid.ofRows
private theorem box35051_5_gram26_right_eq : splitChild? row35051Orientation.signs box35051_5_gram26_run0 0 0 5 9 (-118148701680759) true = box35051_5_gram26_right := by decide +kernel

private def box35051_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram26_left.bind (run row35051Orientation.signs 8 0x54325240324042a7a263a653a453a386a6958695a98585935491))).map Grid.toRows)
private def box35051_5_gram27_run0 : Option (Grid 11) := box35051_5_gram27_run0Rows.map Grid.ofRows
private theorem box35051_5_gram27_run0_eq : (box35051_5_gram26_left.bind (run row35051Orientation.signs 8 0x54325240324042a7a263a653a453a386a6958695a98585935491)) = box35051_5_gram27_run0 := by decide +kernel

private def box35051_5_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram27_run0.bind (run row35051Orientation.signs 5 0x54325240324042a7a263))).map Grid.toRows)
private def box35051_5_gram27_run8 : Option (Grid 11) := box35051_5_gram27_run8Rows.map Grid.ofRows
private theorem box35051_5_gram27_run8_eq : (box35051_5_gram27_run0.bind (run row35051Orientation.signs 5 0x54325240324042a7a263)) = box35051_5_gram27_run8 := by decide +kernel

private theorem box35051_5_gram27_run : box35051_5_gram26_left.bind (run row35051Orientation.signs 13 0x54325240324042a7a263a653a453a386a6958695a98585935491) = box35051_5_gram27_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x54325240324042a7a263a653a453a386a6958695a98585935491 box35051_5_gram27_run0_eq (box35051_5_gram27_run8_eq)

def box35051_5_gram27 : Tree 11 := .close 13 0x54325240324042a7a263a653a453a386a6958695a98585935491
private theorem box35051_5_gram27_checked : box35051_5_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram27_run (by decide +kernel)

private def box35051_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram26_right.bind (run row35051Orientation.signs 8 0x90749762706276429240642042a76094a2636481a490a386a69586956195a095a9858593))).map Grid.toRows)
private def box35051_5_gram28_run0 : Option (Grid 11) := box35051_5_gram28_run0Rows.map Grid.ofRows
private theorem box35051_5_gram28_run0_eq : (box35051_5_gram26_right.bind (run row35051Orientation.signs 8 0x90749762706276429240642042a76094a2636481a490a386a69586956195a095a9858593)) = box35051_5_gram28_run0 := by decide +kernel

private def box35051_5_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram28_run0.bind (run row35051Orientation.signs 8 0x90749762706276429240642042a76094a2636481))).map Grid.toRows)
private def box35051_5_gram28_run8 : Option (Grid 11) := box35051_5_gram28_run8Rows.map Grid.ofRows
private theorem box35051_5_gram28_run8_eq : (box35051_5_gram28_run0.bind (run row35051Orientation.signs 8 0x90749762706276429240642042a76094a2636481)) = box35051_5_gram28_run8 := by decide +kernel

private def box35051_5_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram28_run8.bind (run row35051Orientation.signs 2 0x90749762))).map Grid.toRows)
private def box35051_5_gram28_run16 : Option (Grid 11) := box35051_5_gram28_run16Rows.map Grid.ofRows
private theorem box35051_5_gram28_run16_eq : (box35051_5_gram28_run8.bind (run row35051Orientation.signs 2 0x90749762)) = box35051_5_gram28_run16 := by decide +kernel

private theorem box35051_5_gram28_run : box35051_5_gram26_right.bind (run row35051Orientation.signs 18 0x90749762706276429240642042a76094a2636481a490a386a69586956195a095a9858593) = box35051_5_gram28_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x90749762706276429240642042a76094a2636481a490a386a69586956195a095a9858593 box35051_5_gram28_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x90749762706276429240642042a76094a2636481 box35051_5_gram28_run8_eq (box35051_5_gram28_run16_eq))

def box35051_5_gram28 : Tree 11 := .close 18 0x90749762706276429240642042a76094a2636481a490a386a69586956195a095a9858593
private theorem box35051_5_gram28_checked : box35051_5_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram28_run (by decide +kernel)

def box35051_5_gram26 : Tree 11 := .split 8 0xa05154314031a1868193439150919031 5 9 (-118148701680759) box35051_5_gram27 box35051_5_gram28
private theorem box35051_5_gram26_checked : box35051_5_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram26_run box35051_5_gram26_left_eq box35051_5_gram26_right_eq box35051_5_gram27_checked box35051_5_gram28_checked

private def box35051_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram25_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_5_gram29_run0 : Option (Grid 11) := box35051_5_gram29_run0Rows.map Grid.ofRows
private theorem box35051_5_gram29_run0_eq : (box35051_5_gram25_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_5_gram29_run0 := by decide +kernel

private theorem box35051_5_gram29_run : box35051_5_gram25_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_5_gram29_run0 :=
  box35051_5_gram29_run0_eq

def box35051_5_gram29 : Tree 11 := .close 1 0x9051
private theorem box35051_5_gram29_checked : box35051_5_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram29_run (by decide +kernel)

def box35051_5_gram25 : Tree 11 := .split 6 0xa398a69586956195a9858593 1 9 (121382164091372) box35051_5_gram26 box35051_5_gram29
private theorem box35051_5_gram25_checked : box35051_5_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram25_run box35051_5_gram25_left_eq box35051_5_gram25_right_eq box35051_5_gram26_checked box35051_5_gram29_checked

def box35051_5_gram23 : Tree 11 := .split 0 0x0 5 9 (-135573590971088) box35051_5_gram24 box35051_5_gram25
private theorem box35051_5_gram23_checked : box35051_5_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram23_run box35051_5_gram23_left_eq box35051_5_gram23_right_eq box35051_5_gram24_checked box35051_5_gram25_checked

def box35051_5_gram1 : Tree 11 := .split 0 0x0 1 9 (89755781052688) box35051_5_gram2 box35051_5_gram23
private theorem box35051_5_gram1_checked : box35051_5_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram1_run box35051_5_gram1_left_eq box35051_5_gram1_right_eq box35051_5_gram2_checked box35051_5_gram23_checked

private def box35051_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram0_right.bind (run row35051Orientation.signs 1 0x9253))).map Grid.toRows)
private def box35051_5_gram30_run0 : Option (Grid 11) := box35051_5_gram30_run0Rows.map Grid.ofRows
private theorem box35051_5_gram30_run0_eq : (box35051_5_gram0_right.bind (run row35051Orientation.signs 1 0x9253)) = box35051_5_gram30_run0 := by decide +kernel

private theorem box35051_5_gram30_run : box35051_5_gram0_right.bind (run row35051Orientation.signs 1 0x9253) = box35051_5_gram30_run0 :=
  box35051_5_gram30_run0_eq

private def box35051_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram30_run0 0 0 1 9 (111649969650822) false).map Grid.toRows)
private def box35051_5_gram30_left : Option (Grid 11) := box35051_5_gram30_leftRows.map Grid.ofRows
private theorem box35051_5_gram30_left_eq : splitChild? row35051Orientation.signs box35051_5_gram30_run0 0 0 1 9 (111649969650822) false = box35051_5_gram30_left := by decide +kernel

private def box35051_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram30_run0 0 0 1 9 (111649969650822) true).map Grid.toRows)
private def box35051_5_gram30_right : Option (Grid 11) := box35051_5_gram30_rightRows.map Grid.ofRows
private theorem box35051_5_gram30_right_eq : splitChild? row35051Orientation.signs box35051_5_gram30_run0 0 0 1 9 (111649969650822) true = box35051_5_gram30_right := by decide +kernel

private def box35051_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram30_left.bind (run row35051Orientation.signs 1 0x4391))).map Grid.toRows)
private def box35051_5_gram31_run0 : Option (Grid 11) := box35051_5_gram31_run0Rows.map Grid.ofRows
private theorem box35051_5_gram31_run0_eq : (box35051_5_gram30_left.bind (run row35051Orientation.signs 1 0x4391)) = box35051_5_gram31_run0 := by decide +kernel

private theorem box35051_5_gram31_run : box35051_5_gram30_left.bind (run row35051Orientation.signs 1 0x4391) = box35051_5_gram31_run0 :=
  box35051_5_gram31_run0_eq

private def box35051_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram31_run0 0 0 5 9 (-52687256422481) false).map Grid.toRows)
private def box35051_5_gram31_left : Option (Grid 11) := box35051_5_gram31_leftRows.map Grid.ofRows
private theorem box35051_5_gram31_left_eq : splitChild? row35051Orientation.signs box35051_5_gram31_run0 0 0 5 9 (-52687256422481) false = box35051_5_gram31_left := by decide +kernel

private def box35051_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram31_run0 0 0 5 9 (-52687256422481) true).map Grid.toRows)
private def box35051_5_gram31_right : Option (Grid 11) := box35051_5_gram31_rightRows.map Grid.ofRows
private theorem box35051_5_gram31_right_eq : splitChild? row35051Orientation.signs box35051_5_gram31_run0 0 0 5 9 (-52687256422481) true = box35051_5_gram31_right := by decide +kernel

private def box35051_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram31_left.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_5_gram32_run0 : Option (Grid 11) := box35051_5_gram32_run0Rows.map Grid.ofRows
private theorem box35051_5_gram32_run0_eq : (box35051_5_gram31_left.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_5_gram32_run0 := by decide +kernel

private theorem box35051_5_gram32_run : box35051_5_gram31_left.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_5_gram32_run0 :=
  box35051_5_gram32_run0_eq

private def box35051_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram32_run0 0 0 1 9 (69076492313071) false).map Grid.toRows)
private def box35051_5_gram32_left : Option (Grid 11) := box35051_5_gram32_leftRows.map Grid.ofRows
private theorem box35051_5_gram32_left_eq : splitChild? row35051Orientation.signs box35051_5_gram32_run0 0 0 1 9 (69076492313071) false = box35051_5_gram32_left := by decide +kernel

private def box35051_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram32_run0 0 0 1 9 (69076492313071) true).map Grid.toRows)
private def box35051_5_gram32_right : Option (Grid 11) := box35051_5_gram32_rightRows.map Grid.ofRows
private theorem box35051_5_gram32_right_eq : splitChild? row35051Orientation.signs box35051_5_gram32_run0 0 0 1 9 (69076492313071) true = box35051_5_gram32_right := by decide +kernel

private def box35051_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram32_left.bind (run row35051Orientation.signs 8 0x42a7a253a4814250a398a19581935263a1903250a095a08380915091))).map Grid.toRows)
private def box35051_5_gram33_run0 : Option (Grid 11) := box35051_5_gram33_run0Rows.map Grid.ofRows
private theorem box35051_5_gram33_run0_eq : (box35051_5_gram32_left.bind (run row35051Orientation.signs 8 0x42a7a253a4814250a398a19581935263a1903250a095a08380915091)) = box35051_5_gram33_run0 := by decide +kernel

private def box35051_5_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram33_run0.bind (run row35051Orientation.signs 6 0x42a7a253a4814250a398a195))).map Grid.toRows)
private def box35051_5_gram33_run8 : Option (Grid 11) := box35051_5_gram33_run8Rows.map Grid.ofRows
private theorem box35051_5_gram33_run8_eq : (box35051_5_gram33_run0.bind (run row35051Orientation.signs 6 0x42a7a253a4814250a398a195)) = box35051_5_gram33_run8 := by decide +kernel

private theorem box35051_5_gram33_run : box35051_5_gram32_left.bind (run row35051Orientation.signs 14 0x42a7a253a4814250a398a19581935263a1903250a095a08380915091) = box35051_5_gram33_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x42a7a253a4814250a398a19581935263a1903250a095a08380915091 box35051_5_gram33_run0_eq (box35051_5_gram33_run8_eq)

def box35051_5_gram33 : Tree 11 := .close 14 0x42a7a253a4814250a398a19581935263a1903250a095a08380915091
private theorem box35051_5_gram33_checked : box35051_5_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram33_run (by decide +kernel)

private def box35051_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram32_right.bind (run row35051Orientation.signs 5 0x80914031819343919031))).map Grid.toRows)
private def box35051_5_gram34_run0 : Option (Grid 11) := box35051_5_gram34_run0Rows.map Grid.ofRows
private theorem box35051_5_gram34_run0_eq : (box35051_5_gram32_right.bind (run row35051Orientation.signs 5 0x80914031819343919031)) = box35051_5_gram34_run0 := by decide +kernel

private theorem box35051_5_gram34_run : box35051_5_gram32_right.bind (run row35051Orientation.signs 5 0x80914031819343919031) = box35051_5_gram34_run0 :=
  box35051_5_gram34_run0_eq

private def box35051_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram34_run0 0 0 5 9 (-76705534406455) false).map Grid.toRows)
private def box35051_5_gram34_left : Option (Grid 11) := box35051_5_gram34_leftRows.map Grid.ofRows
private theorem box35051_5_gram34_left_eq : splitChild? row35051Orientation.signs box35051_5_gram34_run0 0 0 5 9 (-76705534406455) false = box35051_5_gram34_left := by decide +kernel

private def box35051_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram34_run0 0 0 5 9 (-76705534406455) true).map Grid.toRows)
private def box35051_5_gram34_right : Option (Grid 11) := box35051_5_gram34_rightRows.map Grid.ofRows
private theorem box35051_5_gram34_right_eq : splitChild? row35051Orientation.signs box35051_5_gram34_run0 0 0 5 9 (-76705534406455) true = box35051_5_gram34_right := by decide +kernel

private def box35051_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram34_left.bind (run row35051Orientation.signs 7 0xa083a263a398a695a395a9858593))).map Grid.toRows)
private def box35051_5_gram35_run0 : Option (Grid 11) := box35051_5_gram35_run0Rows.map Grid.ofRows
private theorem box35051_5_gram35_run0_eq : (box35051_5_gram34_left.bind (run row35051Orientation.signs 7 0xa083a263a398a695a395a9858593)) = box35051_5_gram35_run0 := by decide +kernel

private theorem box35051_5_gram35_run : box35051_5_gram34_left.bind (run row35051Orientation.signs 7 0xa083a263a398a695a395a9858593) = box35051_5_gram35_run0 :=
  box35051_5_gram35_run0_eq

private def box35051_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram35_run0 0 0 1 9 (90363230981946) false).map Grid.toRows)
private def box35051_5_gram35_left : Option (Grid 11) := box35051_5_gram35_leftRows.map Grid.ofRows
private theorem box35051_5_gram35_left_eq : splitChild? row35051Orientation.signs box35051_5_gram35_run0 0 0 1 9 (90363230981946) false = box35051_5_gram35_left := by decide +kernel

private def box35051_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram35_run0 0 0 1 9 (90363230981946) true).map Grid.toRows)
private def box35051_5_gram35_right : Option (Grid 11) := box35051_5_gram35_rightRows.map Grid.ofRows
private theorem box35051_5_gram35_right_eq : splitChild? row35051Orientation.signs box35051_5_gram35_run0 0 0 1 9 (90363230981946) true = box35051_5_gram35_right := by decide +kernel

private def box35051_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram35_left.bind (run row35051Orientation.signs 8 0x42a7a263a4535341a4905490425032505491439150919031))).map Grid.toRows)
private def box35051_5_gram36_run0 : Option (Grid 11) := box35051_5_gram36_run0Rows.map Grid.ofRows
private theorem box35051_5_gram36_run0_eq : (box35051_5_gram35_left.bind (run row35051Orientation.signs 8 0x42a7a263a4535341a4905490425032505491439150919031)) = box35051_5_gram36_run0 := by decide +kernel

private def box35051_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram36_run0.bind (run row35051Orientation.signs 4 0x42a7a263a4535341))).map Grid.toRows)
private def box35051_5_gram36_run8 : Option (Grid 11) := box35051_5_gram36_run8Rows.map Grid.ofRows
private theorem box35051_5_gram36_run8_eq : (box35051_5_gram36_run0.bind (run row35051Orientation.signs 4 0x42a7a263a4535341)) = box35051_5_gram36_run8 := by decide +kernel

private theorem box35051_5_gram36_run : box35051_5_gram35_left.bind (run row35051Orientation.signs 12 0x42a7a263a4535341a4905490425032505491439150919031) = box35051_5_gram36_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x42a7a263a4535341a4905490425032505491439150919031 box35051_5_gram36_run0_eq (box35051_5_gram36_run8_eq)

def box35051_5_gram36 : Tree 11 := .close 12 0x42a7a263a4535341a4905490425032505491439150919031
private theorem box35051_5_gram36_checked : box35051_5_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram36_run (by decide +kernel)

private def box35051_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram35_right.bind (run row35051Orientation.signs 8 0x42969240642042a74031a480a0956095849360936453549143918091509140919031))).map Grid.toRows)
private def box35051_5_gram37_run0 : Option (Grid 11) := box35051_5_gram37_run0Rows.map Grid.ofRows
private theorem box35051_5_gram37_run0_eq : (box35051_5_gram35_right.bind (run row35051Orientation.signs 8 0x42969240642042a74031a480a0956095849360936453549143918091509140919031)) = box35051_5_gram37_run0 := by decide +kernel

private def box35051_5_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram37_run0.bind (run row35051Orientation.signs 8 0x42969240642042a74031a480a09560958493))).map Grid.toRows)
private def box35051_5_gram37_run8 : Option (Grid 11) := box35051_5_gram37_run8Rows.map Grid.ofRows
private theorem box35051_5_gram37_run8_eq : (box35051_5_gram37_run0.bind (run row35051Orientation.signs 8 0x42969240642042a74031a480a09560958493)) = box35051_5_gram37_run8 := by decide +kernel

private def box35051_5_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram37_run8.bind (run row35051Orientation.signs 1 0x4296))).map Grid.toRows)
private def box35051_5_gram37_run16 : Option (Grid 11) := box35051_5_gram37_run16Rows.map Grid.ofRows
private theorem box35051_5_gram37_run16_eq : (box35051_5_gram37_run8.bind (run row35051Orientation.signs 1 0x4296)) = box35051_5_gram37_run16 := by decide +kernel

private theorem box35051_5_gram37_run : box35051_5_gram35_right.bind (run row35051Orientation.signs 17 0x42969240642042a74031a480a0956095849360936453549143918091509140919031) = box35051_5_gram37_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x42969240642042a74031a480a0956095849360936453549143918091509140919031 box35051_5_gram37_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x42969240642042a74031a480a09560958493 box35051_5_gram37_run8_eq (box35051_5_gram37_run16_eq))

def box35051_5_gram37 : Tree 11 := .close 17 0x42969240642042a74031a480a0956095849360936453549143918091509140919031
private theorem box35051_5_gram37_checked : box35051_5_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram37_run (by decide +kernel)

def box35051_5_gram35 : Tree 11 := .split 7 0xa083a263a398a695a395a9858593 1 9 (90363230981946) box35051_5_gram36 box35051_5_gram37
private theorem box35051_5_gram35_checked : box35051_5_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram35_run box35051_5_gram35_left_eq box35051_5_gram35_right_eq box35051_5_gram36_checked box35051_5_gram37_checked

private def box35051_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram34_right.bind (run row35051Orientation.signs 8 0x842082a742a7a296829686958593a493a953a653534154909250a398a395a98585935091))).map Grid.toRows)
private def box35051_5_gram38_run0 : Option (Grid 11) := box35051_5_gram38_run0Rows.map Grid.ofRows
private theorem box35051_5_gram38_run0_eq : (box35051_5_gram34_right.bind (run row35051Orientation.signs 8 0x842082a742a7a296829686958593a493a953a653534154909250a398a395a98585935091)) = box35051_5_gram38_run0 := by decide +kernel

private def box35051_5_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram38_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a296829686958593a493a953a653))).map Grid.toRows)
private def box35051_5_gram38_run8 : Option (Grid 11) := box35051_5_gram38_run8Rows.map Grid.ofRows
private theorem box35051_5_gram38_run8_eq : (box35051_5_gram38_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a296829686958593a493a953a653)) = box35051_5_gram38_run8 := by decide +kernel

private def box35051_5_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram38_run8.bind (run row35051Orientation.signs 2 0x842082a7))).map Grid.toRows)
private def box35051_5_gram38_run16 : Option (Grid 11) := box35051_5_gram38_run16Rows.map Grid.ofRows
private theorem box35051_5_gram38_run16_eq : (box35051_5_gram38_run8.bind (run row35051Orientation.signs 2 0x842082a7)) = box35051_5_gram38_run16 := by decide +kernel

private theorem box35051_5_gram38_run : box35051_5_gram34_right.bind (run row35051Orientation.signs 18 0x842082a742a7a296829686958593a493a953a653534154909250a398a395a98585935091) = box35051_5_gram38_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x842082a742a7a296829686958593a493a953a653534154909250a398a395a98585935091 box35051_5_gram38_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x842082a742a7a296829686958593a493a953a653 box35051_5_gram38_run8_eq (box35051_5_gram38_run16_eq))

def box35051_5_gram38 : Tree 11 := .close 18 0x842082a742a7a296829686958593a493a953a653534154909250a398a395a98585935091
private theorem box35051_5_gram38_checked : box35051_5_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram38_run (by decide +kernel)

def box35051_5_gram34 : Tree 11 := .split 5 0x80914031819343919031 5 9 (-76705534406455) box35051_5_gram35 box35051_5_gram38
private theorem box35051_5_gram34_checked : box35051_5_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram34_run box35051_5_gram34_left_eq box35051_5_gram34_right_eq box35051_5_gram35_checked box35051_5_gram38_checked

def box35051_5_gram32 : Tree 11 := .split 2 0xa9858593 1 9 (69076492313071) box35051_5_gram33 box35051_5_gram34
private theorem box35051_5_gram32_checked : box35051_5_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram32_run box35051_5_gram32_left_eq box35051_5_gram32_right_eq box35051_5_gram33_checked box35051_5_gram34_checked

private def box35051_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram31_right.bind (run row35051Orientation.signs 8 0xa274a493a983a253a47242812130a39842a78296a395a493a983a25392533250a398a395a9655263a6533250a3988695a98585935091))).map Grid.toRows)
private def box35051_5_gram39_run0 : Option (Grid 11) := box35051_5_gram39_run0Rows.map Grid.ofRows
private theorem box35051_5_gram39_run0_eq : (box35051_5_gram31_right.bind (run row35051Orientation.signs 8 0xa274a493a983a253a47242812130a39842a78296a395a493a983a25392533250a398a395a9655263a6533250a3988695a98585935091)) = box35051_5_gram39_run0 := by decide +kernel

private def box35051_5_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram39_run0.bind (run row35051Orientation.signs 8 0xa274a493a983a253a47242812130a39842a78296a395a493a983a25392533250a398a395a965))).map Grid.toRows)
private def box35051_5_gram39_run8 : Option (Grid 11) := box35051_5_gram39_run8Rows.map Grid.ofRows
private theorem box35051_5_gram39_run8_eq : (box35051_5_gram39_run0.bind (run row35051Orientation.signs 8 0xa274a493a983a253a47242812130a39842a78296a395a493a983a25392533250a398a395a965)) = box35051_5_gram39_run8 := by decide +kernel

private def box35051_5_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram39_run8.bind (run row35051Orientation.signs 8 0xa274a493a983a253a47242812130a39842a78296a395))).map Grid.toRows)
private def box35051_5_gram39_run16 : Option (Grid 11) := box35051_5_gram39_run16Rows.map Grid.ofRows
private theorem box35051_5_gram39_run16_eq : (box35051_5_gram39_run8.bind (run row35051Orientation.signs 8 0xa274a493a983a253a47242812130a39842a78296a395)) = box35051_5_gram39_run16 := by decide +kernel

private def box35051_5_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram39_run16.bind (run row35051Orientation.signs 3 0xa274a493a983))).map Grid.toRows)
private def box35051_5_gram39_run24 : Option (Grid 11) := box35051_5_gram39_run24Rows.map Grid.ofRows
private theorem box35051_5_gram39_run24_eq : (box35051_5_gram39_run16.bind (run row35051Orientation.signs 3 0xa274a493a983)) = box35051_5_gram39_run24 := by decide +kernel

private theorem box35051_5_gram39_run : box35051_5_gram31_right.bind (run row35051Orientation.signs 27 0xa274a493a983a253a47242812130a39842a78296a395a493a983a25392533250a398a395a9655263a6533250a3988695a98585935091) = box35051_5_gram39_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0xa274a493a983a253a47242812130a39842a78296a395a493a983a25392533250a398a395a9655263a6533250a3988695a98585935091 box35051_5_gram39_run0_eq (run_from_eq row35051Orientation.signs 8 11 0xa274a493a983a253a47242812130a39842a78296a395a493a983a25392533250a398a395a965 box35051_5_gram39_run8_eq (run_from_eq row35051Orientation.signs 8 3 0xa274a493a983a253a47242812130a39842a78296a395 box35051_5_gram39_run16_eq (box35051_5_gram39_run24_eq)))

def box35051_5_gram39 : Tree 11 := .close 27 0xa274a493a983a253a47242812130a39842a78296a395a493a983a25392533250a398a395a9655263a6533250a3988695a98585935091
private theorem box35051_5_gram39_checked : box35051_5_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram39_run (by decide +kernel)

def box35051_5_gram31 : Tree 11 := .split 1 0x4391 5 9 (-52687256422481) box35051_5_gram32 box35051_5_gram39
private theorem box35051_5_gram31_checked : box35051_5_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram31_run box35051_5_gram31_left_eq box35051_5_gram31_right_eq box35051_5_gram32_checked box35051_5_gram39_checked

private theorem box35051_5_gram40_run : box35051_5_gram30_right.bind (run row35051Orientation.signs 0 0x0) = box35051_5_gram30_right :=
  run_from_zero row35051Orientation.signs 0 box35051_5_gram30_right

private def box35051_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram30_right 0 0 5 9 (-52687256422481) false).map Grid.toRows)
private def box35051_5_gram40_left : Option (Grid 11) := box35051_5_gram40_leftRows.map Grid.ofRows
private theorem box35051_5_gram40_left_eq : splitChild? row35051Orientation.signs box35051_5_gram30_right 0 0 5 9 (-52687256422481) false = box35051_5_gram40_left := by decide +kernel

private def box35051_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram30_right 0 0 5 9 (-52687256422481) true).map Grid.toRows)
private def box35051_5_gram40_right : Option (Grid 11) := box35051_5_gram40_rightRows.map Grid.ofRows
private theorem box35051_5_gram40_right_eq : splitChild? row35051Orientation.signs box35051_5_gram30_right 0 0 5 9 (-52687256422481) true = box35051_5_gram40_right := by decide +kernel

private def box35051_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram40_left.bind (run row35051Orientation.signs 6 0xa653a398a395a98585939153))).map Grid.toRows)
private def box35051_5_gram41_run0 : Option (Grid 11) := box35051_5_gram41_run0Rows.map Grid.ofRows
private theorem box35051_5_gram41_run0_eq : (box35051_5_gram40_left.bind (run row35051Orientation.signs 6 0xa653a398a395a98585939153)) = box35051_5_gram41_run0 := by decide +kernel

private theorem box35051_5_gram41_run : box35051_5_gram40_left.bind (run row35051Orientation.signs 6 0xa653a398a395a98585939153) = box35051_5_gram41_run0 :=
  box35051_5_gram41_run0_eq

private def box35051_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram41_run0 0 0 1 9 (150675454150606) false).map Grid.toRows)
private def box35051_5_gram41_left : Option (Grid 11) := box35051_5_gram41_leftRows.map Grid.ofRows
private theorem box35051_5_gram41_left_eq : splitChild? row35051Orientation.signs box35051_5_gram41_run0 0 0 1 9 (150675454150606) false = box35051_5_gram41_left := by decide +kernel

private def box35051_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram41_run0 0 0 1 9 (150675454150606) true).map Grid.toRows)
private def box35051_5_gram41_right : Option (Grid 11) := box35051_5_gram41_rightRows.map Grid.ofRows
private theorem box35051_5_gram41_right_eq : splitChild? row35051Orientation.signs box35051_5_gram41_run0 0 0 1 9 (150675454150606) true = box35051_5_gram41_right := by decide +kernel

private def box35051_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram41_left.bind (run row35051Orientation.signs 8 0x849040314381a051a19381938043439150919031))).map Grid.toRows)
private def box35051_5_gram42_run0 : Option (Grid 11) := box35051_5_gram42_run0Rows.map Grid.ofRows
private theorem box35051_5_gram42_run0_eq : (box35051_5_gram41_left.bind (run row35051Orientation.signs 8 0x849040314381a051a19381938043439150919031)) = box35051_5_gram42_run0 := by decide +kernel

private def box35051_5_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram42_run0.bind (run row35051Orientation.signs 2 0x84904031))).map Grid.toRows)
private def box35051_5_gram42_run8 : Option (Grid 11) := box35051_5_gram42_run8Rows.map Grid.ofRows
private theorem box35051_5_gram42_run8_eq : (box35051_5_gram42_run0.bind (run row35051Orientation.signs 2 0x84904031)) = box35051_5_gram42_run8 := by decide +kernel

private theorem box35051_5_gram42_run : box35051_5_gram41_left.bind (run row35051Orientation.signs 10 0x849040314381a051a19381938043439150919031) = box35051_5_gram42_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x849040314381a051a19381938043439150919031 box35051_5_gram42_run0_eq (box35051_5_gram42_run8_eq)

private def box35051_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram42_run8 0 0 5 9 (-76705534406455) false).map Grid.toRows)
private def box35051_5_gram42_left : Option (Grid 11) := box35051_5_gram42_leftRows.map Grid.ofRows
private theorem box35051_5_gram42_left_eq : splitChild? row35051Orientation.signs box35051_5_gram42_run8 0 0 5 9 (-76705534406455) false = box35051_5_gram42_left := by decide +kernel

private def box35051_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_5_gram42_run8 0 0 5 9 (-76705534406455) true).map Grid.toRows)
private def box35051_5_gram42_right : Option (Grid 11) := box35051_5_gram42_rightRows.map Grid.ofRows
private theorem box35051_5_gram42_right_eq : splitChild? row35051Orientation.signs box35051_5_gram42_run8 0 0 5 9 (-76705534406455) true = box35051_5_gram42_right := by decide +kernel

private def box35051_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram42_left.bind (run row35051Orientation.signs 8 0x5432326153412160324042a75496429661946094a490642042a7a0956094a2636481a051a490a398a6958695a1956195a095a9858593425354915091))).map Grid.toRows)
private def box35051_5_gram43_run0 : Option (Grid 11) := box35051_5_gram43_run0Rows.map Grid.ofRows
private theorem box35051_5_gram43_run0_eq : (box35051_5_gram42_left.bind (run row35051Orientation.signs 8 0x5432326153412160324042a75496429661946094a490642042a7a0956094a2636481a051a490a398a6958695a1956195a095a9858593425354915091)) = box35051_5_gram43_run0 := by decide +kernel

private def box35051_5_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram43_run0.bind (run row35051Orientation.signs 8 0x5432326153412160324042a75496429661946094a490642042a7a0956094a2636481a051a490a398a6958695))).map Grid.toRows)
private def box35051_5_gram43_run8 : Option (Grid 11) := box35051_5_gram43_run8Rows.map Grid.ofRows
private theorem box35051_5_gram43_run8_eq : (box35051_5_gram43_run0.bind (run row35051Orientation.signs 8 0x5432326153412160324042a75496429661946094a490642042a7a0956094a2636481a051a490a398a6958695)) = box35051_5_gram43_run8 := by decide +kernel

private def box35051_5_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram43_run8.bind (run row35051Orientation.signs 8 0x5432326153412160324042a75496429661946094a490642042a7a095))).map Grid.toRows)
private def box35051_5_gram43_run16 : Option (Grid 11) := box35051_5_gram43_run16Rows.map Grid.ofRows
private theorem box35051_5_gram43_run16_eq : (box35051_5_gram43_run8.bind (run row35051Orientation.signs 8 0x5432326153412160324042a75496429661946094a490642042a7a095)) = box35051_5_gram43_run16 := by decide +kernel

private def box35051_5_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram43_run16.bind (run row35051Orientation.signs 6 0x5432326153412160324042a7))).map Grid.toRows)
private def box35051_5_gram43_run24 : Option (Grid 11) := box35051_5_gram43_run24Rows.map Grid.ofRows
private theorem box35051_5_gram43_run24_eq : (box35051_5_gram43_run16.bind (run row35051Orientation.signs 6 0x5432326153412160324042a7)) = box35051_5_gram43_run24 := by decide +kernel

private theorem box35051_5_gram43_run : box35051_5_gram42_left.bind (run row35051Orientation.signs 30 0x5432326153412160324042a75496429661946094a490642042a7a0956094a2636481a051a490a398a6958695a1956195a095a9858593425354915091) = box35051_5_gram43_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x5432326153412160324042a75496429661946094a490642042a7a0956094a2636481a051a490a398a6958695a1956195a095a9858593425354915091 box35051_5_gram43_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x5432326153412160324042a75496429661946094a490642042a7a0956094a2636481a051a490a398a6958695 box35051_5_gram43_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x5432326153412160324042a75496429661946094a490642042a7a095 box35051_5_gram43_run16_eq (box35051_5_gram43_run24_eq)))

def box35051_5_gram43 : Tree 11 := .close 30 0x5432326153412160324042a75496429661946094a490642042a7a0956094a2636481a051a490a398a6958695a1956195a095a9858593425354915091
private theorem box35051_5_gram43_checked : box35051_5_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box35051_5_gram43_run (by decide +kernel)

private def box35051_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram42_right.bind (run row35051Orientation.signs 8 0x842042a7a2968296924042a7a483a263a653a490a3988695a395a98585939253))).map Grid.toRows)
private def box35051_5_gram44_run0 : Option (Grid 11) := box35051_5_gram44_run0Rows.map Grid.ofRows
private theorem box35051_5_gram44_run0_eq : (box35051_5_gram42_right.bind (run row35051Orientation.signs 8 0x842042a7a2968296924042a7a483a263a653a490a3988695a395a98585939253)) = box35051_5_gram44_run0 := by decide +kernel

private def box35051_5_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram44_run0.bind (run row35051Orientation.signs 8 0x842042a7a2968296924042a7a483a263))).map Grid.toRows)
private def box35051_5_gram44_run8 : Option (Grid 11) := box35051_5_gram44_run8Rows.map Grid.ofRows
private theorem box35051_5_gram44_run8_eq : (box35051_5_gram44_run0.bind (run row35051Orientation.signs 8 0x842042a7a2968296924042a7a483a263)) = box35051_5_gram44_run8 := by decide +kernel

private theorem box35051_5_gram44_run : box35051_5_gram42_right.bind (run row35051Orientation.signs 16 0x842042a7a2968296924042a7a483a263a653a490a3988695a395a98585939253) = box35051_5_gram44_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x842042a7a2968296924042a7a483a263a653a490a3988695a395a98585939253 box35051_5_gram44_run0_eq (box35051_5_gram44_run8_eq)

def box35051_5_gram44 : Tree 11 := .close 16 0x842042a7a2968296924042a7a483a263a653a490a3988695a395a98585939253
private theorem box35051_5_gram44_checked : box35051_5_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram44_run (by decide +kernel)

def box35051_5_gram42 : Tree 11 := .split 10 0x849040314381a051a19381938043439150919031 5 9 (-76705534406455) box35051_5_gram43 box35051_5_gram44
private theorem box35051_5_gram42_checked : box35051_5_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram42_run box35051_5_gram42_left_eq box35051_5_gram42_right_eq box35051_5_gram43_checked box35051_5_gram44_checked

private def box35051_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram41_right.bind (run row35051Orientation.signs 8 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081a05153418031a398a3956195a985a16585938193619354914391809150919531))).map Grid.toRows)
private def box35051_5_gram45_run0 : Option (Grid 11) := box35051_5_gram45_run0Rows.map Grid.ofRows
private theorem box35051_5_gram45_run0_eq : (box35051_5_gram41_right.bind (run row35051Orientation.signs 8 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081a05153418031a398a3956195a985a16585938193619354914391809150919531)) = box35051_5_gram45_run0 := by decide +kernel

private def box35051_5_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram45_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081a05153418031a398a3956195a985a165))).map Grid.toRows)
private def box35051_5_gram45_run8 : Option (Grid 11) := box35051_5_gram45_run8Rows.map Grid.ofRows
private theorem box35051_5_gram45_run8_eq : (box35051_5_gram45_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081a05153418031a398a3956195a985a165)) = box35051_5_gram45_run8 := by decide +kernel

private def box35051_5_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram45_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081))).map Grid.toRows)
private def box35051_5_gram45_run16 : Option (Grid 11) := box35051_5_gram45_run16Rows.map Grid.ofRows
private theorem box35051_5_gram45_run16_eq : (box35051_5_gram45_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081)) = box35051_5_gram45_run16 := by decide +kernel

private def box35051_5_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram45_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a253425354914381408132618490a48021808230a3988296))).map Grid.toRows)
private def box35051_5_gram45_run24 : Option (Grid 11) := box35051_5_gram45_run24Rows.map Grid.ofRows
private theorem box35051_5_gram45_run24_eq : (box35051_5_gram45_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a253425354914381408132618490a48021808230a3988296)) = box35051_5_gram45_run24 := by decide +kernel

private def box35051_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram45_run24.bind (run row35051Orientation.signs 7 0x4320321042a7a253425354914381))).map Grid.toRows)
private def box35051_5_gram45_run32 : Option (Grid 11) := box35051_5_gram45_run32Rows.map Grid.ofRows
private theorem box35051_5_gram45_run32_eq : (box35051_5_gram45_run24.bind (run row35051Orientation.signs 7 0x4320321042a7a253425354914381)) = box35051_5_gram45_run32 := by decide +kernel

private theorem box35051_5_gram45_run : box35051_5_gram41_right.bind (run row35051Orientation.signs 39 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081a05153418031a398a3956195a985a16585938193619354914391809150919531) = box35051_5_gram45_run32 :=
  run_from_eq row35051Orientation.signs 8 31 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081a05153418031a398a3956195a985a16585938193619354914391809150919531 box35051_5_gram45_run0_eq (run_from_eq row35051Orientation.signs 8 23 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081a05153418031a398a3956195a985a165 box35051_5_gram45_run8_eq (run_from_eq row35051Orientation.signs 8 15 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081 box35051_5_gram45_run16_eq (run_from_eq row35051Orientation.signs 8 7 0x4320321042a7a253425354914381408132618490a48021808230a3988296 box35051_5_gram45_run24_eq (box35051_5_gram45_run32_eq))))

def box35051_5_gram45 : Tree 11 := .close 39 0x4320321042a7a253425354914381408132618490a48021808230a3988296a395a0958193a9839253915386914081a05153418031a398a3956195a985a16585938193619354914391809150919531
private theorem box35051_5_gram45_checked : box35051_5_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram45_run (by decide +kernel)

def box35051_5_gram41 : Tree 11 := .split 6 0xa653a398a395a98585939153 1 9 (150675454150606) box35051_5_gram42 box35051_5_gram45
private theorem box35051_5_gram41_checked : box35051_5_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box35051_5_gram41_run box35051_5_gram41_left_eq box35051_5_gram41_right_eq box35051_5_gram42_checked box35051_5_gram45_checked

private def box35051_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram40_right.bind (run row35051Orientation.signs 8 0x90749762706276429240642060a942a7a296a983a6534281a490a398a983a083a398a395a983a398a395a965a653a39882968695a98585939253))).map Grid.toRows)
private def box35051_5_gram46_run0 : Option (Grid 11) := box35051_5_gram46_run0Rows.map Grid.ofRows
private theorem box35051_5_gram46_run0_eq : (box35051_5_gram40_right.bind (run row35051Orientation.signs 8 0x90749762706276429240642060a942a7a296a983a6534281a490a398a983a083a398a395a983a398a395a965a653a39882968695a98585939253)) = box35051_5_gram46_run0 := by decide +kernel

private def box35051_5_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram46_run0.bind (run row35051Orientation.signs 8 0x90749762706276429240642060a942a7a296a983a6534281a490a398a983a083a398a395a983a398a395))).map Grid.toRows)
private def box35051_5_gram46_run8 : Option (Grid 11) := box35051_5_gram46_run8Rows.map Grid.ofRows
private theorem box35051_5_gram46_run8_eq : (box35051_5_gram46_run0.bind (run row35051Orientation.signs 8 0x90749762706276429240642060a942a7a296a983a6534281a490a398a983a083a398a395a983a398a395)) = box35051_5_gram46_run8 := by decide +kernel

private def box35051_5_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram46_run8.bind (run row35051Orientation.signs 8 0x90749762706276429240642060a942a7a296a983a6534281a490))).map Grid.toRows)
private def box35051_5_gram46_run16 : Option (Grid 11) := box35051_5_gram46_run16Rows.map Grid.ofRows
private theorem box35051_5_gram46_run16_eq : (box35051_5_gram46_run8.bind (run row35051Orientation.signs 8 0x90749762706276429240642060a942a7a296a983a6534281a490)) = box35051_5_gram46_run16 := by decide +kernel

private def box35051_5_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_5_gram46_run16.bind (run row35051Orientation.signs 5 0x90749762706276429240))).map Grid.toRows)
private def box35051_5_gram46_run24 : Option (Grid 11) := box35051_5_gram46_run24Rows.map Grid.ofRows
private theorem box35051_5_gram46_run24_eq : (box35051_5_gram46_run16.bind (run row35051Orientation.signs 5 0x90749762706276429240)) = box35051_5_gram46_run24 := by decide +kernel

private theorem box35051_5_gram46_run : box35051_5_gram40_right.bind (run row35051Orientation.signs 29 0x90749762706276429240642060a942a7a296a983a6534281a490a398a983a083a398a395a983a398a395a965a653a39882968695a98585939253) = box35051_5_gram46_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x90749762706276429240642060a942a7a296a983a6534281a490a398a983a083a398a395a983a398a395a965a653a39882968695a98585939253 box35051_5_gram46_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x90749762706276429240642060a942a7a296a983a6534281a490a398a983a083a398a395a983a398a395 box35051_5_gram46_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x90749762706276429240642060a942a7a296a983a6534281a490 box35051_5_gram46_run16_eq (box35051_5_gram46_run24_eq)))

def box35051_5_gram46 : Tree 11 := .close 29 0x90749762706276429240642060a942a7a296a983a6534281a490a398a983a083a398a395a983a398a395a965a653a39882968695a98585939253
private theorem box35051_5_gram46_checked : box35051_5_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box35051_5_gram46_run (by decide +kernel)

def box35051_5_gram40 : Tree 11 := .split 0 0x0 5 9 (-52687256422481) box35051_5_gram41 box35051_5_gram46
private theorem box35051_5_gram40_checked : box35051_5_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram40_run box35051_5_gram40_left_eq box35051_5_gram40_right_eq box35051_5_gram41_checked box35051_5_gram46_checked

def box35051_5_gram30 : Tree 11 := .split 1 0x9253 1 9 (111649969650822) box35051_5_gram31 box35051_5_gram40
private theorem box35051_5_gram30_checked : box35051_5_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_5_gram30_run box35051_5_gram30_left_eq box35051_5_gram30_right_eq box35051_5_gram31_checked box35051_5_gram40_checked

def box35051_5_gram0 : Tree 11 := .split 15 0x526332102130321021303210213032102130321095636153914021303210 5 9 (-100723812390429) box35051_5_gram1 box35051_5_gram30
private theorem box35051_5_gram0_checked : box35051_5_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_5_start = true :=
  Tree.checkToFrom_split_eq box35051_5_gram0_run box35051_5_gram0_left_eq box35051_5_gram0_right_eq box35051_5_gram1_checked box35051_5_gram30_checked

def box35051_5 : CoherenceTree 11 := .box box35051_5_gram0

theorem box35051_5_checked : box35051_5.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box35051_5_gram0)
    box35051_5_start_eq box35051_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
