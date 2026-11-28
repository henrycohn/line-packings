module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds

/-! # Gram checks for row 30327 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram30_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30327_15_gram60_run0 : Option (Grid 12) := box30327_15_gram60_run0Rows.map Grid.ofRows
private theorem box30327_15_gram60_run0_eq : (box30327_15_gram30_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_15_gram60_run0 := by decide +kernel

private theorem box30327_15_gram60_run : box30327_15_gram30_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_15_gram60_run0 :=
  box30327_15_gram60_run0_eq

private def box30327_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram60_run0 0 0 0 8 (164743236225479) false).map Grid.toRows)
private def box30327_15_gram60_left : Option (Grid 12) := box30327_15_gram60_leftRows.map Grid.ofRows
private theorem box30327_15_gram60_left_eq : splitChild? row30327Orientation.signs box30327_15_gram60_run0 0 0 0 8 (164743236225479) false = box30327_15_gram60_left := by decide +kernel

private def box30327_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram60_run0 0 0 0 8 (164743236225479) true).map Grid.toRows)
private def box30327_15_gram60_right : Option (Grid 12) := box30327_15_gram60_rightRows.map Grid.ofRows
private theorem box30327_15_gram60_right_eq : splitChild? row30327Orientation.signs box30327_15_gram60_run0 0 0 0 8 (164743236225479) true = box30327_15_gram60_right := by decide +kernel

private theorem box30327_15_gram61_run : box30327_15_gram60_left.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram60_left :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram60_left

private def box30327_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram60_left 0 0 0 5 (187221046937459) false).map Grid.toRows)
private def box30327_15_gram61_left : Option (Grid 12) := box30327_15_gram61_leftRows.map Grid.ofRows
private theorem box30327_15_gram61_left_eq : splitChild? row30327Orientation.signs box30327_15_gram60_left 0 0 0 5 (187221046937459) false = box30327_15_gram61_left := by decide +kernel

private def box30327_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram60_left 0 0 0 5 (187221046937459) true).map Grid.toRows)
private def box30327_15_gram61_right : Option (Grid 12) := box30327_15_gram61_rightRows.map Grid.ofRows
private theorem box30327_15_gram61_right_eq : splitChild? row30327Orientation.signs box30327_15_gram60_left 0 0 0 5 (187221046937459) true = box30327_15_gram61_right := by decide +kernel

private def box30327_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram61_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_15_gram62_run0 : Option (Grid 12) := box30327_15_gram62_run0Rows.map Grid.ofRows
private theorem box30327_15_gram62_run0_eq : (box30327_15_gram61_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_15_gram62_run0 := by decide +kernel

private theorem box30327_15_gram62_run : box30327_15_gram61_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_15_gram62_run0 :=
  box30327_15_gram62_run0_eq

private def box30327_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram62_run0 0 0 0 8 (142265425513499) false).map Grid.toRows)
private def box30327_15_gram62_left : Option (Grid 12) := box30327_15_gram62_leftRows.map Grid.ofRows
private theorem box30327_15_gram62_left_eq : splitChild? row30327Orientation.signs box30327_15_gram62_run0 0 0 0 8 (142265425513499) false = box30327_15_gram62_left := by decide +kernel

private def box30327_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram62_run0 0 0 0 8 (142265425513499) true).map Grid.toRows)
private def box30327_15_gram62_right : Option (Grid 12) := box30327_15_gram62_rightRows.map Grid.ofRows
private theorem box30327_15_gram62_right_eq : splitChild? row30327Orientation.signs box30327_15_gram62_run0 0 0 0 8 (142265425513499) true = box30327_15_gram62_right := by decide +kernel

private def box30327_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram62_left.bind (run row30327Orientation.signs 16 0x42a640a6a2b5b28564a254824210b2a840a660a28210a0858152405181508210))).map Grid.toRows)
private def box30327_15_gram63_run0 : Option (Grid 12) := box30327_15_gram63_run0Rows.map Grid.ofRows
private theorem box30327_15_gram63_run0_eq : (box30327_15_gram62_left.bind (run row30327Orientation.signs 16 0x42a640a6a2b5b28564a254824210b2a840a660a28210a0858152405181508210)) = box30327_15_gram63_run0 := by decide +kernel

private theorem box30327_15_gram63_run : box30327_15_gram62_left.bind (run row30327Orientation.signs 16 0x42a640a6a2b5b28564a254824210b2a840a660a28210a0858152405181508210) = box30327_15_gram63_run0 :=
  box30327_15_gram63_run0_eq

private def box30327_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram63_run0 0 0 0 5 (175982141581469) false).map Grid.toRows)
private def box30327_15_gram63_left : Option (Grid 12) := box30327_15_gram63_leftRows.map Grid.ofRows
private theorem box30327_15_gram63_left_eq : splitChild? row30327Orientation.signs box30327_15_gram63_run0 0 0 0 5 (175982141581469) false = box30327_15_gram63_left := by decide +kernel

private def box30327_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram63_run0 0 0 0 5 (175982141581469) true).map Grid.toRows)
private def box30327_15_gram63_right : Option (Grid 12) := box30327_15_gram63_rightRows.map Grid.ofRows
private theorem box30327_15_gram63_right_eq : splitChild? row30327Orientation.signs box30327_15_gram63_run0 0 0 0 5 (175982141581469) true = box30327_15_gram63_right := by decide +kernel

private def box30327_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram63_left.bind (run row30327Orientation.signs 32 0x769476b0b7a074a064a040a67496b085a08560a470b3708364a260a2a482a082b05280524051a6b076b0b7a087a076a04280825054104210b0a842a640a6b285a285a08570b364a260a2a482a082b05280524051825021504210))).map Grid.toRows)
private def box30327_15_gram64_run0 : Option (Grid 12) := box30327_15_gram64_run0Rows.map Grid.ofRows
private theorem box30327_15_gram64_run0_eq : (box30327_15_gram63_left.bind (run row30327Orientation.signs 32 0x769476b0b7a074a064a040a67496b085a08560a470b3708364a260a2a482a082b05280524051a6b076b0b7a087a076a04280825054104210b0a842a640a6b285a285a08570b364a260a2a482a082b05280524051825021504210)) = box30327_15_gram64_run0 := by decide +kernel

private def box30327_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram64_run0.bind (run row30327Orientation.signs 13 0x769476b0b7a074a064a040a67496b085a08560a470b3708364a2))).map Grid.toRows)
private def box30327_15_gram64_run32 : Option (Grid 12) := box30327_15_gram64_run32Rows.map Grid.ofRows
private theorem box30327_15_gram64_run32_eq : (box30327_15_gram64_run0.bind (run row30327Orientation.signs 13 0x769476b0b7a074a064a040a67496b085a08560a470b3708364a2)) = box30327_15_gram64_run32 := by decide +kernel

private theorem box30327_15_gram64_run : box30327_15_gram63_left.bind (run row30327Orientation.signs 45 0x769476b0b7a074a064a040a67496b085a08560a470b3708364a260a2a482a082b05280524051a6b076b0b7a087a076a04280825054104210b0a842a640a6b285a285a08570b364a260a2a482a082b05280524051825021504210) = box30327_15_gram64_run32 :=
  run_from_eq row30327Orientation.signs 32 13 0x769476b0b7a074a064a040a67496b085a08560a470b3708364a260a2a482a082b05280524051a6b076b0b7a087a076a04280825054104210b0a842a640a6b285a285a08570b364a260a2a482a082b05280524051825021504210 box30327_15_gram64_run0_eq (box30327_15_gram64_run32_eq)

def box30327_15_gram64 : Tree 12 := .close 45 0x769476b0b7a074a064a040a67496b085a08560a470b3708364a260a2a482a082b05280524051a6b076b0b7a087a076a04280825054104210b0a842a640a6b285a285a08570b364a260a2a482a082b05280524051825021504210
private theorem box30327_15_gram64_checked : box30327_15_gram64.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram64_run (by decide +kernel)

private def box30327_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram63_right.bind (run row30327Orientation.signs 32 0x504140212140542042a640524051a6b064a042a05410a4b842a640a6b48560a464a260a24051a6b042a05410a4b840a6b485a485b085a08564a260a2b052a0524051b4a05410421040a6a2b5b28564a260a2a482a05140518250541082104210a185a0854085a152b052405181502150))).map Grid.toRows)
private def box30327_15_gram65_run0 : Option (Grid 12) := box30327_15_gram65_run0Rows.map Grid.ofRows
private theorem box30327_15_gram65_run0_eq : (box30327_15_gram63_right.bind (run row30327Orientation.signs 32 0x504140212140542042a640524051a6b064a042a05410a4b842a640a6b48560a464a260a24051a6b042a05410a4b840a6b485a485b085a08564a260a2b052a0524051b4a05410421040a6a2b5b28564a260a2a482a05140518250541082104210a185a0854085a152b052405181502150)) = box30327_15_gram65_run0 := by decide +kernel

private def box30327_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram65_run0.bind (run row30327Orientation.signs 24 0x504140212140542042a640524051a6b064a042a05410a4b842a640a6b48560a464a260a24051a6b042a05410a4b840a6))).map Grid.toRows)
private def box30327_15_gram65_run32 : Option (Grid 12) := box30327_15_gram65_run32Rows.map Grid.ofRows
private theorem box30327_15_gram65_run32_eq : (box30327_15_gram65_run0.bind (run row30327Orientation.signs 24 0x504140212140542042a640524051a6b064a042a05410a4b842a640a6b48560a464a260a24051a6b042a05410a4b840a6)) = box30327_15_gram65_run32 := by decide +kernel

private theorem box30327_15_gram65_run : box30327_15_gram63_right.bind (run row30327Orientation.signs 56 0x504140212140542042a640524051a6b064a042a05410a4b842a640a6b48560a464a260a24051a6b042a05410a4b840a6b485a485b085a08564a260a2b052a0524051b4a05410421040a6a2b5b28564a260a2a482a05140518250541082104210a185a0854085a152b052405181502150) = box30327_15_gram65_run32 :=
  run_from_eq row30327Orientation.signs 32 24 0x504140212140542042a640524051a6b064a042a05410a4b842a640a6b48560a464a260a24051a6b042a05410a4b840a6b485a485b085a08564a260a2b052a0524051b4a05410421040a6a2b5b28564a260a2a482a05140518250541082104210a185a0854085a152b052405181502150 box30327_15_gram65_run0_eq (box30327_15_gram65_run32_eq)

def box30327_15_gram65 : Tree 12 := .close 56 0x504140212140542042a640524051a6b064a042a05410a4b842a640a6b48560a464a260a24051a6b042a05410a4b840a6b485a485b085a08564a260a2b052a0524051b4a05410421040a6a2b5b28564a260a2a482a05140518250541082104210a185a0854085a152b052405181502150
private theorem box30327_15_gram65_checked : box30327_15_gram65.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram65_run (by decide +kernel)

def box30327_15_gram63 : Tree 12 := .split 16 0x42a640a6a2b5b28564a254824210b2a840a660a28210a0858152405181508210 0 5 (175982141581469) box30327_15_gram64 box30327_15_gram65
private theorem box30327_15_gram63_checked : box30327_15_gram63.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram63_run box30327_15_gram63_left_eq box30327_15_gram63_right_eq box30327_15_gram64_checked box30327_15_gram65_checked

private def box30327_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram62_right.bind (run row30327Orientation.signs 20 0xb052a05240514380a2b582b5a485b285825454104210b2a88254405154104210a085408540515480))).map Grid.toRows)
private def box30327_15_gram66_run0 : Option (Grid 12) := box30327_15_gram66_run0Rows.map Grid.ofRows
private theorem box30327_15_gram66_run0_eq : (box30327_15_gram62_right.bind (run row30327Orientation.signs 20 0xb052a05240514380a2b582b5a485b285825454104210b2a88254405154104210a085408540515480)) = box30327_15_gram66_run0 := by decide +kernel

private theorem box30327_15_gram66_run : box30327_15_gram62_right.bind (run row30327Orientation.signs 20 0xb052a05240514380a2b582b5a485b285825454104210b2a88254405154104210a085408540515480) = box30327_15_gram66_run0 :=
  box30327_15_gram66_run0_eq

private def box30327_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram66_run0 0 0 0 5 (175982141581469) false).map Grid.toRows)
private def box30327_15_gram66_left : Option (Grid 12) := box30327_15_gram66_leftRows.map Grid.ofRows
private theorem box30327_15_gram66_left_eq : splitChild? row30327Orientation.signs box30327_15_gram66_run0 0 0 0 5 (175982141581469) false = box30327_15_gram66_left := by decide +kernel

private def box30327_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram66_run0 0 0 0 5 (175982141581469) true).map Grid.toRows)
private def box30327_15_gram66_right : Option (Grid 12) := box30327_15_gram66_rightRows.map Grid.ofRows
private theorem box30327_15_gram66_right_eq : splitChild? row30327Orientation.signs box30327_15_gram66_run0 0 0 0 5 (175982141581469) true = box30327_15_gram66_right := by decide +kernel

private def box30327_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram66_left.bind (run row30327Orientation.signs 32 0x904190a49182984292b6a970b960a96090a49041a9b842a6a3b570b364a260a29182b052a05298425340814092b642a6a2b54385b28598b4b964825464a254104210a4b842a6b485a0854051b4a0815021505410))).map Grid.toRows)
private def box30327_15_gram67_run0 : Option (Grid 12) := box30327_15_gram67_run0Rows.map Grid.ofRows
private theorem box30327_15_gram67_run0_eq : (box30327_15_gram66_left.bind (run row30327Orientation.signs 32 0x904190a49182984292b6a970b960a96090a49041a9b842a6a3b570b364a260a29182b052a05298425340814092b642a6a2b54385b28598b4b964825464a254104210a4b842a6b485a0854051b4a0815021505410)) = box30327_15_gram67_run0 := by decide +kernel

private def box30327_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram67_run0.bind (run row30327Orientation.signs 10 0x904190a49182984292b6a970b960a96090a49041))).map Grid.toRows)
private def box30327_15_gram67_run32 : Option (Grid 12) := box30327_15_gram67_run32Rows.map Grid.ofRows
private theorem box30327_15_gram67_run32_eq : (box30327_15_gram67_run0.bind (run row30327Orientation.signs 10 0x904190a49182984292b6a970b960a96090a49041)) = box30327_15_gram67_run32 := by decide +kernel

private theorem box30327_15_gram67_run : box30327_15_gram66_left.bind (run row30327Orientation.signs 42 0x904190a49182984292b6a970b960a96090a49041a9b842a6a3b570b364a260a29182b052a05298425340814092b642a6a2b54385b28598b4b964825464a254104210a4b842a6b485a0854051b4a0815021505410) = box30327_15_gram67_run32 :=
  run_from_eq row30327Orientation.signs 32 10 0x904190a49182984292b6a970b960a96090a49041a9b842a6a3b570b364a260a29182b052a05298425340814092b642a6a2b54385b28598b4b964825464a254104210a4b842a6b485a0854051b4a0815021505410 box30327_15_gram67_run0_eq (box30327_15_gram67_run32_eq)

private def box30327_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram67_run32 0 0 0 8 (153504330869489) false).map Grid.toRows)
private def box30327_15_gram67_left : Option (Grid 12) := box30327_15_gram67_leftRows.map Grid.ofRows
private theorem box30327_15_gram67_left_eq : splitChild? row30327Orientation.signs box30327_15_gram67_run32 0 0 0 8 (153504330869489) false = box30327_15_gram67_left := by decide +kernel

private def box30327_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram67_run32 0 0 0 8 (153504330869489) true).map Grid.toRows)
private def box30327_15_gram67_right : Option (Grid 12) := box30327_15_gram67_rightRows.map Grid.ofRows
private theorem box30327_15_gram67_right_eq : splitChild? row30327Orientation.signs box30327_15_gram67_run32 0 0 0 8 (153504330869489) true = box30327_15_gram67_right := by decide +kernel

private def box30327_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram67_left.bind (run row30327Orientation.signs 32 0xa07660a4a694769470b34051a6b076b0b7a074a064a0a9705410a4b890b740a67496b485a085769490b370b364a260a2b052405190415431a6b076b031b0b7a074a042a04380b960b15074a9a4b8b3a853a893a7a2b5a0b5b485a385b285b085a08590a4a08391829842814240515380a970a9608250))).map Grid.toRows)
private def box30327_15_gram68_run0 : Option (Grid 12) := box30327_15_gram68_run0Rows.map Grid.ofRows
private theorem box30327_15_gram68_run0_eq : (box30327_15_gram67_left.bind (run row30327Orientation.signs 32 0xa07660a4a694769470b34051a6b076b0b7a074a064a0a9705410a4b890b740a67496b485a085769490b370b364a260a2b052405190415431a6b076b031b0b7a074a042a04380b960b15074a9a4b8b3a853a893a7a2b5a0b5b485a385b285b085a08590a4a08391829842814240515380a970a9608250)) = box30327_15_gram68_run0 := by decide +kernel

private def box30327_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram68_run0.bind (run row30327Orientation.signs 27 0xa07660a4a694769470b34051a6b076b0b7a074a064a0a9705410a4b890b740a67496b485a085769490b370b364a260a2b05240519041))).map Grid.toRows)
private def box30327_15_gram68_run32 : Option (Grid 12) := box30327_15_gram68_run32Rows.map Grid.ofRows
private theorem box30327_15_gram68_run32_eq : (box30327_15_gram68_run0.bind (run row30327Orientation.signs 27 0xa07660a4a694769470b34051a6b076b0b7a074a064a0a9705410a4b890b740a67496b485a085769490b370b364a260a2b05240519041)) = box30327_15_gram68_run32 := by decide +kernel

private theorem box30327_15_gram68_run : box30327_15_gram67_left.bind (run row30327Orientation.signs 59 0xa07660a4a694769470b34051a6b076b0b7a074a064a0a9705410a4b890b740a67496b485a085769490b370b364a260a2b052405190415431a6b076b031b0b7a074a042a04380b960b15074a9a4b8b3a853a893a7a2b5a0b5b485a385b285b085a08590a4a08391829842814240515380a970a9608250) = box30327_15_gram68_run32 :=
  run_from_eq row30327Orientation.signs 32 27 0xa07660a4a694769470b34051a6b076b0b7a074a064a0a9705410a4b890b740a67496b485a085769490b370b364a260a2b052405190415431a6b076b031b0b7a074a042a04380b960b15074a9a4b8b3a853a893a7a2b5a0b5b485a385b285b085a08590a4a08391829842814240515380a970a9608250 box30327_15_gram68_run0_eq (box30327_15_gram68_run32_eq)

def box30327_15_gram68 : Tree 12 := .close 59 0xa07660a4a694769470b34051a6b076b0b7a074a064a0a9705410a4b890b740a67496b485a085769490b370b364a260a2b052405190415431a6b076b031b0b7a074a042a04380b960b15074a9a4b8b3a853a893a7a2b5a0b5b485a385b285b085a08590a4a08391829842814240515380a970a9608250
private theorem box30327_15_gram68_checked : box30327_15_gram68.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram68_run (by decide +kernel)

private def box30327_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram67_right.bind (run row30327Orientation.signs 32 0x908398429041912093a790a792a642a6a2b5a385b28592a490a4825464a2a6b0a970a960534054104210a4b842a6b485438590a4a05470b360a2b05240519041a6b0a970a9605410a4b8b3a853a8a2b5b485a385b285b085a0854085a3848254918240515480438081508140))).map Grid.toRows)
private def box30327_15_gram69_run0 : Option (Grid 12) := box30327_15_gram69_run0Rows.map Grid.ofRows
private theorem box30327_15_gram69_run0_eq : (box30327_15_gram67_right.bind (run row30327Orientation.signs 32 0x908398429041912093a790a792a642a6a2b5a385b28592a490a4825464a2a6b0a970a960534054104210a4b842a6b485438590a4a05470b360a2b05240519041a6b0a970a9605410a4b8b3a853a8a2b5b485a385b285b085a0854085a3848254918240515480438081508140)) = box30327_15_gram69_run0 := by decide +kernel

private def box30327_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram69_run0.bind (run row30327Orientation.signs 22 0x908398429041912093a790a792a642a6a2b5a385b28592a490a4825464a2a6b0a970a960534054104210a4b8))).map Grid.toRows)
private def box30327_15_gram69_run32 : Option (Grid 12) := box30327_15_gram69_run32Rows.map Grid.ofRows
private theorem box30327_15_gram69_run32_eq : (box30327_15_gram69_run0.bind (run row30327Orientation.signs 22 0x908398429041912093a790a792a642a6a2b5a385b28592a490a4825464a2a6b0a970a960534054104210a4b8)) = box30327_15_gram69_run32 := by decide +kernel

private theorem box30327_15_gram69_run : box30327_15_gram67_right.bind (run row30327Orientation.signs 54 0x908398429041912093a790a792a642a6a2b5a385b28592a490a4825464a2a6b0a970a960534054104210a4b842a6b485438590a4a05470b360a2b05240519041a6b0a970a9605410a4b8b3a853a8a2b5b485a385b285b085a0854085a3848254918240515480438081508140) = box30327_15_gram69_run32 :=
  run_from_eq row30327Orientation.signs 32 22 0x908398429041912093a790a792a642a6a2b5a385b28592a490a4825464a2a6b0a970a960534054104210a4b842a6b485438590a4a05470b360a2b05240519041a6b0a970a9605410a4b8b3a853a8a2b5b485a385b285b085a0854085a3848254918240515480438081508140 box30327_15_gram69_run0_eq (box30327_15_gram69_run32_eq)

def box30327_15_gram69 : Tree 12 := .close 54 0x908398429041912093a790a792a642a6a2b5a385b28592a490a4825464a2a6b0a970a960534054104210a4b842a6b485438590a4a05470b360a2b05240519041a6b0a970a9605410a4b8b3a853a8a2b5b485a385b285b085a0854085a3848254918240515480438081508140
private theorem box30327_15_gram69_checked : box30327_15_gram69.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram69_run (by decide +kernel)

def box30327_15_gram67 : Tree 12 := .split 42 0x904190a49182984292b6a970b960a96090a49041a9b842a6a3b570b364a260a29182b052a05298425340814092b642a6a2b54385b28598b4b964825464a254104210a4b842a6b485a0854051b4a0815021505410 0 8 (153504330869489) box30327_15_gram68 box30327_15_gram69
private theorem box30327_15_gram67_checked : box30327_15_gram67.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram67_run box30327_15_gram67_left_eq box30327_15_gram67_right_eq box30327_15_gram68_checked box30327_15_gram69_checked

private def box30327_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram66_right.bind (run row30327Orientation.signs 32 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b893a742a67496a2b5b1a5b485b28560a4b964a9648254a15470b364a260a2b052a0424051a6b076b042a076905410a4b8b3a842a6a2b5b485a385b28590a460a4a3548254a05470b364a260a2b052a94240519041534054104210a4b842a6a2b5b485a4854385b285b085a085408591a4825464a2a15242514051b4a021505410))).map Grid.toRows)
private def box30327_15_gram70_run0 : Option (Grid 12) := box30327_15_gram70_run0Rows.map Grid.ofRows
private theorem box30327_15_gram70_run0_eq : (box30327_15_gram66_right.bind (run row30327Orientation.signs 32 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b893a742a67496a2b5b1a5b485b28560a4b964a9648254a15470b364a260a2b052a0424051a6b076b042a076905410a4b8b3a842a6a2b5b485a385b28590a460a4a3548254a05470b364a260a2b052a94240519041534054104210a4b842a6a2b5b485a4854385b285b085a085408591a4825464a2a15242514051b4a021505410)) = box30327_15_gram70_run0 := by decide +kernel

private def box30327_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram70_run0.bind (run row30327Orientation.signs 32 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b893a742a67496a2b5b1a5b485b28560a4b964a9648254a15470b364a260a2b052a0424051a6b076b042a076905410a4b8b3a842a6a2b5b485a385b28590a460a4))).map Grid.toRows)
private def box30327_15_gram70_run32 : Option (Grid 12) := box30327_15_gram70_run32Rows.map Grid.ofRows
private theorem box30327_15_gram70_run32_eq : (box30327_15_gram70_run0.bind (run row30327Orientation.signs 32 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b893a742a67496a2b5b1a5b485b28560a4b964a9648254a15470b364a260a2b052a0424051a6b076b042a076905410a4b8b3a842a6a2b5b485a385b28590a460a4)) = box30327_15_gram70_run32 := by decide +kernel

private def box30327_15_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram70_run32.bind (run row30327Orientation.signs 19 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b8))).map Grid.toRows)
private def box30327_15_gram70_run64 : Option (Grid 12) := box30327_15_gram70_run64Rows.map Grid.ofRows
private theorem box30327_15_gram70_run64_eq : (box30327_15_gram70_run32.bind (run row30327Orientation.signs 19 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b8)) = box30327_15_gram70_run64 := by decide +kernel

private theorem box30327_15_gram70_run : box30327_15_gram66_right.bind (run row30327Orientation.signs 83 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b893a742a67496a2b5b1a5b485b28560a4b964a9648254a15470b364a260a2b052a0424051a6b076b042a076905410a4b8b3a842a6a2b5b485a385b28590a460a4a3548254a05470b364a260a2b052a94240519041534054104210a4b842a6a2b5b485a4854385b285b085a085408591a4825464a2a15242514051b4a021505410) = box30327_15_gram70_run64 :=
  run_from_eq row30327Orientation.signs 32 51 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b893a742a67496a2b5b1a5b485b28560a4b964a9648254a15470b364a260a2b052a0424051a6b076b042a076905410a4b8b3a842a6a2b5b485a385b28590a460a4a3548254a05470b364a260a2b052a94240519041534054104210a4b842a6a2b5b485a4854385b285b085a085408591a4825464a2a15242514051b4a021505410 box30327_15_gram70_run0_eq (run_from_eq row30327Orientation.signs 32 19 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b893a742a67496a2b5b1a5b485b28560a4b964a9648254a15470b364a260a2b052a0424051a6b076b042a076905410a4b8b3a842a6a2b5b485a385b28590a460a4 box30327_15_gram70_run32_eq (box30327_15_gram70_run64_eq))

def box30327_15_gram70 : Tree 12 := .close 83 0x614061206497749660a47694619491b364a260a24052a042a6b076b031b0b7a074a042a0a4b893a742a67496a2b5b1a5b485b28560a4b964a9648254a15470b364a260a2b052a0424051a6b076b042a076905410a4b8b3a842a6a2b5b485a385b28590a460a4a3548254a05470b364a260a2b052a94240519041534054104210a4b842a6a2b5b485a4854385b285b085a085408591a4825464a2a15242514051b4a021505410
private theorem box30327_15_gram70_checked : box30327_15_gram70.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram70_run (by decide +kernel)

def box30327_15_gram66 : Tree 12 := .split 20 0xb052a05240514380a2b582b5a485b285825454104210b2a88254405154104210a085408540515480 0 5 (175982141581469) box30327_15_gram67 box30327_15_gram70
private theorem box30327_15_gram66_checked : box30327_15_gram66.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram66_run box30327_15_gram66_left_eq box30327_15_gram66_right_eq box30327_15_gram67_checked box30327_15_gram70_checked

def box30327_15_gram62 : Tree 12 := .split 1 0x2150 0 8 (142265425513499) box30327_15_gram63 box30327_15_gram66
private theorem box30327_15_gram62_checked : box30327_15_gram62.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram62_run box30327_15_gram62_left_eq box30327_15_gram62_right_eq box30327_15_gram63_checked box30327_15_gram66_checked

private def box30327_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram61_right.bind (run row30327Orientation.signs 30 0xa05242a6a2b5b2858254421021a5a15464a240515410a48540515410b2a4a25440515410421042a621a5b485a15440515410a0854085405154802150))).map Grid.toRows)
private def box30327_15_gram71_run0 : Option (Grid 12) := box30327_15_gram71_run0Rows.map Grid.ofRows
private theorem box30327_15_gram71_run0_eq : (box30327_15_gram61_right.bind (run row30327Orientation.signs 30 0xa05242a6a2b5b2858254421021a5a15464a240515410a48540515410b2a4a25440515410421042a621a5b485a15440515410a0854085405154802150)) = box30327_15_gram71_run0 := by decide +kernel

private theorem box30327_15_gram71_run : box30327_15_gram61_right.bind (run row30327Orientation.signs 30 0xa05242a6a2b5b2858254421021a5a15464a240515410a48540515410b2a4a25440515410421042a621a5b485a15440515410a0854085405154802150) = box30327_15_gram71_run0 :=
  box30327_15_gram71_run0_eq

private def box30327_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram71_run0 0 0 0 8 (142265425513499) false).map Grid.toRows)
private def box30327_15_gram71_left : Option (Grid 12) := box30327_15_gram71_leftRows.map Grid.ofRows
private theorem box30327_15_gram71_left_eq : splitChild? row30327Orientation.signs box30327_15_gram71_run0 0 0 0 8 (142265425513499) false = box30327_15_gram71_left := by decide +kernel

private def box30327_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram71_run0 0 0 0 8 (142265425513499) true).map Grid.toRows)
private def box30327_15_gram71_right : Option (Grid 12) := box30327_15_gram71_rightRows.map Grid.ofRows
private theorem box30327_15_gram71_right_eq : splitChild? row30327Orientation.signs box30327_15_gram71_run0 0 0 0 8 (142265425513499) true = box30327_15_gram71_right := by decide +kernel

private def box30327_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram71_left.bind (run row30327Orientation.signs 3 0xb4a0a085b052))).map Grid.toRows)
private def box30327_15_gram72_run0 : Option (Grid 12) := box30327_15_gram72_run0Rows.map Grid.ofRows
private theorem box30327_15_gram72_run0_eq : (box30327_15_gram71_left.bind (run row30327Orientation.signs 3 0xb4a0a085b052)) = box30327_15_gram72_run0 := by decide +kernel

private theorem box30327_15_gram72_run : box30327_15_gram71_left.bind (run row30327Orientation.signs 3 0xb4a0a085b052) = box30327_15_gram72_run0 :=
  box30327_15_gram72_run0_eq

private def box30327_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram72_run0 0 0 0 5 (198459952293449) false).map Grid.toRows)
private def box30327_15_gram72_left : Option (Grid 12) := box30327_15_gram72_leftRows.map Grid.ofRows
private theorem box30327_15_gram72_left_eq : splitChild? row30327Orientation.signs box30327_15_gram72_run0 0 0 0 5 (198459952293449) false = box30327_15_gram72_left := by decide +kernel

private def box30327_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram72_run0 0 0 0 5 (198459952293449) true).map Grid.toRows)
private def box30327_15_gram72_right : Option (Grid 12) := box30327_15_gram72_rightRows.map Grid.ofRows
private theorem box30327_15_gram72_right_eq : splitChild? row30327Orientation.signs box30327_15_gram72_run0 0 0 0 5 (198459952293449) true = box30327_15_gram72_right := by decide +kernel

private def box30327_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram72_left.bind (run row30327Orientation.signs 13 0x5041542042a640a6a05464a260a24210a4b8b485405121505410))).map Grid.toRows)
private def box30327_15_gram73_run0 : Option (Grid 12) := box30327_15_gram73_run0Rows.map Grid.ofRows
private theorem box30327_15_gram73_run0_eq : (box30327_15_gram72_left.bind (run row30327Orientation.signs 13 0x5041542042a640a6a05464a260a24210a4b8b485405121505410)) = box30327_15_gram73_run0 := by decide +kernel

private theorem box30327_15_gram73_run : box30327_15_gram72_left.bind (run row30327Orientation.signs 13 0x5041542042a640a6a05464a260a24210a4b8b485405121505410) = box30327_15_gram73_run0 :=
  box30327_15_gram73_run0_eq

def box30327_15_gram73 : Tree 12 := .close 13 0x5041542042a640a6a05464a260a24210a4b8b485405121505410
private theorem box30327_15_gram73_checked : box30327_15_gram73.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram73_run (by decide +kernel)

private def box30327_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram72_right.bind (run row30327Orientation.signs 6 0x408550424251405154802150))).map Grid.toRows)
private def box30327_15_gram74_run0 : Option (Grid 12) := box30327_15_gram74_run0Rows.map Grid.ofRows
private theorem box30327_15_gram74_run0_eq : (box30327_15_gram72_right.bind (run row30327Orientation.signs 6 0x408550424251405154802150)) = box30327_15_gram74_run0 := by decide +kernel

private theorem box30327_15_gram74_run : box30327_15_gram72_right.bind (run row30327Orientation.signs 6 0x408550424251405154802150) = box30327_15_gram74_run0 :=
  box30327_15_gram74_run0_eq

def box30327_15_gram74 : Tree 12 := .close 6 0x408550424251405154802150
private theorem box30327_15_gram74_checked : box30327_15_gram74.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram74_run (by decide +kernel)

def box30327_15_gram72 : Tree 12 := .split 3 0xb4a0a085b052 0 5 (198459952293449) box30327_15_gram73 box30327_15_gram74
private theorem box30327_15_gram72_checked : box30327_15_gram72.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram72_run box30327_15_gram72_left_eq box30327_15_gram72_right_eq box30327_15_gram73_checked box30327_15_gram74_checked

private def box30327_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram71_right.bind (run row30327Orientation.signs 5 0x80545042425140515480))).map Grid.toRows)
private def box30327_15_gram75_run0 : Option (Grid 12) := box30327_15_gram75_run0Rows.map Grid.ofRows
private theorem box30327_15_gram75_run0_eq : (box30327_15_gram71_right.bind (run row30327Orientation.signs 5 0x80545042425140515480)) = box30327_15_gram75_run0 := by decide +kernel

private theorem box30327_15_gram75_run : box30327_15_gram71_right.bind (run row30327Orientation.signs 5 0x80545042425140515480) = box30327_15_gram75_run0 :=
  box30327_15_gram75_run0_eq

def box30327_15_gram75 : Tree 12 := .close 5 0x80545042425140515480
private theorem box30327_15_gram75_checked : box30327_15_gram75.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram75_run (by decide +kernel)

def box30327_15_gram71 : Tree 12 := .split 30 0xa05242a6a2b5b2858254421021a5a15464a240515410a48540515410b2a4a25440515410421042a621a5b485a15440515410a0854085405154802150 0 8 (142265425513499) box30327_15_gram72 box30327_15_gram75
private theorem box30327_15_gram71_checked : box30327_15_gram71.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram71_run box30327_15_gram71_left_eq box30327_15_gram71_right_eq box30327_15_gram72_checked box30327_15_gram75_checked

def box30327_15_gram61 : Tree 12 := .split 0 0x0 0 5 (187221046937459) box30327_15_gram62 box30327_15_gram71
private theorem box30327_15_gram61_checked : box30327_15_gram61.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram61_run box30327_15_gram61_left_eq box30327_15_gram61_right_eq box30327_15_gram62_checked box30327_15_gram71_checked

private def box30327_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram60_right.bind (run row30327Orientation.signs 3 0x504154104085))).map Grid.toRows)
private def box30327_15_gram76_run0 : Option (Grid 12) := box30327_15_gram76_run0Rows.map Grid.ofRows
private theorem box30327_15_gram76_run0_eq : (box30327_15_gram60_right.bind (run row30327Orientation.signs 3 0x504154104085)) = box30327_15_gram76_run0 := by decide +kernel

private theorem box30327_15_gram76_run : box30327_15_gram60_right.bind (run row30327Orientation.signs 3 0x504154104085) = box30327_15_gram76_run0 :=
  box30327_15_gram76_run0_eq

def box30327_15_gram76 : Tree 12 := .close 3 0x504154104085
private theorem box30327_15_gram76_checked : box30327_15_gram76.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram76_run (by decide +kernel)

def box30327_15_gram60 : Tree 12 := .split 1 0x4051 0 8 (164743236225479) box30327_15_gram61 box30327_15_gram76
theorem box30327_15_gram60_checked : box30327_15_gram60.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram60_run box30327_15_gram60_left_eq box30327_15_gram60_right_eq box30327_15_gram61_checked box30327_15_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
