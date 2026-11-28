module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram575_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_30_gram576_run0 : Option (Grid 12) := box30328_30_gram576_run0Rows.map Grid.ofRows
private theorem box30328_30_gram576_run0_eq : (box30328_30_gram575_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_30_gram576_run0 := by decide +kernel

private theorem box30328_30_gram576_run : box30328_30_gram575_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_30_gram576_run0 :=
  box30328_30_gram576_run0_eq

private def box30328_30_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram576_run0 0 0 0 5 (198286779212073) false).map Grid.toRows)
private def box30328_30_gram576_left : Option (Grid 12) := box30328_30_gram576_leftRows.map Grid.ofRows
private theorem box30328_30_gram576_left_eq : splitChild? row30328Orientation.signs box30328_30_gram576_run0 0 0 0 5 (198286779212073) false = box30328_30_gram576_left := by decide +kernel

private def box30328_30_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram576_run0 0 0 0 5 (198286779212073) true).map Grid.toRows)
private def box30328_30_gram576_right : Option (Grid 12) := box30328_30_gram576_rightRows.map Grid.ofRows
private theorem box30328_30_gram576_right_eq : splitChild? row30328Orientation.signs box30328_30_gram576_run0 0 0 0 5 (198286779212073) true = box30328_30_gram576_right := by decide +kernel

private def box30328_30_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram576_left.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0721072b5a0b571a5b0a5b052a051a1b0b2a0a051a1b0b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150))).map Grid.toRows)
private def box30328_30_gram577_run0 : Option (Grid 12) := box30328_30_gram577_run0Rows.map Grid.ofRows
private theorem box30328_30_gram577_run0_eq : (box30328_30_gram576_left.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0721072b5a0b571a5b0a5b052a051a1b0b2a0a051a1b0b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150)) = box30328_30_gram577_run0 := by decide +kernel

private theorem box30328_30_gram577_run : box30328_30_gram576_left.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0721072b5a0b571a5b0a5b052a051a1b0b2a0a051a1b0b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150) = box30328_30_gram577_run0 :=
  box30328_30_gram577_run0_eq

private def box30328_30_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram577_run0 0 0 0 7 (63558453405296) false).map Grid.toRows)
private def box30328_30_gram577_left : Option (Grid 12) := box30328_30_gram577_leftRows.map Grid.ofRows
private theorem box30328_30_gram577_left_eq : splitChild? row30328Orientation.signs box30328_30_gram577_run0 0 0 0 7 (63558453405296) false = box30328_30_gram577_left := by decide +kernel

private def box30328_30_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram577_run0 0 0 0 7 (63558453405296) true).map Grid.toRows)
private def box30328_30_gram577_right : Option (Grid 12) := box30328_30_gram577_rightRows.map Grid.ofRows
private theorem box30328_30_gram577_right_eq : splitChild? row30328Orientation.signs box30328_30_gram577_run0 0 0 0 7 (63558453405296) true = box30328_30_gram577_right := by decide +kernel

private def box30328_30_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram577_left.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703270312063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37063703270a2b5b1a5a0726072b052b071a051a1b071b0b2a072a0b3a7a2b5b1a5a072b052b071a051a1b071b0b2a072a0a370a2b5b1a5b052b071a051a1b071b0b2a0a2b5b1a56372a172a072b052b271b071a051327071207210))).map Grid.toRows)
private def box30328_30_gram578_run0 : Option (Grid 12) := box30328_30_gram578_run0Rows.map Grid.ofRows
private theorem box30328_30_gram578_run0_eq : (box30328_30_gram577_left.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703270312063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37063703270a2b5b1a5a0726072b052b071a051a1b071b0b2a072a0b3a7a2b5b1a5a072b052b071a051a1b071b0b2a072a0a370a2b5b1a5b052b071a051a1b071b0b2a0a2b5b1a56372a172a072b052b271b071a051327071207210)) = box30328_30_gram578_run0 := by decide +kernel

private def box30328_30_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram578_run0.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703270312063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37063703270a2b5b1a5a0726072b052b071a051a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_30_gram578_run32 : Option (Grid 12) := box30328_30_gram578_run32Rows.map Grid.ofRows
private theorem box30328_30_gram578_run32_eq : (box30328_30_gram578_run0.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703270312063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37063703270a2b5b1a5a0726072b052b071a051a1b071b0b2a072a0)) = box30328_30_gram578_run32 := by decide +kernel

private def box30328_30_gram578_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram578_run32.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a0))).map Grid.toRows)
private def box30328_30_gram578_run64 : Option (Grid 12) := box30328_30_gram578_run64Rows.map Grid.ofRows
private theorem box30328_30_gram578_run64_eq : (box30328_30_gram578_run32.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a0)) = box30328_30_gram578_run64 := by decide +kernel

private def box30328_30_gram578_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram578_run64.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b7))).map Grid.toRows)
private def box30328_30_gram578_run96 : Option (Grid 12) := box30328_30_gram578_run96Rows.map Grid.ofRows
private theorem box30328_30_gram578_run96_eq : (box30328_30_gram578_run64.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b7)) = box30328_30_gram578_run96 := by decide +kernel

private def box30328_30_gram578_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram578_run96.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052))).map Grid.toRows)
private def box30328_30_gram578_run128 : Option (Grid 12) := box30328_30_gram578_run128Rows.map Grid.ofRows
private theorem box30328_30_gram578_run128_eq : (box30328_30_gram578_run96.bind (run row30328Orientation.signs 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052)) = box30328_30_gram578_run128 := by decide +kernel

private theorem box30328_30_gram578_run : box30328_30_gram577_left.bind (run row30328Orientation.signs 160 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703270312063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37063703270a2b5b1a5a0726072b052b071a051a1b071b0b2a072a0b3a7a2b5b1a5a072b052b071a051a1b071b0b2a072a0a370a2b5b1a5b052b071a051a1b071b0b2a0a2b5b1a56372a172a072b052b271b071a051327071207210) = box30328_30_gram578_run128 :=
  run_from_eq row30328Orientation.signs 32 128 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703270312063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37063703270a2b5b1a5a0726072b052b071a051a1b071b0b2a072a0b3a7a2b5b1a5a072b052b071a051a1b071b0b2a072a0a370a2b5b1a5b052b071a051a1b071b0b2a0a2b5b1a56372a172a072b052b271b071a051327071207210 box30328_30_gram578_run0_eq (run_from_eq row30328Orientation.signs 32 96 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703270312063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37063703270a2b5b1a5a0726072b052b071a051a1b071b0b2a072a0 box30328_30_gram578_run32_eq (run_from_eq row30328Orientation.signs 32 64 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a0 box30328_30_gram578_run64_eq (run_from_eq row30328Orientation.signs 32 32 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b7 box30328_30_gram578_run96_eq (box30328_30_gram578_run128_eq))))

private def box30328_30_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram578_run128 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram578_left : Option (Grid 12) := box30328_30_gram578_leftRows.map Grid.ofRows
private theorem box30328_30_gram578_left_eq : splitChild? row30328Orientation.signs box30328_30_gram578_run128 0 0 5 7 (-159934907026389) false = box30328_30_gram578_left := by decide +kernel

private def box30328_30_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram578_run128 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram578_right : Option (Grid 12) := box30328_30_gram578_rightRows.map Grid.ofRows
private theorem box30328_30_gram578_right_eq : splitChild? row30328Orientation.signs box30328_30_gram578_run128 0 0 5 7 (-159934907026389) true = box30328_30_gram578_right := by decide +kernel

private def box30328_30_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram578_left.bind (run row30328Orientation.signs 32 0x918491649872917261728732643171b072a06370316076308130613061a963b843b882b680b692a686738753825397a2a6729172a0726072b052a051a6b0a1b0b2a072a063703270b3105310321063b882b692a62175865397a2a6726572a0726072b071a051a6b0a1b071b03170b310531063b831b7b3a7a2b572b5b1a571a5ba75a3705370))).map Grid.toRows)
private def box30328_30_gram579_run0 : Option (Grid 12) := box30328_30_gram579_run0Rows.map Grid.ofRows
private theorem box30328_30_gram579_run0_eq : (box30328_30_gram578_left.bind (run row30328Orientation.signs 32 0x918491649872917261728732643171b072a06370316076308130613061a963b843b882b680b692a686738753825397a2a6729172a0726072b052a051a6b0a1b0b2a072a063703270b3105310321063b882b692a62175865397a2a6726572a0726072b071a051a6b0a1b071b03170b310531063b831b7b3a7a2b572b5b1a571a5ba75a3705370)) = box30328_30_gram579_run0 := by decide +kernel

private def box30328_30_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram579_run0.bind (run row30328Orientation.signs 32 0x918491649872917261728732643171b072a06370316076308130613061a963b843b882b680b692a686738753825397a2a6729172a0726072b052a051a6b0a1b0b2a072a06370))).map Grid.toRows)
private def box30328_30_gram579_run32 : Option (Grid 12) := box30328_30_gram579_run32Rows.map Grid.ofRows
private theorem box30328_30_gram579_run32_eq : (box30328_30_gram579_run0.bind (run row30328Orientation.signs 32 0x918491649872917261728732643171b072a06370316076308130613061a963b843b882b680b692a686738753825397a2a6729172a0726072b052a051a6b0a1b0b2a072a06370)) = box30328_30_gram579_run32 := by decide +kernel

private def box30328_30_gram579_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram579_run32.bind (run row30328Orientation.signs 3 0x918491649872))).map Grid.toRows)
private def box30328_30_gram579_run64 : Option (Grid 12) := box30328_30_gram579_run64Rows.map Grid.ofRows
private theorem box30328_30_gram579_run64_eq : (box30328_30_gram579_run32.bind (run row30328Orientation.signs 3 0x918491649872)) = box30328_30_gram579_run64 := by decide +kernel

private theorem box30328_30_gram579_run : box30328_30_gram578_left.bind (run row30328Orientation.signs 67 0x918491649872917261728732643171b072a06370316076308130613061a963b843b882b680b692a686738753825397a2a6729172a0726072b052a051a6b0a1b0b2a072a063703270b3105310321063b882b692a62175865397a2a6726572a0726072b071a051a6b0a1b071b03170b310531063b831b7b3a7a2b572b5b1a571a5ba75a3705370) = box30328_30_gram579_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x918491649872917261728732643171b072a06370316076308130613061a963b843b882b680b692a686738753825397a2a6729172a0726072b052a051a6b0a1b0b2a072a063703270b3105310321063b882b692a62175865397a2a6726572a0726072b071a051a6b0a1b071b03170b310531063b831b7b3a7a2b572b5b1a571a5ba75a3705370 box30328_30_gram579_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x918491649872917261728732643171b072a06370316076308130613061a963b843b882b680b692a686738753825397a2a6729172a0726072b052a051a6b0a1b0b2a072a06370 box30328_30_gram579_run32_eq (box30328_30_gram579_run64_eq))

def box30328_30_gram579 : Tree 12 := .close 67 0x918491649872917261728732643171b072a06370316076308130613061a963b843b882b680b692a686738753825397a2a6729172a0726072b052a051a6b0a1b0b2a072a063703270b3105310321063b882b692a62175865397a2a6726572a0726072b071a051a6b0a1b071b03170b310531063b831b7b3a7a2b572b5b1a571a5ba75a3705370
private theorem box30328_30_gram579_checked : box30328_30_gram579.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram578_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram579_run (by decide +kernel)

private def box30328_30_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram578_right.bind (run row30328Orientation.signs 32 0x918498729172817287528732927171b082a072a087303210a8b781b782b680b692a6876586738073a85397a2a6726572a3729172a0726072b052b071a051a6b071b072a06370327031702170531063b831b792a6a2b572b5b1a571a5ba75b275a1758765867397a2a6726572a07260728752b052b071a051a1b071b0b2a082a072a0b37063703170b310))).map Grid.toRows)
private def box30328_30_gram580_run0 : Option (Grid 12) := box30328_30_gram580_run0Rows.map Grid.ofRows
private theorem box30328_30_gram580_run0_eq : (box30328_30_gram578_right.bind (run row30328Orientation.signs 32 0x918498729172817287528732927171b082a072a087303210a8b781b782b680b692a6876586738073a85397a2a6726572a3729172a0726072b052b071a051a6b071b072a06370327031702170531063b831b792a6a2b572b5b1a571a5ba75b275a1758765867397a2a6726572a07260728752b052b071a051a1b071b0b2a082a072a0b37063703170b310)) = box30328_30_gram580_run0 := by decide +kernel

private def box30328_30_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram580_run0.bind (run row30328Orientation.signs 32 0x918498729172817287528732927171b082a072a087303210a8b781b782b680b692a6876586738073a85397a2a6726572a3729172a0726072b052b071a051a6b071b072a0637032703170))).map Grid.toRows)
private def box30328_30_gram580_run32 : Option (Grid 12) := box30328_30_gram580_run32Rows.map Grid.ofRows
private theorem box30328_30_gram580_run32_eq : (box30328_30_gram580_run0.bind (run row30328Orientation.signs 32 0x918498729172817287528732927171b082a072a087303210a8b781b782b680b692a6876586738073a85397a2a6726572a3729172a0726072b052b071a051a6b071b072a0637032703170)) = box30328_30_gram580_run32 := by decide +kernel

private def box30328_30_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram580_run32.bind (run row30328Orientation.signs 5 0x91849872917281728752))).map Grid.toRows)
private def box30328_30_gram580_run64 : Option (Grid 12) := box30328_30_gram580_run64Rows.map Grid.ofRows
private theorem box30328_30_gram580_run64_eq : (box30328_30_gram580_run32.bind (run row30328Orientation.signs 5 0x91849872917281728752)) = box30328_30_gram580_run64 := by decide +kernel

private theorem box30328_30_gram580_run : box30328_30_gram578_right.bind (run row30328Orientation.signs 69 0x918498729172817287528732927171b082a072a087303210a8b781b782b680b692a6876586738073a85397a2a6726572a3729172a0726072b052b071a051a6b071b072a06370327031702170531063b831b792a6a2b572b5b1a571a5ba75b275a1758765867397a2a6726572a07260728752b052b071a051a1b071b0b2a082a072a0b37063703170b310) = box30328_30_gram580_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x918498729172817287528732927171b082a072a087303210a8b781b782b680b692a6876586738073a85397a2a6726572a3729172a0726072b052b071a051a6b071b072a06370327031702170531063b831b792a6a2b572b5b1a571a5ba75b275a1758765867397a2a6726572a07260728752b052b071a051a1b071b0b2a082a072a0b37063703170b310 box30328_30_gram580_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x918498729172817287528732927171b082a072a087303210a8b781b782b680b692a6876586738073a85397a2a6726572a3729172a0726072b052b071a051a6b071b072a0637032703170 box30328_30_gram580_run32_eq (box30328_30_gram580_run64_eq))

def box30328_30_gram580 : Tree 12 := .close 69 0x918498729172817287528732927171b082a072a087303210a8b781b782b680b692a6876586738073a85397a2a6726572a3729172a0726072b052b071a051a6b071b072a06370327031702170531063b831b792a6a2b572b5b1a571a5ba75b275a1758765867397a2a6726572a07260728752b052b071a051a1b071b0b2a082a072a0b37063703170b310
private theorem box30328_30_gram580_checked : box30328_30_gram580.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram578_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram580_run (by decide +kernel)

def box30328_30_gram578 : Tree 12 := .split 160 0x63b882b692a6a2b5b1a586738073a853a672a0726072b052b071a05187b0a1b071b0b2a072a0b37063703120b310531063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b370637032703120b31063b8a8b780b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37032703120b31063b880b6a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703270312063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a0b37063703270a2b5b1a5a0726072b052b071a051a1b071b0b2a072a0b3a7a2b5b1a5a072b052b071a051a1b071b0b2a072a0a370a2b5b1a5b052b071a051a1b071b0b2a0a2b5b1a56372a172a072b052b271b071a051327071207210 5 7 (-159934907026389) box30328_30_gram579 box30328_30_gram580
private theorem box30328_30_gram578_checked : box30328_30_gram578.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram577_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram578_run box30328_30_gram578_left_eq box30328_30_gram578_right_eq box30328_30_gram579_checked box30328_30_gram580_checked

private def box30328_30_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram577_right.bind (run row30328Orientation.signs 5 0xa1b0b2a06372a0513270))).map Grid.toRows)
private def box30328_30_gram581_run0 : Option (Grid 12) := box30328_30_gram581_run0Rows.map Grid.ofRows
private theorem box30328_30_gram581_run0_eq : (box30328_30_gram577_right.bind (run row30328Orientation.signs 5 0xa1b0b2a06372a0513270)) = box30328_30_gram581_run0 := by decide +kernel

private theorem box30328_30_gram581_run : box30328_30_gram577_right.bind (run row30328Orientation.signs 5 0xa1b0b2a06372a0513270) = box30328_30_gram581_run0 :=
  box30328_30_gram581_run0_eq

private def box30328_30_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram581_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram581_left : Option (Grid 12) := box30328_30_gram581_leftRows.map Grid.ofRows
private theorem box30328_30_gram581_left_eq : splitChild? row30328Orientation.signs box30328_30_gram581_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram581_left := by decide +kernel

private def box30328_30_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram581_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram581_right : Option (Grid 12) := box30328_30_gram581_rightRows.map Grid.ofRows
private theorem box30328_30_gram581_right_eq : splitChild? row30328Orientation.signs box30328_30_gram581_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram581_right := by decide +kernel

private def box30328_30_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram581_left.bind (run row30328Orientation.signs 18 0x63b8867363703120b3a772b5b3a5b1a571a5ba758753a372a17260725370327072507150))).map Grid.toRows)
private def box30328_30_gram582_run0 : Option (Grid 12) := box30328_30_gram582_run0Rows.map Grid.ofRows
private theorem box30328_30_gram582_run0_eq : (box30328_30_gram581_left.bind (run row30328Orientation.signs 18 0x63b8867363703120b3a772b5b3a5b1a571a5ba758753a372a17260725370327072507150)) = box30328_30_gram582_run0 := by decide +kernel

private theorem box30328_30_gram582_run : box30328_30_gram581_left.bind (run row30328Orientation.signs 18 0x63b8867363703120b3a772b5b3a5b1a571a5ba758753a372a17260725370327072507150) = box30328_30_gram582_run0 :=
  box30328_30_gram582_run0_eq

private def box30328_30_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram582_run0 0 0 0 5 (192673098970124) false).map Grid.toRows)
private def box30328_30_gram582_left : Option (Grid 12) := box30328_30_gram582_leftRows.map Grid.ofRows
private theorem box30328_30_gram582_left_eq : splitChild? row30328Orientation.signs box30328_30_gram582_run0 0 0 0 5 (192673098970124) false = box30328_30_gram582_left := by decide +kernel

private def box30328_30_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram582_run0 0 0 0 5 (192673098970124) true).map Grid.toRows)
private def box30328_30_gram582_right : Option (Grid 12) := box30328_30_gram582_rightRows.map Grid.ofRows
private theorem box30328_30_gram582_right_eq : splitChild? row30328Orientation.signs box30328_30_gram582_run0 0 0 0 5 (192673098970124) true = box30328_30_gram582_right := by decide +kernel

private def box30328_30_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram582_left.bind (run row30328Orientation.signs 32 0x5386638565838653538265728532653282a063705310321063b8a8b7b3a782b6a2b5a0b5b3a586738073a8538753a3726072b052b2717251a051537032703170725071502150))).map Grid.toRows)
private def box30328_30_gram583_run0 : Option (Grid 12) := box30328_30_gram583_run0Rows.map Grid.ofRows
private theorem box30328_30_gram583_run0_eq : (box30328_30_gram582_left.bind (run row30328Orientation.signs 32 0x5386638565838653538265728532653282a063705310321063b8a8b7b3a782b6a2b5a0b5b3a586738073a8538753a3726072b052b2717251a051537032703170725071502150)) = box30328_30_gram583_run0 := by decide +kernel

private def box30328_30_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram583_run0.bind (run row30328Orientation.signs 3 0x538663856583))).map Grid.toRows)
private def box30328_30_gram583_run32 : Option (Grid 12) := box30328_30_gram583_run32Rows.map Grid.ofRows
private theorem box30328_30_gram583_run32_eq : (box30328_30_gram583_run0.bind (run row30328Orientation.signs 3 0x538663856583)) = box30328_30_gram583_run32 := by decide +kernel

private theorem box30328_30_gram583_run : box30328_30_gram582_left.bind (run row30328Orientation.signs 35 0x5386638565838653538265728532653282a063705310321063b8a8b7b3a782b6a2b5a0b5b3a586738073a8538753a3726072b052b2717251a051537032703170725071502150) = box30328_30_gram583_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x5386638565838653538265728532653282a063705310321063b8a8b7b3a782b6a2b5a0b5b3a586738073a8538753a3726072b052b2717251a051537032703170725071502150 box30328_30_gram583_run0_eq (box30328_30_gram583_run32_eq)

def box30328_30_gram583 : Tree 12 := .close 35 0x5386638565838653538265728532653282a063705310321063b8a8b7b3a782b6a2b5a0b5b3a586738073a8538753a3726072b052b2717251a051537032703170725071502150
private theorem box30328_30_gram583_checked : box30328_30_gram583.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram582_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram583_run (by decide +kernel)

private def box30328_30_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram582_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram584_run0 : Option (Grid 12) := box30328_30_gram584_run0Rows.map Grid.ofRows
private theorem box30328_30_gram584_run0_eq : (box30328_30_gram582_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram584_run0 := by decide +kernel

private theorem box30328_30_gram584_run : box30328_30_gram582_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram584_run0 :=
  box30328_30_gram584_run0_eq

def box30328_30_gram584 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram584_checked : box30328_30_gram584.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram582_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram584_run (by decide +kernel)

def box30328_30_gram582 : Tree 12 := .split 18 0x63b8867363703120b3a772b5b3a5b1a571a5ba758753a372a17260725370327072507150 0 5 (192673098970124) box30328_30_gram583 box30328_30_gram584
private theorem box30328_30_gram582_checked : box30328_30_gram582.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram581_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram582_run box30328_30_gram582_left_eq box30328_30_gram582_right_eq box30328_30_gram583_checked box30328_30_gram584_checked

private def box30328_30_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram581_right.bind (run row30328Orientation.signs 32 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a586738073a853a3723172a072b052a1b071b0b2a072a063703270b31063b8b3a7a2b5b1a58673a0726072b052a1b0b2a072a0a3706370b310b071a051a1b071b0a2b5b1a53172a0726072b052b071a051a1b071b0b2a0a2b5b1a5b275a175a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_30_gram585_run0 : Option (Grid 12) := box30328_30_gram585_run0Rows.map Grid.ofRows
private theorem box30328_30_gram585_run0_eq : (box30328_30_gram581_right.bind (run row30328Orientation.signs 32 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a586738073a853a3723172a072b052a1b071b0b2a072a063703270b31063b8b3a7a2b5b1a58673a0726072b052a1b0b2a072a0a3706370b310b071a051a1b071b0a2b5b1a53172a0726072b052b071a051a1b071b0b2a0a2b5b1a5b275a175a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b0a5ba7587535370)) = box30328_30_gram585_run0 := by decide +kernel

private def box30328_30_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram585_run0.bind (run row30328Orientation.signs 32 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a586738073a853a3723172a072b052a1b071b0b2a072a063703270b31063b8b3a7a2b5b1a58673a0726072b052a1b0b2a072a0a3706370b310b071a051a1b071b0a2b5))).map Grid.toRows)
private def box30328_30_gram585_run32 : Option (Grid 12) := box30328_30_gram585_run32Rows.map Grid.ofRows
private theorem box30328_30_gram585_run32_eq : (box30328_30_gram585_run0.bind (run row30328Orientation.signs 32 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a586738073a853a3723172a072b052a1b071b0b2a072a063703270b31063b8b3a7a2b5b1a58673a0726072b052a1b0b2a072a0a3706370b310b071a051a1b071b0a2b5)) = box30328_30_gram585_run32 := by decide +kernel

private def box30328_30_gram585_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram585_run32.bind (run row30328Orientation.signs 32 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a58673))).map Grid.toRows)
private def box30328_30_gram585_run64 : Option (Grid 12) := box30328_30_gram585_run64Rows.map Grid.ofRows
private theorem box30328_30_gram585_run64_eq : (box30328_30_gram585_run32.bind (run row30328Orientation.signs 32 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a58673)) = box30328_30_gram585_run64 := by decide +kernel

private def box30328_30_gram585_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram585_run64.bind (run row30328Orientation.signs 7 0x2076768572858675607387637263))).map Grid.toRows)
private def box30328_30_gram585_run96 : Option (Grid 12) := box30328_30_gram585_run96Rows.map Grid.ofRows
private theorem box30328_30_gram585_run96_eq : (box30328_30_gram585_run64.bind (run row30328Orientation.signs 7 0x2076768572858675607387637263)) = box30328_30_gram585_run96 := by decide +kernel

private theorem box30328_30_gram585_run : box30328_30_gram581_right.bind (run row30328Orientation.signs 103 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a586738073a853a3723172a072b052a1b071b0b2a072a063703270b31063b8b3a7a2b5b1a58673a0726072b052a1b0b2a072a0a3706370b310b071a051a1b071b0a2b5b1a53172a0726072b052b071a051a1b071b0b2a0a2b5b1a5b275a175a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b0a5ba7587535370) = box30328_30_gram585_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a586738073a853a3723172a072b052a1b071b0b2a072a063703270b31063b8b3a7a2b5b1a58673a0726072b052a1b0b2a072a0a3706370b310b071a051a1b071b0a2b5b1a53172a0726072b052b071a051a1b071b0b2a0a2b5b1a5b275a175a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b0a5ba7587535370 box30328_30_gram585_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a586738073a853a3723172a072b052a1b071b0b2a072a063703270b31063b8b3a7a2b5b1a58673a0726072b052a1b0b2a072a0a3706370b310b071a051a1b071b0a2b5 box30328_30_gram585_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a58673 box30328_30_gram585_run64_eq (box30328_30_gram585_run96_eq)))

def box30328_30_gram585 : Tree 12 := .close 103 0x207676857285867560738763726360728732653282a072a0637087307630321063b8a8b782b6b3a586738073a853875380a2657282a0b370b3105310b071a051317063b8a8b782b6a2b5b1a586738073a853a3723172a072b052a1b071b0b2a072a063703270b31063b8b3a7a2b5b1a58673a0726072b052a1b0b2a072a0a3706370b310b071a051a1b071b0a2b5b1a53172a0726072b052b071a051a1b071b0b2a0a2b5b1a5b275a175a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b0a5ba7587535370
private theorem box30328_30_gram585_checked : box30328_30_gram585.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram581_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram585_run (by decide +kernel)

def box30328_30_gram581 : Tree 12 := .split 5 0xa1b0b2a06372a0513270 5 7 (-159934907026389) box30328_30_gram582 box30328_30_gram585
private theorem box30328_30_gram581_checked : box30328_30_gram581.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram577_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram581_run box30328_30_gram581_left_eq box30328_30_gram581_right_eq box30328_30_gram582_checked box30328_30_gram585_checked

def box30328_30_gram577 : Tree 12 := .split 32 0x72b571a5a1b0b2a0721072b5a0b571a5b0a5b052a051a1b0b2a0a051a1b0b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150 0 7 (63558453405296) box30328_30_gram578 box30328_30_gram581
private theorem box30328_30_gram577_checked : box30328_30_gram577.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram576_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram577_run box30328_30_gram577_left_eq box30328_30_gram577_right_eq box30328_30_gram578_checked box30328_30_gram581_checked

private def box30328_30_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram576_right.bind (run row30328Orientation.signs 8 0xa17272b571a5a152b251725071502150))).map Grid.toRows)
private def box30328_30_gram586_run0 : Option (Grid 12) := box30328_30_gram586_run0Rows.map Grid.ofRows
private theorem box30328_30_gram586_run0_eq : (box30328_30_gram576_right.bind (run row30328Orientation.signs 8 0xa17272b571a5a152b251725071502150)) = box30328_30_gram586_run0 := by decide +kernel

private theorem box30328_30_gram586_run : box30328_30_gram576_right.bind (run row30328Orientation.signs 8 0xa17272b571a5a152b251725071502150) = box30328_30_gram586_run0 :=
  box30328_30_gram586_run0_eq

private def box30328_30_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram586_run0 0 0 0 7 (63558453405296) false).map Grid.toRows)
private def box30328_30_gram586_left : Option (Grid 12) := box30328_30_gram586_leftRows.map Grid.ofRows
private theorem box30328_30_gram586_left_eq : splitChild? row30328Orientation.signs box30328_30_gram586_run0 0 0 0 7 (63558453405296) false = box30328_30_gram586_left := by decide +kernel

private def box30328_30_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram586_run0 0 0 0 7 (63558453405296) true).map Grid.toRows)
private def box30328_30_gram586_right : Option (Grid 12) := box30328_30_gram586_rightRows.map Grid.ofRows
private theorem box30328_30_gram586_right_eq : splitChild? row30328Orientation.signs box30328_30_gram586_run0 0 0 0 7 (63558453405296) true = box30328_30_gram586_right := by decide +kernel

private def box30328_30_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram586_left.bind (run row30328Orientation.signs 16 0xb0a5a051a1b0a0b5b052b2a0b0a5a051a1b0a0b5b052b2a0a0b5b0a5b052a051))).map Grid.toRows)
private def box30328_30_gram587_run0 : Option (Grid 12) := box30328_30_gram587_run0Rows.map Grid.ofRows
private theorem box30328_30_gram587_run0_eq : (box30328_30_gram586_left.bind (run row30328Orientation.signs 16 0xb0a5a051a1b0a0b5b052b2a0b0a5a051a1b0a0b5b052b2a0a0b5b0a5b052a051)) = box30328_30_gram587_run0 := by decide +kernel

private theorem box30328_30_gram587_run : box30328_30_gram586_left.bind (run row30328Orientation.signs 16 0xb0a5a051a1b0a0b5b052b2a0b0a5a051a1b0a0b5b052b2a0a0b5b0a5b052a051) = box30328_30_gram587_run0 :=
  box30328_30_gram587_run0_eq

private def box30328_30_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram587_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram587_left : Option (Grid 12) := box30328_30_gram587_leftRows.map Grid.ofRows
private theorem box30328_30_gram587_left_eq : splitChild? row30328Orientation.signs box30328_30_gram587_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram587_left := by decide +kernel

private def box30328_30_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram587_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram587_right : Option (Grid 12) := box30328_30_gram587_rightRows.map Grid.ofRows
private theorem box30328_30_gram587_right_eq : splitChild? row30328Orientation.signs box30328_30_gram587_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram587_right := by decide +kernel

private def box30328_30_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram587_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram588_run0 : Option (Grid 12) := box30328_30_gram588_run0Rows.map Grid.ofRows
private theorem box30328_30_gram588_run0_eq : (box30328_30_gram587_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram588_run0 := by decide +kernel

private theorem box30328_30_gram588_run : box30328_30_gram587_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram588_run0 :=
  box30328_30_gram588_run0_eq

def box30328_30_gram588 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram588_checked : box30328_30_gram588.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram587_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram588_run (by decide +kernel)

private def box30328_30_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram587_right.bind (run row30328Orientation.signs 32 0x82a063b8b3a782b6a2b5b1a58673a853a051a1b0a372a0726072b052b271b071a0516370327071207210a2b5b1a5b275a175217563726072327071207210a8b772b5b3a571a5ba7580738753a1b0b2a05370))).map Grid.toRows)
private def box30328_30_gram589_run0 : Option (Grid 12) := box30328_30_gram589_run0Rows.map Grid.ofRows
private theorem box30328_30_gram589_run0_eq : (box30328_30_gram587_right.bind (run row30328Orientation.signs 32 0x82a063b8b3a782b6a2b5b1a58673a853a051a1b0a372a0726072b052b271b071a0516370327071207210a2b5b1a5b275a175217563726072327071207210a8b772b5b3a571a5ba7580738753a1b0b2a05370)) = box30328_30_gram589_run0 := by decide +kernel

private def box30328_30_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram589_run0.bind (run row30328Orientation.signs 9 0x82a063b8b3a782b6a2b5b1a58673a853a051))).map Grid.toRows)
private def box30328_30_gram589_run32 : Option (Grid 12) := box30328_30_gram589_run32Rows.map Grid.ofRows
private theorem box30328_30_gram589_run32_eq : (box30328_30_gram589_run0.bind (run row30328Orientation.signs 9 0x82a063b8b3a782b6a2b5b1a58673a853a051)) = box30328_30_gram589_run32 := by decide +kernel

private theorem box30328_30_gram589_run : box30328_30_gram587_right.bind (run row30328Orientation.signs 41 0x82a063b8b3a782b6a2b5b1a58673a853a051a1b0a372a0726072b052b271b071a0516370327071207210a2b5b1a5b275a175217563726072327071207210a8b772b5b3a571a5ba7580738753a1b0b2a05370) = box30328_30_gram589_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x82a063b8b3a782b6a2b5b1a58673a853a051a1b0a372a0726072b052b271b071a0516370327071207210a2b5b1a5b275a175217563726072327071207210a8b772b5b3a571a5ba7580738753a1b0b2a05370 box30328_30_gram589_run0_eq (box30328_30_gram589_run32_eq)

private def box30328_30_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram589_run32 0 0 0 5 (203900459454022) false).map Grid.toRows)
private def box30328_30_gram589_left : Option (Grid 12) := box30328_30_gram589_leftRows.map Grid.ofRows
private theorem box30328_30_gram589_left_eq : splitChild? row30328Orientation.signs box30328_30_gram589_run32 0 0 0 5 (203900459454022) false = box30328_30_gram589_left := by decide +kernel

private def box30328_30_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram589_run32 0 0 0 5 (203900459454022) true).map Grid.toRows)
private def box30328_30_gram589_right : Option (Grid 12) := box30328_30_gram589_rightRows.map Grid.ofRows
private theorem box30328_30_gram589_right_eq : splitChild? row30328Orientation.signs box30328_30_gram589_run32 0 0 0 5 (203900459454022) true = box30328_30_gram589_right := by decide +kernel

private def box30328_30_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram589_left.bind (run row30328Orientation.signs 32 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172a072b052b071a05187b0a6b0a1b071b0b2a072a063703170531063b8b3a782b692a6a2b5b1a5867397a280a2a672a372a1723172a0726072b052b271b071a051a1b0637032707120b310721063b831b7b3a782b692a6a2b5b1a58673a8538253a672a172a07260727152b052b271b0717251a051a3706370537031702150b310))).map Grid.toRows)
private def box30328_30_gram590_run0 : Option (Grid 12) := box30328_30_gram590_run0Rows.map Grid.ofRows
private theorem box30328_30_gram590_run0_eq : (box30328_30_gram589_left.bind (run row30328Orientation.signs 32 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172a072b052b071a05187b0a6b0a1b071b0b2a072a063703170531063b8b3a782b692a6a2b5b1a5867397a280a2a672a372a1723172a0726072b052b271b071a051a1b0637032707120b310721063b831b7b3a782b692a6a2b5b1a58673a8538253a672a172a07260727152b052b271b0717251a051a3706370537031702150b310)) = box30328_30_gram590_run0 := by decide +kernel

private def box30328_30_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram590_run0.bind (run row30328Orientation.signs 32 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172a072b052b071a05187b0a6b0a1b071b0b2a072a063703170531063b8b3a782b692a6a2b5b1a5867397a280a2a672a372a1723172a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_30_gram590_run32 : Option (Grid 12) := box30328_30_gram590_run32Rows.map Grid.ofRows
private theorem box30328_30_gram590_run32_eq : (box30328_30_gram590_run0.bind (run row30328Orientation.signs 32 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172a072b052b071a05187b0a6b0a1b071b0b2a072a063703170531063b8b3a782b692a6a2b5b1a5867397a280a2a672a372a1723172a0726072b052b271b071a051)) = box30328_30_gram590_run32 := by decide +kernel

private def box30328_30_gram590_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram590_run32.bind (run row30328Orientation.signs 20 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172))).map Grid.toRows)
private def box30328_30_gram590_run64 : Option (Grid 12) := box30328_30_gram590_run64Rows.map Grid.ofRows
private theorem box30328_30_gram590_run64_eq : (box30328_30_gram590_run32.bind (run row30328Orientation.signs 20 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172)) = box30328_30_gram590_run64 := by decide +kernel

private theorem box30328_30_gram590_run : box30328_30_gram589_left.bind (run row30328Orientation.signs 84 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172a072b052b071a05187b0a6b0a1b071b0b2a072a063703170531063b8b3a782b692a6a2b5b1a5867397a280a2a672a372a1723172a0726072b052b271b071a051a1b0637032707120b310721063b831b7b3a782b692a6a2b5b1a58673a8538253a672a172a07260727152b052b271b0717251a051a3706370537031702150b310) = box30328_30_gram590_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172a072b052b071a05187b0a6b0a1b071b0b2a072a063703170531063b8b3a782b692a6a2b5b1a5867397a280a2a672a372a1723172a0726072b052b271b071a051a1b0637032707120b310721063b831b7b3a782b692a6a2b5b1a58673a8538253a672a172a07260727152b052b271b0717251a051a3706370537031702150b310 box30328_30_gram590_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172a072b052b071a05187b0a6b0a1b071b0b2a072a063703170531063b8b3a782b692a6a2b5b1a5867397a280a2a672a372a1723172a0726072b052b271b071a051 box30328_30_gram590_run32_eq (box30328_30_gram590_run64_eq))

def box30328_30_gram590 : Tree 12 := .close 84 0x91849872917281728732927187b071b072a08730321082b692a681948673825397a280a2a6729172a072b052b071a05187b0a6b0a1b071b0b2a072a063703170531063b8b3a782b692a6a2b5b1a5867397a280a2a672a372a1723172a0726072b052b271b071a051a1b0637032707120b310721063b831b7b3a782b692a6a2b5b1a58673a8538253a672a172a07260727152b052b271b0717251a051a3706370537031702150b310
private theorem box30328_30_gram590_checked : box30328_30_gram590.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram589_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram590_run (by decide +kernel)

private def box30328_30_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram589_right.bind (run row30328Orientation.signs 32 0x9184987291728172873292718730321082b686738073825397a280a27251637032703170312063b8a8b781b7b3a782b692a6a2b5b27586738753a672a37260727152725153703270725071502150))).map Grid.toRows)
private def box30328_30_gram591_run0 : Option (Grid 12) := box30328_30_gram591_run0Rows.map Grid.ofRows
private theorem box30328_30_gram591_run0_eq : (box30328_30_gram589_right.bind (run row30328Orientation.signs 32 0x9184987291728172873292718730321082b686738073825397a280a27251637032703170312063b8a8b781b7b3a782b692a6a2b5b27586738753a672a37260727152725153703270725071502150)) = box30328_30_gram591_run0 := by decide +kernel

private def box30328_30_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram591_run0.bind (run row30328Orientation.signs 7 0x9184987291728172873292718730))).map Grid.toRows)
private def box30328_30_gram591_run32 : Option (Grid 12) := box30328_30_gram591_run32Rows.map Grid.ofRows
private theorem box30328_30_gram591_run32_eq : (box30328_30_gram591_run0.bind (run row30328Orientation.signs 7 0x9184987291728172873292718730)) = box30328_30_gram591_run32 := by decide +kernel

private theorem box30328_30_gram591_run : box30328_30_gram589_right.bind (run row30328Orientation.signs 39 0x9184987291728172873292718730321082b686738073825397a280a27251637032703170312063b8a8b781b7b3a782b692a6a2b5b27586738753a672a37260727152725153703270725071502150) = box30328_30_gram591_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x9184987291728172873292718730321082b686738073825397a280a27251637032703170312063b8a8b781b7b3a782b692a6a2b5b27586738753a672a37260727152725153703270725071502150 box30328_30_gram591_run0_eq (box30328_30_gram591_run32_eq)

def box30328_30_gram591 : Tree 12 := .close 39 0x9184987291728172873292718730321082b686738073825397a280a27251637032703170312063b8a8b781b7b3a782b692a6a2b5b27586738753a672a37260727152725153703270725071502150
private theorem box30328_30_gram591_checked : box30328_30_gram591.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram589_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram591_run (by decide +kernel)

def box30328_30_gram589 : Tree 12 := .split 41 0x82a063b8b3a782b6a2b5b1a58673a853a051a1b0a372a0726072b052b271b071a0516370327071207210a2b5b1a5b275a175217563726072327071207210a8b772b5b3a571a5ba7580738753a1b0b2a05370 0 5 (203900459454022) box30328_30_gram590 box30328_30_gram591
private theorem box30328_30_gram589_checked : box30328_30_gram589.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram587_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram589_run box30328_30_gram589_left_eq box30328_30_gram589_right_eq box30328_30_gram590_checked box30328_30_gram591_checked

def box30328_30_gram587 : Tree 12 := .split 16 0xb0a5a051a1b0a0b5b052b2a0b0a5a051a1b0a0b5b052b2a0a0b5b0a5b052a051 5 7 (-159934907026389) box30328_30_gram588 box30328_30_gram589
private theorem box30328_30_gram587_checked : box30328_30_gram587.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram586_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram587_run box30328_30_gram587_left_eq box30328_30_gram587_right_eq box30328_30_gram588_checked box30328_30_gram589_checked

private def box30328_30_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram586_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram592_run0 : Option (Grid 12) := box30328_30_gram592_run0Rows.map Grid.ofRows
private theorem box30328_30_gram592_run0_eq : (box30328_30_gram586_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram592_run0 := by decide +kernel

private theorem box30328_30_gram592_run : box30328_30_gram586_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram592_run0 :=
  box30328_30_gram592_run0_eq

def box30328_30_gram592 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram592_checked : box30328_30_gram592.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram586_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram592_run (by decide +kernel)

def box30328_30_gram586 : Tree 12 := .split 8 0xa17272b571a5a152b251725071502150 0 7 (63558453405296) box30328_30_gram587 box30328_30_gram592
private theorem box30328_30_gram586_checked : box30328_30_gram586.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram576_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram586_run box30328_30_gram586_left_eq box30328_30_gram586_right_eq box30328_30_gram587_checked box30328_30_gram592_checked

def box30328_30_gram576 : Tree 12 := .split 1 0xba75 0 5 (198286779212073) box30328_30_gram577 box30328_30_gram586
theorem box30328_30_gram576_checked : box30328_30_gram576.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram575_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram576_run box30328_30_gram576_left_eq box30328_30_gram576_right_eq box30328_30_gram577_checked box30328_30_gram586_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
