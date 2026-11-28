module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram389_run : box36647_15_gram373_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram373_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram373_right

private def box36647_15_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram373_right 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram389_left : Option (Grid 11) := box36647_15_gram389_leftRows.map Grid.ofRows
private theorem box36647_15_gram389_left_eq : splitChild? row36647Orientation.signs box36647_15_gram373_right 0 0 4 6 (-188816934543098) false = box36647_15_gram389_left := by decide +kernel

private def box36647_15_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram373_right 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram389_right : Option (Grid 11) := box36647_15_gram389_rightRows.map Grid.ofRows
private theorem box36647_15_gram389_right_eq : splitChild? row36647Orientation.signs box36647_15_gram373_right 0 0 4 6 (-188816934543098) true = box36647_15_gram389_right := by decide +kernel

private def box36647_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram389_left.bind (run row36647Orientation.signs 8 0x215421a6618481a9a964915442a6a496a465986495648654))).map Grid.toRows)
private def box36647_15_gram390_run0 : Option (Grid 11) := box36647_15_gram390_run0Rows.map Grid.ofRows
private theorem box36647_15_gram390_run0_eq : (box36647_15_gram389_left.bind (run row36647Orientation.signs 8 0x215421a6618481a9a964915442a6a496a465986495648654)) = box36647_15_gram390_run0 := by decide +kernel

private def box36647_15_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram390_run0.bind (run row36647Orientation.signs 4 0x215421a6618481a9))).map Grid.toRows)
private def box36647_15_gram390_run8 : Option (Grid 11) := box36647_15_gram390_run8Rows.map Grid.ofRows
private theorem box36647_15_gram390_run8_eq : (box36647_15_gram390_run0.bind (run row36647Orientation.signs 4 0x215421a6618481a9)) = box36647_15_gram390_run8 := by decide +kernel

private theorem box36647_15_gram390_run : box36647_15_gram389_left.bind (run row36647Orientation.signs 12 0x215421a6618481a9a964915442a6a496a465986495648654) = box36647_15_gram390_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x215421a6618481a9a964915442a6a496a465986495648654 box36647_15_gram390_run0_eq (box36647_15_gram390_run8_eq)

private def box36647_15_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram390_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram390_left : Option (Grid 11) := box36647_15_gram390_leftRows.map Grid.ofRows
private theorem box36647_15_gram390_left_eq : splitChild? row36647Orientation.signs box36647_15_gram390_run8 0 0 5 6 (90587810997658) false = box36647_15_gram390_left := by decide +kernel

private def box36647_15_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram390_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram390_right : Option (Grid 11) := box36647_15_gram390_rightRows.map Grid.ofRows
private theorem box36647_15_gram390_right_eq : splitChild? row36647Orientation.signs box36647_15_gram390_run8 0 0 5 6 (90587810997658) true = box36647_15_gram390_right := by decide +kernel

private def box36647_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram390_left.bind (run row36647Orientation.signs 3 0xa26595646152))).map Grid.toRows)
private def box36647_15_gram391_run0 : Option (Grid 11) := box36647_15_gram391_run0Rows.map Grid.ofRows
private theorem box36647_15_gram391_run0_eq : (box36647_15_gram390_left.bind (run row36647Orientation.signs 3 0xa26595646152)) = box36647_15_gram391_run0 := by decide +kernel

private theorem box36647_15_gram391_run : box36647_15_gram390_left.bind (run row36647Orientation.signs 3 0xa26595646152) = box36647_15_gram391_run0 :=
  box36647_15_gram391_run0_eq

private def box36647_15_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram391_run0 0 0 4 5 (96727131219248) false).map Grid.toRows)
private def box36647_15_gram391_left : Option (Grid 11) := box36647_15_gram391_leftRows.map Grid.ofRows
private theorem box36647_15_gram391_left_eq : splitChild? row36647Orientation.signs box36647_15_gram391_run0 0 0 4 5 (96727131219248) false = box36647_15_gram391_left := by decide +kernel

private def box36647_15_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram391_run0 0 0 4 5 (96727131219248) true).map Grid.toRows)
private def box36647_15_gram391_right : Option (Grid 11) := box36647_15_gram391_rightRows.map Grid.ofRows
private theorem box36647_15_gram391_right_eq : splitChild? row36647Orientation.signs box36647_15_gram391_run0 0 0 4 5 (96727131219248) true = box36647_15_gram391_right := by decide +kernel

private def box36647_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram391_left.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a96176514051502142a674957195a465a16521659564865482549154815461544251))).map Grid.toRows)
private def box36647_15_gram392_run0 : Option (Grid 11) := box36647_15_gram392_run0Rows.map Grid.ofRows
private theorem box36647_15_gram392_run0_eq : (box36647_15_gram391_left.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a96176514051502142a674957195a465a16521659564865482549154815461544251)) = box36647_15_gram392_run0 := by decide +kernel

private def box36647_15_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_run0.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a96176514051502142a674957195a465a165))).map Grid.toRows)
private def box36647_15_gram392_run8 : Option (Grid 11) := box36647_15_gram392_run8Rows.map Grid.ofRows
private theorem box36647_15_gram392_run8_eq : (box36647_15_gram392_run0.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a96176514051502142a674957195a465a165)) = box36647_15_gram392_run8 := by decide +kernel

private def box36647_15_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_run8.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a961))).map Grid.toRows)
private def box36647_15_gram392_run16 : Option (Grid 11) := box36647_15_gram392_run16Rows.map Grid.ofRows
private theorem box36647_15_gram392_run16_eq : (box36647_15_gram392_run8.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a961)) = box36647_15_gram392_run16 := by decide +kernel

private def box36647_15_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_run16.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a4))).map Grid.toRows)
private def box36647_15_gram392_run24 : Option (Grid 11) := box36647_15_gram392_run24Rows.map Grid.ofRows
private theorem box36647_15_gram392_run24_eq : (box36647_15_gram392_run16.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a4)) = box36647_15_gram392_run24 := by decide +kernel

private def box36647_15_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_run24.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9))).map Grid.toRows)
private def box36647_15_gram392_run32 : Option (Grid 11) := box36647_15_gram392_run32Rows.map Grid.ofRows
private theorem box36647_15_gram392_run32_eq : (box36647_15_gram392_run24.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9)) = box36647_15_gram392_run32 := by decide +kernel

private def box36647_15_gram392_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_run32.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a3617061312074967165637276913270716570838742769170617165))).map Grid.toRows)
private def box36647_15_gram392_run40 : Option (Grid 11) := box36647_15_gram392_run40Rows.map Grid.ofRows
private theorem box36647_15_gram392_run40_eq : (box36647_15_gram392_run32.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a3617061312074967165637276913270716570838742769170617165)) = box36647_15_gram392_run40 := by decide +kernel

private def box36647_15_gram392_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_run40.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a36170613120749671656372))).map Grid.toRows)
private def box36647_15_gram392_run48 : Option (Grid 11) := box36647_15_gram392_run48Rows.map Grid.ofRows
private theorem box36647_15_gram392_run48_eq : (box36647_15_gram392_run40.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a36170613120749671656372)) = box36647_15_gram392_run48 := by decide +kernel

private def box36647_15_gram392_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_run48.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a871657083))).map Grid.toRows)
private def box36647_15_gram392_run56 : Option (Grid 11) := box36647_15_gram392_run56Rows.map Grid.ofRows
private theorem box36647_15_gram392_run56_eq : (box36647_15_gram392_run48.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a871657083)) = box36647_15_gram392_run56 := by decide +kernel

private def box36647_15_gram392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_run56.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342))).map Grid.toRows)
private def box36647_15_gram392_run64 : Option (Grid 11) := box36647_15_gram392_run64Rows.map Grid.ofRows
private theorem box36647_15_gram392_run64_eq : (box36647_15_gram392_run56.bind (run row36647Orientation.signs 8 0x93a8a342324043a8a342324043a8a342)) = box36647_15_gram392_run64 := by decide +kernel

private theorem box36647_15_gram392_run : box36647_15_gram391_left.bind (run row36647Orientation.signs 72 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a96176514051502142a674957195a465a16521659564865482549154815461544251) = box36647_15_gram392_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a96176514051502142a674957195a465a16521659564865482549154815461544251 box36647_15_gram392_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a96176514051502142a674957195a465a165 box36647_15_gram392_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a961 box36647_15_gram392_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a4 box36647_15_gram392_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9 box36647_15_gram392_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a3617061312074967165637276913270716570838742769170617165 box36647_15_gram392_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a36170613120749671656372 box36647_15_gram392_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a871657083 box36647_15_gram392_run56_eq (box36647_15_gram392_run64_eq))))))))

private def box36647_15_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram392_run64 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram392_left : Option (Grid 11) := box36647_15_gram392_leftRows.map Grid.ofRows
private theorem box36647_15_gram392_left_eq : splitChild? row36647Orientation.signs box36647_15_gram392_run64 0 0 4 6 (-194956254764688) false = box36647_15_gram392_left := by decide +kernel

private def box36647_15_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram392_run64 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram392_right : Option (Grid 11) := box36647_15_gram392_rightRows.map Grid.ofRows
private theorem box36647_15_gram392_right_eq : splitChild? row36647Orientation.signs box36647_15_gram392_run64 0 0 4 6 (-194956254764688) true = box36647_15_gram392_right := by decide +kernel

private def box36647_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_left.bind (run row36647Orientation.signs 8 0x824343824372321082a9319782a642a692767495a465716521659864956486546154937276913120))).map Grid.toRows)
private def box36647_15_gram393_run0 : Option (Grid 11) := box36647_15_gram393_run0Rows.map Grid.ofRows
private theorem box36647_15_gram393_run0_eq : (box36647_15_gram392_left.bind (run row36647Orientation.signs 8 0x824343824372321082a9319782a642a692767495a465716521659864956486546154937276913120)) = box36647_15_gram393_run0 := by decide +kernel

private def box36647_15_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram393_run0.bind (run row36647Orientation.signs 8 0x824343824372321082a9319782a642a692767495a4657165))).map Grid.toRows)
private def box36647_15_gram393_run8 : Option (Grid 11) := box36647_15_gram393_run8Rows.map Grid.ofRows
private theorem box36647_15_gram393_run8_eq : (box36647_15_gram393_run0.bind (run row36647Orientation.signs 8 0x824343824372321082a9319782a642a692767495a4657165)) = box36647_15_gram393_run8 := by decide +kernel

private def box36647_15_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram393_run8.bind (run row36647Orientation.signs 4 0x8243438243723210))).map Grid.toRows)
private def box36647_15_gram393_run16 : Option (Grid 11) := box36647_15_gram393_run16Rows.map Grid.ofRows
private theorem box36647_15_gram393_run16_eq : (box36647_15_gram393_run8.bind (run row36647Orientation.signs 4 0x8243438243723210)) = box36647_15_gram393_run16 := by decide +kernel

private theorem box36647_15_gram393_run : box36647_15_gram392_left.bind (run row36647Orientation.signs 20 0x824343824372321082a9319782a642a692767495a465716521659864956486546154937276913120) = box36647_15_gram393_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x824343824372321082a9319782a642a692767495a465716521659864956486546154937276913120 box36647_15_gram393_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x824343824372321082a9319782a642a692767495a4657165 box36647_15_gram393_run8_eq (box36647_15_gram393_run16_eq))

def box36647_15_gram393 : Tree 11 := .close 20 0x824343824372321082a9319782a642a692767495a465716521659864956486546154937276913120
private theorem box36647_15_gram393_checked : box36647_15_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram392_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram393_run (by decide +kernel)

private def box36647_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram392_right.bind (run row36647Orientation.signs 8 0x5432321043a85397319742a6a4657165956461549372))).map Grid.toRows)
private def box36647_15_gram394_run0 : Option (Grid 11) := box36647_15_gram394_run0Rows.map Grid.ofRows
private theorem box36647_15_gram394_run0_eq : (box36647_15_gram392_right.bind (run row36647Orientation.signs 8 0x5432321043a85397319742a6a4657165956461549372)) = box36647_15_gram394_run0 := by decide +kernel

private def box36647_15_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram394_run0.bind (run row36647Orientation.signs 3 0x5432321043a8))).map Grid.toRows)
private def box36647_15_gram394_run8 : Option (Grid 11) := box36647_15_gram394_run8Rows.map Grid.ofRows
private theorem box36647_15_gram394_run8_eq : (box36647_15_gram394_run0.bind (run row36647Orientation.signs 3 0x5432321043a8)) = box36647_15_gram394_run8 := by decide +kernel

private theorem box36647_15_gram394_run : box36647_15_gram392_right.bind (run row36647Orientation.signs 11 0x5432321043a85397319742a6a4657165956461549372) = box36647_15_gram394_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x5432321043a85397319742a6a4657165956461549372 box36647_15_gram394_run0_eq (box36647_15_gram394_run8_eq)

def box36647_15_gram394 : Tree 11 := .close 11 0x5432321043a85397319742a6a4657165956461549372
private theorem box36647_15_gram394_checked : box36647_15_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram392_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram394_run (by decide +kernel)

def box36647_15_gram392 : Tree 11 := .split 72 0x93a8a342324043a8a342324043a8a342327043a8a3427061327043a87165708387427691a361706131207496716563727691327071657083874276917061716574927691927671657691804182a981a9716598647691a961405172a5a76586a492549154715460525042a7917691a96176514051502142a674957195a465a16521659564865482549154815461544251 4 6 (-194956254764688) box36647_15_gram393 box36647_15_gram394
private theorem box36647_15_gram392_checked : box36647_15_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram391_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram392_run box36647_15_gram392_left_eq box36647_15_gram392_right_eq box36647_15_gram393_checked box36647_15_gram394_checked

private def box36647_15_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram391_right.bind (run row36647Orientation.signs 8 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a7917691a96176514051502142a674957195a4657465a16521659564915461544251))).map Grid.toRows)
private def box36647_15_gram395_run0 : Option (Grid 11) := box36647_15_gram395_run0Rows.map Grid.ofRows
private theorem box36647_15_gram395_run0_eq : (box36647_15_gram391_right.bind (run row36647Orientation.signs 8 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a7917691a96176514051502142a674957195a4657465a16521659564915461544251)) = box36647_15_gram395_run0 := by decide +kernel

private def box36647_15_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram395_run0.bind (run row36647Orientation.signs 8 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a7917691a96176514051502142a674957195))).map Grid.toRows)
private def box36647_15_gram395_run8 : Option (Grid 11) := box36647_15_gram395_run8Rows.map Grid.ofRows
private theorem box36647_15_gram395_run8_eq : (box36647_15_gram395_run0.bind (run row36647Orientation.signs 8 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a7917691a96176514051502142a674957195)) = box36647_15_gram395_run8 := by decide +kernel

private def box36647_15_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram395_run8.bind (run row36647Orientation.signs 8 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a791))).map Grid.toRows)
private def box36647_15_gram395_run16 : Option (Grid 11) := box36647_15_gram395_run16Rows.map Grid.ofRows
private theorem box36647_15_gram395_run16_eq : (box36647_15_gram395_run8.bind (run row36647Orientation.signs 8 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a791)) = box36647_15_gram395_run16 := by decide +kernel

private def box36647_15_gram395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram395_run16.bind (run row36647Orientation.signs 8 0x63727691327071657691706171657691716576917165769171657042769171657691))).map Grid.toRows)
private def box36647_15_gram395_run24 : Option (Grid 11) := box36647_15_gram395_run24Rows.map Grid.ofRows
private theorem box36647_15_gram395_run24_eq : (box36647_15_gram395_run16.bind (run row36647Orientation.signs 8 0x63727691327071657691706171657691716576917165769171657042769171657691)) = box36647_15_gram395_run24 := by decide +kernel

private def box36647_15_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram395_run24.bind (run row36647Orientation.signs 8 0x637276913270716576917061716576917165))).map Grid.toRows)
private def box36647_15_gram395_run32 : Option (Grid 11) := box36647_15_gram395_run32Rows.map Grid.ofRows
private theorem box36647_15_gram395_run32_eq : (box36647_15_gram395_run24.bind (run row36647Orientation.signs 8 0x637276913270716576917061716576917165)) = box36647_15_gram395_run32 := by decide +kernel

private def box36647_15_gram395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram395_run32.bind (run row36647Orientation.signs 1 0x6372))).map Grid.toRows)
private def box36647_15_gram395_run40 : Option (Grid 11) := box36647_15_gram395_run40Rows.map Grid.ofRows
private theorem box36647_15_gram395_run40_eq : (box36647_15_gram395_run32.bind (run row36647Orientation.signs 1 0x6372)) = box36647_15_gram395_run40 := by decide +kernel

private theorem box36647_15_gram395_run : box36647_15_gram391_right.bind (run row36647Orientation.signs 41 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a7917691a96176514051502142a674957195a4657465a16521659564915461544251) = box36647_15_gram395_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a7917691a96176514051502142a674957195a4657465a16521659564915461544251 box36647_15_gram395_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a7917691a96176514051502142a674957195 box36647_15_gram395_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a791 box36647_15_gram395_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x63727691327071657691706171657691716576917165769171657042769171657691 box36647_15_gram395_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x637276913270716576917061716576917165 box36647_15_gram395_run32_eq (box36647_15_gram395_run40_eq)))))

private def box36647_15_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram395_run40 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram395_left : Option (Grid 11) := box36647_15_gram395_leftRows.map Grid.ofRows
private theorem box36647_15_gram395_left_eq : splitChild? row36647Orientation.signs box36647_15_gram395_run40 0 0 4 6 (-194956254764688) false = box36647_15_gram395_left := by decide +kernel

private def box36647_15_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram395_run40 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram395_right : Option (Grid 11) := box36647_15_gram395_rightRows.map Grid.ofRows
private theorem box36647_15_gram395_right_eq : splitChild? row36647Orientation.signs box36647_15_gram395_run40 0 0 4 6 (-194956254764688) true = box36647_15_gram395_right := by decide +kernel

private def box36647_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram395_left.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a6927691548742a34250424051502143a842a6a46521659864956486546154a3613120))).map Grid.toRows)
private def box36647_15_gram396_run0 : Option (Grid 11) := box36647_15_gram396_run0Rows.map Grid.ofRows
private theorem box36647_15_gram396_run0_eq : (box36647_15_gram395_left.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a6927691548742a34250424051502143a842a6a46521659864956486546154a3613120)) = box36647_15_gram396_run0 := by decide +kernel

private def box36647_15_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram396_run0.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a6927691548742a34250424051502143a842a6))).map Grid.toRows)
private def box36647_15_gram396_run8 : Option (Grid 11) := box36647_15_gram396_run8Rows.map Grid.ofRows
private theorem box36647_15_gram396_run8_eq : (box36647_15_gram396_run0.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a6927691548742a34250424051502143a842a6)) = box36647_15_gram396_run8 := by decide +kernel

private def box36647_15_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram396_run8.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a69276))).map Grid.toRows)
private def box36647_15_gram396_run16 : Option (Grid 11) := box36647_15_gram396_run16Rows.map Grid.ofRows
private theorem box36647_15_gram396_run16_eq : (box36647_15_gram396_run8.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a69276)) = box36647_15_gram396_run16 := by decide +kernel

private def box36647_15_gram396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram396_run16.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691))).map Grid.toRows)
private def box36647_15_gram396_run24 : Option (Grid 11) := box36647_15_gram396_run24Rows.map Grid.ofRows
private theorem box36647_15_gram396_run24_eq : (box36647_15_gram396_run16.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691)) = box36647_15_gram396_run24 := by decide +kernel

private def box36647_15_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram396_run24.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a9))).map Grid.toRows)
private def box36647_15_gram396_run32 : Option (Grid 11) := box36647_15_gram396_run32Rows.map Grid.ofRows
private theorem box36647_15_gram396_run32_eq : (box36647_15_gram396_run24.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382637243728742873276913240312086a9)) = box36647_15_gram396_run32 := by decide +kernel

private def box36647_15_gram396_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram396_run32.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382))).map Grid.toRows)
private def box36647_15_gram396_run40 : Option (Grid 11) := box36647_15_gram396_run40Rows.map Grid.ofRows
private theorem box36647_15_gram396_run40_eq : (box36647_15_gram396_run32.bind (run row36647Orientation.signs 8 0x31203210328782a631767165638482734382)) = box36647_15_gram396_run40 := by decide +kernel

private def box36647_15_gram396_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram396_run40.bind (run row36647Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36647_15_gram396_run48 : Option (Grid 11) := box36647_15_gram396_run48Rows.map Grid.ofRows
private theorem box36647_15_gram396_run48_eq : (box36647_15_gram396_run40.bind (run row36647Orientation.signs 1 0x3120)) = box36647_15_gram396_run48 := by decide +kernel

private theorem box36647_15_gram396_run : box36647_15_gram395_left.bind (run row36647Orientation.signs 49 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a6927691548742a34250424051502143a842a6a46521659864956486546154a3613120) = box36647_15_gram396_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a6927691548742a34250424051502143a842a6a46521659864956486546154a3613120 box36647_15_gram396_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a6927691548742a34250424051502143a842a6 box36647_15_gram396_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a69276 box36647_15_gram396_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691 box36647_15_gram396_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x31203210328782a631767165638482734382637243728742873276913240312086a9 box36647_15_gram396_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x31203210328782a631767165638482734382 box36647_15_gram396_run40_eq (box36647_15_gram396_run48_eq))))))

def box36647_15_gram396 : Tree 11 := .close 49 0x31203210328782a631767165638482734382637243728742873276913240312086a982a982a6749692767165986443827691a9614051324086a982a943a882a6927691548742a34250424051502143a842a6a46521659864956486546154a3613120
private theorem box36647_15_gram396_checked : box36647_15_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram395_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram396_run (by decide +kernel)

private def box36647_15_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram395_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a05287427042504240518041502182a981a942a67495a4652165986495646154))).map Grid.toRows)
private def box36647_15_gram397_run0 : Option (Grid 11) := box36647_15_gram397_run0Rows.map Grid.ofRows
private theorem box36647_15_gram397_run0_eq : (box36647_15_gram395_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a05287427042504240518041502182a981a942a67495a4652165986495646154)) = box36647_15_gram397_run0 := by decide +kernel

private def box36647_15_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram397_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a05287427042504240518041502182a9))).map Grid.toRows)
private def box36647_15_gram397_run8 : Option (Grid 11) := box36647_15_gram397_run8Rows.map Grid.ofRows
private theorem box36647_15_gram397_run8_eq : (box36647_15_gram397_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a05287427042504240518041502182a9)) = box36647_15_gram397_run8 := by decide +kernel

private def box36647_15_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram397_run8.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_15_gram397_run16 : Option (Grid 11) := box36647_15_gram397_run16Rows.map Grid.ofRows
private theorem box36647_15_gram397_run16_eq : (box36647_15_gram397_run8.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_15_gram397_run16 := by decide +kernel

private theorem box36647_15_gram397_run : box36647_15_gram395_right.bind (run row36647Orientation.signs 19 0x40a8a0848073a05287427042504240518041502182a981a942a67495a4652165986495646154) = box36647_15_gram397_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a8a0848073a05287427042504240518041502182a981a942a67495a4652165986495646154 box36647_15_gram397_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a0848073a05287427042504240518041502182a9 box36647_15_gram397_run8_eq (box36647_15_gram397_run16_eq))

def box36647_15_gram397 : Tree 11 := .close 19 0x40a8a0848073a05287427042504240518041502182a981a942a67495a4652165986495646154
private theorem box36647_15_gram397_checked : box36647_15_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram395_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram397_run (by decide +kernel)

def box36647_15_gram395 : Tree 11 := .split 41 0x6372769132707165769170617165769171657691716576917165704276917165769172a5a76592549154715460525042a7917691a96176514051502142a674957195a4657465a16521659564915461544251 4 6 (-194956254764688) box36647_15_gram396 box36647_15_gram397
private theorem box36647_15_gram395_checked : box36647_15_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram391_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram395_run box36647_15_gram395_left_eq box36647_15_gram395_right_eq box36647_15_gram396_checked box36647_15_gram397_checked

def box36647_15_gram391 : Tree 11 := .split 3 0xa26595646152 4 5 (96727131219248) box36647_15_gram392 box36647_15_gram395
private theorem box36647_15_gram391_checked : box36647_15_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram390_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram391_run box36647_15_gram391_left_eq box36647_15_gram391_right_eq box36647_15_gram392_checked box36647_15_gram395_checked

private def box36647_15_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram390_right.bind (run row36647Orientation.signs 8 0x618481a9a96142a67465a2657165618486546152))).map Grid.toRows)
private def box36647_15_gram398_run0 : Option (Grid 11) := box36647_15_gram398_run0Rows.map Grid.ofRows
private theorem box36647_15_gram398_run0_eq : (box36647_15_gram390_right.bind (run row36647Orientation.signs 8 0x618481a9a96142a67465a2657165618486546152)) = box36647_15_gram398_run0 := by decide +kernel

private def box36647_15_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram398_run0.bind (run row36647Orientation.signs 2 0x618481a9))).map Grid.toRows)
private def box36647_15_gram398_run8 : Option (Grid 11) := box36647_15_gram398_run8Rows.map Grid.ofRows
private theorem box36647_15_gram398_run8_eq : (box36647_15_gram398_run0.bind (run row36647Orientation.signs 2 0x618481a9)) = box36647_15_gram398_run8 := by decide +kernel

private theorem box36647_15_gram398_run : box36647_15_gram390_right.bind (run row36647Orientation.signs 10 0x618481a9a96142a67465a2657165618486546152) = box36647_15_gram398_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x618481a9a96142a67465a2657165618486546152 box36647_15_gram398_run0_eq (box36647_15_gram398_run8_eq)

private def box36647_15_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram398_run8 0 0 4 5 (96727131219248) false).map Grid.toRows)
private def box36647_15_gram398_left : Option (Grid 11) := box36647_15_gram398_leftRows.map Grid.ofRows
private theorem box36647_15_gram398_left_eq : splitChild? row36647Orientation.signs box36647_15_gram398_run8 0 0 4 5 (96727131219248) false = box36647_15_gram398_left := by decide +kernel

private def box36647_15_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram398_run8 0 0 4 5 (96727131219248) true).map Grid.toRows)
private def box36647_15_gram398_right : Option (Grid 11) := box36647_15_gram398_rightRows.map Grid.ofRows
private theorem box36647_15_gram398_right_eq : splitChild? row36647Orientation.signs box36647_15_gram398_run8 0 0 4 5 (96727131219248) true = box36647_15_gram398_right := by decide +kernel

private def box36647_15_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram398_left.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a96140517195769492549154605250424051502142a6a465a16521659564825461544251))).map Grid.toRows)
private def box36647_15_gram399_run0 : Option (Grid 11) := box36647_15_gram399_run0Rows.map Grid.ofRows
private theorem box36647_15_gram399_run0_eq : (box36647_15_gram398_left.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a96140517195769492549154605250424051502142a6a465a16521659564825461544251)) = box36647_15_gram399_run0 := by decide +kernel

private def box36647_15_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run0.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a961405171957694925491546052504240515021))).map Grid.toRows)
private def box36647_15_gram399_run8 : Option (Grid 11) := box36647_15_gram399_run8Rows.map Grid.ofRows
private theorem box36647_15_gram399_run8_eq : (box36647_15_gram399_run0.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a961405171957694925491546052504240515021)) = box36647_15_gram399_run8 := by decide +kernel

private def box36647_15_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run8.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a9614051))).map Grid.toRows)
private def box36647_15_gram399_run16 : Option (Grid 11) := box36647_15_gram399_run16Rows.map Grid.ofRows
private theorem box36647_15_gram399_run16_eq : (box36647_15_gram399_run8.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a9614051)) = box36647_15_gram399_run16 := by decide +kernel

private def box36647_15_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run16.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a998647154))).map Grid.toRows)
private def box36647_15_gram399_run24 : Option (Grid 11) := box36647_15_gram399_run24Rows.map Grid.ofRows
private theorem box36647_15_gram399_run24_eq : (box36647_15_gram399_run16.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a998647154)) = box36647_15_gram399_run24 := by decide +kernel

private def box36647_15_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run24.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9))).map Grid.toRows)
private def box36647_15_gram399_run32 : Option (Grid 11) := box36647_15_gram399_run32Rows.map Grid.ofRows
private theorem box36647_15_gram399_run32_eq : (box36647_15_gram399_run24.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9)) = box36647_15_gram399_run32 := by decide +kernel

private def box36647_15_gram399_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run32.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a765))).map Grid.toRows)
private def box36647_15_gram399_run40 : Option (Grid 11) := box36647_15_gram399_run40Rows.map Grid.ofRows
private theorem box36647_15_gram399_run40_eq : (box36647_15_gram399_run32.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a765)) = box36647_15_gram399_run40 := by decide +kernel

private def box36647_15_gram399_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run40.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a361))).map Grid.toRows)
private def box36647_15_gram399_run48 : Option (Grid 11) := box36647_15_gram399_run48Rows.map Grid.ofRows
private theorem box36647_15_gram399_run48_eq : (box36647_15_gram399_run40.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a361)) = box36647_15_gram399_run48 := by decide +kernel

private def box36647_15_gram399_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run48.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382))).map Grid.toRows)
private def box36647_15_gram399_run56 : Option (Grid 11) := box36647_15_gram399_run56Rows.map Grid.ofRows
private theorem box36647_15_gram399_run56_eq : (box36647_15_gram399_run48.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382)) = box36647_15_gram399_run56 := by decide +kernel

private def box36647_15_gram399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run56.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8))).map Grid.toRows)
private def box36647_15_gram399_run64 : Option (Grid 11) := box36647_15_gram399_run64Rows.map Grid.ofRows
private theorem box36647_15_gram399_run64_eq : (box36647_15_gram399_run56.bind (run row36647Orientation.signs 8 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8)) = box36647_15_gram399_run64 := by decide +kernel

private def box36647_15_gram399_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run64.bind (run row36647Orientation.signs 8 0x317663a57694a384328471548273748263724372534287323210))).map Grid.toRows)
private def box36647_15_gram399_run72 : Option (Grid 11) := box36647_15_gram399_run72Rows.map Grid.ofRows
private theorem box36647_15_gram399_run72_eq : (box36647_15_gram399_run64.bind (run row36647Orientation.signs 8 0x317663a57694a384328471548273748263724372534287323210)) = box36647_15_gram399_run72 := by decide +kernel

private def box36647_15_gram399_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_run72.bind (run row36647Orientation.signs 5 0x317663a57694a3843284))).map Grid.toRows)
private def box36647_15_gram399_run80 : Option (Grid 11) := box36647_15_gram399_run80Rows.map Grid.ofRows
private theorem box36647_15_gram399_run80_eq : (box36647_15_gram399_run72.bind (run row36647Orientation.signs 5 0x317663a57694a3843284)) = box36647_15_gram399_run80 := by decide +kernel

private theorem box36647_15_gram399_run : box36647_15_gram398_left.bind (run row36647Orientation.signs 85 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a96140517195769492549154605250424051502142a6a465a16521659564825461544251) = box36647_15_gram399_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a96140517195769492549154605250424051502142a6a465a16521659564825461544251 box36647_15_gram399_run0_eq (run_from_eq row36647Orientation.signs 8 69 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a961405171957694925491546052504240515021 box36647_15_gram399_run8_eq (run_from_eq row36647Orientation.signs 8 61 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a9614051 box36647_15_gram399_run16_eq (run_from_eq row36647Orientation.signs 8 53 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a998647154 box36647_15_gram399_run24_eq (run_from_eq row36647Orientation.signs 8 45 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9 box36647_15_gram399_run32_eq (run_from_eq row36647Orientation.signs 8 37 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a765 box36647_15_gram399_run40_eq (run_from_eq row36647Orientation.signs 8 29 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a361 box36647_15_gram399_run48_eq (run_from_eq row36647Orientation.signs 8 21 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382 box36647_15_gram399_run56_eq (run_from_eq row36647Orientation.signs 8 13 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8 box36647_15_gram399_run64_eq (run_from_eq row36647Orientation.signs 8 5 0x317663a57694a384328471548273748263724372534287323210 box36647_15_gram399_run72_eq (box36647_15_gram399_run80_eq))))))))))

private def box36647_15_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram399_run80 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram399_left : Option (Grid 11) := box36647_15_gram399_leftRows.map Grid.ofRows
private theorem box36647_15_gram399_left_eq : splitChild? row36647Orientation.signs box36647_15_gram399_run80 0 0 4 6 (-194956254764688) false = box36647_15_gram399_left := by decide +kernel

private def box36647_15_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram399_run80 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram399_right : Option (Grid 11) := box36647_15_gram399_rightRows.map Grid.ofRows
private theorem box36647_15_gram399_right_eq : splitChild? row36647Orientation.signs box36647_15_gram399_run80 0 0 4 6 (-194956254764688) true = box36647_15_gram399_right := by decide +kernel

private def box36647_15_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_left.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_15_gram400_run0 : Option (Grid 11) := box36647_15_gram400_run0Rows.map Grid.ofRows
private theorem box36647_15_gram400_run0_eq : (box36647_15_gram399_left.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_15_gram400_run0 := by decide +kernel

private theorem box36647_15_gram400_run : box36647_15_gram399_left.bind (run row36647Orientation.signs 2 0x31203210) = box36647_15_gram400_run0 :=
  box36647_15_gram400_run0_eq

def box36647_15_gram400 : Tree 11 := .close 2 0x31203210
private theorem box36647_15_gram400_checked : box36647_15_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram399_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram400_run (by decide +kernel)

private def box36647_15_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram399_right.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_15_gram401_run0 : Option (Grid 11) := box36647_15_gram401_run0Rows.map Grid.ofRows
private theorem box36647_15_gram401_run0_eq : (box36647_15_gram399_right.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_15_gram401_run0 := by decide +kernel

private theorem box36647_15_gram401_run : box36647_15_gram399_right.bind (run row36647Orientation.signs 2 0x31203210) = box36647_15_gram401_run0 :=
  box36647_15_gram401_run0_eq

def box36647_15_gram401 : Tree 11 := .close 2 0x31203210
private theorem box36647_15_gram401_checked : box36647_15_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram399_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram401_run (by decide +kernel)

def box36647_15_gram399 : Tree 11 := .split 85 0x317663a57694a38432847154827374826372437253428732321043a853973197a3423240312093a843a8986471547492a342324086a998644382327086a982a943a8986470838742a36170618041312086a981a99276a475a76598646372769186a998647154749286a9927672a59864a791769186a99864715474927496927672a5a7917691a96140517195769492549154605250424051502142a6a465a16521659564825461544251 4 6 (-194956254764688) box36647_15_gram400 box36647_15_gram401
private theorem box36647_15_gram399_checked : box36647_15_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram398_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram399_run box36647_15_gram399_left_eq box36647_15_gram399_right_eq box36647_15_gram400_checked box36647_15_gram401_checked

private def box36647_15_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram398_right.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a9614051327074967694915443727042504240515021a4657465a165216595648654825461544251))).map Grid.toRows)
private def box36647_15_gram402_run0 : Option (Grid 11) := box36647_15_gram402_run0Rows.map Grid.ofRows
private theorem box36647_15_gram402_run0_eq : (box36647_15_gram398_right.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a9614051327074967694915443727042504240515021a4657465a165216595648654825461544251)) = box36647_15_gram402_run0 := by decide +kernel

private def box36647_15_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram402_run0.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a9614051327074967694915443727042504240515021a465))).map Grid.toRows)
private def box36647_15_gram402_run8 : Option (Grid 11) := box36647_15_gram402_run8Rows.map Grid.ofRows
private theorem box36647_15_gram402_run8_eq : (box36647_15_gram402_run0.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a9614051327074967694915443727042504240515021a465)) = box36647_15_gram402_run8 := by decide +kernel

private def box36647_15_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram402_run8.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a961405132707496))).map Grid.toRows)
private def box36647_15_gram402_run16 : Option (Grid 11) := box36647_15_gram402_run16Rows.map Grid.ofRows
private theorem box36647_15_gram402_run16_eq : (box36647_15_gram402_run8.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a961405132707496)) = box36647_15_gram402_run16 := by decide +kernel

private def box36647_15_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram402_run16.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a9))).map Grid.toRows)
private def box36647_15_gram402_run24 : Option (Grid 11) := box36647_15_gram402_run24Rows.map Grid.ofRows
private theorem box36647_15_gram402_run24_eq : (box36647_15_gram402_run16.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a9)) = box36647_15_gram402_run24 := by decide +kernel

private def box36647_15_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram402_run24.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a89864))).map Grid.toRows)
private def box36647_15_gram402_run32 : Option (Grid 11) := box36647_15_gram402_run32Rows.map Grid.ofRows
private theorem box36647_15_gram402_run32_eq : (box36647_15_gram402_run24.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a89864)) = box36647_15_gram402_run32 := by decide +kernel

private def box36647_15_gram402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram402_run32.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5))).map Grid.toRows)
private def box36647_15_gram402_run40 : Option (Grid 11) := box36647_15_gram402_run40Rows.map Grid.ofRows
private theorem box36647_15_gram402_run40_eq : (box36647_15_gram402_run32.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5)) = box36647_15_gram402_run40 := by decide +kernel

private def box36647_15_gram402_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram402_run40.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691))).map Grid.toRows)
private def box36647_15_gram402_run48 : Option (Grid 11) := box36647_15_gram402_run48Rows.map Grid.ofRows
private theorem box36647_15_gram402_run48_eq : (box36647_15_gram402_run40.bind (run row36647Orientation.signs 8 0x827442838273749243728742873232103197927693a8a3427691)) = box36647_15_gram402_run48 := by decide +kernel

private def box36647_15_gram402_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram402_run48.bind (run row36647Orientation.signs 5 0x82744283827374924372))).map Grid.toRows)
private def box36647_15_gram402_run56 : Option (Grid 11) := box36647_15_gram402_run56Rows.map Grid.ofRows
private theorem box36647_15_gram402_run56_eq : (box36647_15_gram402_run48.bind (run row36647Orientation.signs 5 0x82744283827374924372)) = box36647_15_gram402_run56 := by decide +kernel

private theorem box36647_15_gram402_run : box36647_15_gram398_right.bind (run row36647Orientation.signs 61 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a9614051327074967694915443727042504240515021a4657465a165216595648654825461544251) = box36647_15_gram402_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a9614051327074967694915443727042504240515021a4657465a165216595648654825461544251 box36647_15_gram402_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a9614051327074967694915443727042504240515021a465 box36647_15_gram402_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a961405132707496 box36647_15_gram402_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a9 box36647_15_gram402_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a89864 box36647_15_gram402_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5 box36647_15_gram402_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x827442838273749243728742873232103197927693a8a3427691 box36647_15_gram402_run48_eq (box36647_15_gram402_run56_eq)))))))

def box36647_15_gram402 : Tree 11 := .close 61 0x827442838273749243728742873232103197927693a8a3427691324071547492438243a882a6927672a5a7659864a342a791769186a943a898647154a34243a87496a3427691312086a943a898647154a342a9614051327074967694915443727042504240515021a4657465a165216595648654825461544251
private theorem box36647_15_gram402_checked : box36647_15_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram398_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram402_run (by decide +kernel)

def box36647_15_gram398 : Tree 11 := .split 10 0x618481a9a96142a67465a2657165618486546152 4 5 (96727131219248) box36647_15_gram399 box36647_15_gram402
private theorem box36647_15_gram398_checked : box36647_15_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram390_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram398_run box36647_15_gram398_left_eq box36647_15_gram398_right_eq box36647_15_gram399_checked box36647_15_gram402_checked

def box36647_15_gram390 : Tree 11 := .split 12 0x215421a6618481a9a964915442a6a496a465986495648654 5 6 (90587810997658) box36647_15_gram391 box36647_15_gram398
private theorem box36647_15_gram390_checked : box36647_15_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram389_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram390_run box36647_15_gram390_left_eq box36647_15_gram390_right_eq box36647_15_gram391_checked box36647_15_gram398_checked

private def box36647_15_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram389_right.bind (run row36647Orientation.signs 6 0x8254425121a6619491549564))).map Grid.toRows)
private def box36647_15_gram403_run0 : Option (Grid 11) := box36647_15_gram403_run0Rows.map Grid.ofRows
private theorem box36647_15_gram403_run0_eq : (box36647_15_gram389_right.bind (run row36647Orientation.signs 6 0x8254425121a6619491549564)) = box36647_15_gram403_run0 := by decide +kernel

private theorem box36647_15_gram403_run : box36647_15_gram389_right.bind (run row36647Orientation.signs 6 0x8254425121a6619491549564) = box36647_15_gram403_run0 :=
  box36647_15_gram403_run0_eq

private def box36647_15_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram403_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram403_left : Option (Grid 11) := box36647_15_gram403_leftRows.map Grid.ofRows
private theorem box36647_15_gram403_left_eq : splitChild? row36647Orientation.signs box36647_15_gram403_run0 0 0 5 6 (90587810997658) false = box36647_15_gram403_left := by decide +kernel

private def box36647_15_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram403_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram403_right : Option (Grid 11) := box36647_15_gram403_rightRows.map Grid.ofRows
private theorem box36647_15_gram403_right_eq : splitChild? row36647Orientation.signs box36647_15_gram403_run0 0 0 5 6 (90587810997658) true = box36647_15_gram403_right := by decide +kernel

private def box36647_15_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram403_left.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a7917691a96176514051502142a674957195a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_15_gram404_run0 : Option (Grid 11) := box36647_15_gram404_run0Rows.map Grid.ofRows
private theorem box36647_15_gram404_run0_eq : (box36647_15_gram403_left.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a7917691a96176514051502142a674957195a465a265a16571652165956461546152)) = box36647_15_gram404_run0 := by decide +kernel

private def box36647_15_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram404_run0.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a7917691a96176514051502142a674957195))).map Grid.toRows)
private def box36647_15_gram404_run8 : Option (Grid 11) := box36647_15_gram404_run8Rows.map Grid.ofRows
private theorem box36647_15_gram404_run8_eq : (box36647_15_gram404_run0.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a7917691a96176514051502142a674957195)) = box36647_15_gram404_run8 := by decide +kernel

private def box36647_15_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram404_run8.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a791))).map Grid.toRows)
private def box36647_15_gram404_run16 : Option (Grid 11) := box36647_15_gram404_run16Rows.map Grid.ofRows
private theorem box36647_15_gram404_run16_eq : (box36647_15_gram404_run8.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a791)) = box36647_15_gram404_run16 := by decide +kernel

private def box36647_15_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram404_run16.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691))).map Grid.toRows)
private def box36647_15_gram404_run24 : Option (Grid 11) := box36647_15_gram404_run24Rows.map Grid.ofRows
private theorem box36647_15_gram404_run24_eq : (box36647_15_gram404_run16.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691)) = box36647_15_gram404_run24 := by decide +kernel

private def box36647_15_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram404_run24.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a49254))).map Grid.toRows)
private def box36647_15_gram404_run32 : Option (Grid 11) := box36647_15_gram404_run32Rows.map Grid.ofRows
private theorem box36647_15_gram404_run32_eq : (box36647_15_gram404_run24.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a49254)) = box36647_15_gram404_run32 := by decide +kernel

private def box36647_15_gram404_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram404_run32.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a67165))).map Grid.toRows)
private def box36647_15_gram404_run40 : Option (Grid 11) := box36647_15_gram404_run40Rows.map Grid.ofRows
private theorem box36647_15_gram404_run40_eq : (box36647_15_gram404_run32.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a67165)) = box36647_15_gram404_run40 := by decide +kernel

private def box36647_15_gram404_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram404_run40.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a384638443826372437293425342743232403120))).map Grid.toRows)
private def box36647_15_gram404_run48 : Option (Grid 11) := box36647_15_gram404_run48Rows.map Grid.ofRows
private theorem box36647_15_gram404_run48_eq : (box36647_15_gram404_run40.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a384638443826372437293425342743232403120)) = box36647_15_gram404_run48 := by decide +kernel

private def box36647_15_gram404_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram404_run48.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a3846384))).map Grid.toRows)
private def box36647_15_gram404_run56 : Option (Grid 11) := box36647_15_gram404_run56Rows.map Grid.ofRows
private theorem box36647_15_gram404_run56_eq : (box36647_15_gram404_run48.bind (run row36647Orientation.signs 8 0x5432321043a8539742a63176a475a375a765746571657694a3846384)) = box36647_15_gram404_run56 := by decide +kernel

private def box36647_15_gram404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram404_run56.bind (run row36647Orientation.signs 6 0x5432321043a8539742a63176))).map Grid.toRows)
private def box36647_15_gram404_run64 : Option (Grid 11) := box36647_15_gram404_run64Rows.map Grid.ofRows
private theorem box36647_15_gram404_run64_eq : (box36647_15_gram404_run56.bind (run row36647Orientation.signs 6 0x5432321043a8539742a63176)) = box36647_15_gram404_run64 := by decide +kernel

private theorem box36647_15_gram404_run : box36647_15_gram403_left.bind (run row36647Orientation.signs 70 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a7917691a96176514051502142a674957195a465a265a16571652165956461546152) = box36647_15_gram404_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a7917691a96176514051502142a674957195a465a265a16571652165956461546152 box36647_15_gram404_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a7917691a96176514051502142a674957195 box36647_15_gram404_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a791 box36647_15_gram404_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691 box36647_15_gram404_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a49254 box36647_15_gram404_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a67165 box36647_15_gram404_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x5432321043a8539742a63176a475a375a765746571657694a384638443826372437293425342743232403120 box36647_15_gram404_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x5432321043a8539742a63176a475a375a765746571657694a3846384 box36647_15_gram404_run56_eq (box36647_15_gram404_run64_eq))))))))

def box36647_15_gram404 : Tree 11 := .close 70 0x5432321043a8539742a63176a475a375a765746571657694a38463844382637243729342534274323240312043a87465a3427691324043a842a6716586a4a4527691a3613120716582a4925463727691327072a5a765716570427691405142a672a571659154a4525042a7917691a96176514051502142a674957195a465a265a16571652165956461546152
private theorem box36647_15_gram404_checked : box36647_15_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram403_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram404_run (by decide +kernel)

private def box36647_15_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram403_right.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a49254915421544372a452704274514051502142a6a465a265a165716521659564865461546152))).map Grid.toRows)
private def box36647_15_gram405_run0 : Option (Grid 11) := box36647_15_gram405_run0Rows.map Grid.ofRows
private theorem box36647_15_gram405_run0_eq : (box36647_15_gram403_right.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a49254915421544372a452704274514051502142a6a465a265a165716521659564865461546152)) = box36647_15_gram405_run0 := by decide +kernel

private def box36647_15_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram405_run0.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a49254915421544372a452704274514051502142a6a465))).map Grid.toRows)
private def box36647_15_gram405_run8 : Option (Grid 11) := box36647_15_gram405_run8Rows.map Grid.ofRows
private theorem box36647_15_gram405_run8_eq : (box36647_15_gram405_run0.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a49254915421544372a452704274514051502142a6a465)) = box36647_15_gram405_run8 := by decide +kernel

private def box36647_15_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram405_run8.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a4925491542154))).map Grid.toRows)
private def box36647_15_gram405_run16 : Option (Grid 11) := box36647_15_gram405_run16Rows.map Grid.ofRows
private theorem box36647_15_gram405_run16_eq : (box36647_15_gram405_run8.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a4925491542154)) = box36647_15_gram405_run16 := by decide +kernel

private def box36647_15_gram405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram405_run16.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651))).map Grid.toRows)
private def box36647_15_gram405_run24 : Option (Grid 11) := box36647_15_gram405_run24Rows.map Grid.ofRows
private theorem box36647_15_gram405_run24_eq : (box36647_15_gram405_run16.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651)) = box36647_15_gram405_run24 := by decide +kernel

private def box36647_15_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram405_run24.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a874969276))).map Grid.toRows)
private def box36647_15_gram405_run32 : Option (Grid 11) := box36647_15_gram405_run32Rows.map Grid.ofRows
private theorem box36647_15_gram405_run32_eq : (box36647_15_gram405_run24.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a874969276)) = box36647_15_gram405_run32 := by decide +kernel

private def box36647_15_gram405_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram405_run32.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a34276913240))).map Grid.toRows)
private def box36647_15_gram405_run40 : Option (Grid 11) := box36647_15_gram405_run40Rows.map Grid.ofRows
private theorem box36647_15_gram405_run40_eq : (box36647_15_gram405_run32.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a34276913240)) = box36647_15_gram405_run40 := by decide +kernel

private def box36647_15_gram405_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram405_run40.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a8))).map Grid.toRows)
private def box36647_15_gram405_run48 : Option (Grid 11) := box36647_15_gram405_run48Rows.map Grid.ofRows
private theorem box36647_15_gram405_run48_eq : (box36647_15_gram405_run40.bind (run row36647Orientation.signs 8 0x5342321043a853973197716576947154749274829372a34287323240312082a993a8)) = box36647_15_gram405_run48 := by decide +kernel

private def box36647_15_gram405_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram405_run48.bind (run row36647Orientation.signs 8 0x5342321043a8539731977165769471547492))).map Grid.toRows)
private def box36647_15_gram405_run56 : Option (Grid 11) := box36647_15_gram405_run56Rows.map Grid.ofRows
private theorem box36647_15_gram405_run56_eq : (box36647_15_gram405_run48.bind (run row36647Orientation.signs 8 0x5342321043a8539731977165769471547492)) = box36647_15_gram405_run56 := by decide +kernel

private def box36647_15_gram405_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram405_run56.bind (run row36647Orientation.signs 1 0x5342))).map Grid.toRows)
private def box36647_15_gram405_run64 : Option (Grid 11) := box36647_15_gram405_run64Rows.map Grid.ofRows
private theorem box36647_15_gram405_run64_eq : (box36647_15_gram405_run56.bind (run row36647Orientation.signs 1 0x5342)) = box36647_15_gram405_run64 := by decide +kernel

private theorem box36647_15_gram405_run : box36647_15_gram403_right.bind (run row36647Orientation.signs 65 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a49254915421544372a452704274514051502142a6a465a265a165716521659564865461546152) = box36647_15_gram405_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a49254915421544372a452704274514051502142a6a465a265a165716521659564865461546152 box36647_15_gram405_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a49254915421544372a452704274514051502142a6a465 box36647_15_gram405_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a4925491542154 box36647_15_gram405_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651 box36647_15_gram405_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a874969276 box36647_15_gram405_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a34276913240 box36647_15_gram405_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x5342321043a853973197716576947154749274829372a34287323240312082a993a8 box36647_15_gram405_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x5342321043a8539731977165769471547492 box36647_15_gram405_run56_eq (box36647_15_gram405_run64_eq))))))))

def box36647_15_gram405 : Tree 11 := .close 65 0x5342321043a853973197716576947154749274829372a34287323240312082a993a843a8927672a5a7658742a3427691324043a871547492a342405143a87496927672a59864a3425042a7917691a9617651405150213270719586a49254915421544372a452704274514051502142a6a465a265a165716521659564865461546152
private theorem box36647_15_gram405_checked : box36647_15_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram403_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram405_run (by decide +kernel)

def box36647_15_gram403 : Tree 11 := .split 6 0x8254425121a6619491549564 5 6 (90587810997658) box36647_15_gram404 box36647_15_gram405
private theorem box36647_15_gram403_checked : box36647_15_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram389_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram403_run box36647_15_gram403_left_eq box36647_15_gram403_right_eq box36647_15_gram404_checked box36647_15_gram405_checked

def box36647_15_gram389 : Tree 11 := .split 0 0x0 4 6 (-188816934543098) box36647_15_gram390 box36647_15_gram403
theorem box36647_15_gram389_checked : box36647_15_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram373_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram389_run box36647_15_gram389_left_eq box36647_15_gram389_right_eq box36647_15_gram390_checked box36647_15_gram403_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
