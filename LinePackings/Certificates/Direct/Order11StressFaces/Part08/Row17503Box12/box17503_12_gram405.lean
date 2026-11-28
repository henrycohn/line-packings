module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram383_right.bind (run row17503Orientation.signs 2 0x91a88431))).map Grid.toRows)
private def box17503_12_gram405_run0 : Option (Grid 11) := box17503_12_gram405_run0Rows.map Grid.ofRows
private theorem box17503_12_gram405_run0_eq : (box17503_12_gram383_right.bind (run row17503Orientation.signs 2 0x91a88431)) = box17503_12_gram405_run0 := by decide +kernel

private theorem box17503_12_gram405_run : box17503_12_gram383_right.bind (run row17503Orientation.signs 2 0x91a88431) = box17503_12_gram405_run0 :=
  box17503_12_gram405_run0_eq

private def box17503_12_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram405_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram405_left : Option (Grid 11) := box17503_12_gram405_leftRows.map Grid.ofRows
private theorem box17503_12_gram405_left_eq : splitChild? row17503Orientation.signs box17503_12_gram405_run0 0 0 1 10 (87961694398547) false = box17503_12_gram405_left := by decide +kernel

private def box17503_12_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram405_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram405_right : Option (Grid 11) := box17503_12_gram405_rightRows.map Grid.ofRows
private theorem box17503_12_gram405_right_eq : splitChild? row17503Orientation.signs box17503_12_gram405_run0 0 0 1 10 (87961694398547) true = box17503_12_gram405_right := by decide +kernel

private def box17503_12_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram405_left.bind (run row17503Orientation.signs 6 0xa0414031438197a184a1a941))).map Grid.toRows)
private def box17503_12_gram406_run0 : Option (Grid 11) := box17503_12_gram406_run0Rows.map Grid.ofRows
private theorem box17503_12_gram406_run0_eq : (box17503_12_gram405_left.bind (run row17503Orientation.signs 6 0xa0414031438197a184a1a941)) = box17503_12_gram406_run0 := by decide +kernel

private theorem box17503_12_gram406_run : box17503_12_gram405_left.bind (run row17503Orientation.signs 6 0xa0414031438197a184a1a941) = box17503_12_gram406_run0 :=
  box17503_12_gram406_run0_eq

private def box17503_12_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram406_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram406_left : Option (Grid 11) := box17503_12_gram406_leftRows.map Grid.ofRows
private theorem box17503_12_gram406_left_eq : splitChild? row17503Orientation.signs box17503_12_gram406_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram406_left := by decide +kernel

private def box17503_12_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram406_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram406_right : Option (Grid 11) := box17503_12_gram406_rightRows.map Grid.ofRows
private theorem box17503_12_gram406_right_eq : splitChild? row17503Orientation.signs box17503_12_gram406_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram406_right := by decide +kernel

private def box17503_12_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram406_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a1823121a0a0414031321064a974a14381a94121a091a8a285748387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram407_run0 : Option (Grid 11) := box17503_12_gram407_run0Rows.map Grid.ofRows
private theorem box17503_12_gram407_run0_eq : (box17503_12_gram406_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a1823121a0a0414031321064a974a14381a94121a091a8a285748387a184a1a381a081)) = box17503_12_gram407_run0 := by decide +kernel

private def box17503_12_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram407_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a1823121a0a0414031321064a974a14381a941))).map Grid.toRows)
private def box17503_12_gram407_run8 : Option (Grid 11) := box17503_12_gram407_run8Rows.map Grid.ofRows
private theorem box17503_12_gram407_run8_eq : (box17503_12_gram407_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a1823121a0a0414031321064a974a14381a941)) = box17503_12_gram407_run8 := by decide +kernel

private def box17503_12_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram407_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a18231))).map Grid.toRows)
private def box17503_12_gram407_run16 : Option (Grid 11) := box17503_12_gram407_run16Rows.map Grid.ofRows
private theorem box17503_12_gram407_run16_eq : (box17503_12_gram407_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a18231)) = box17503_12_gram407_run16 := by decide +kernel

private def box17503_12_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram407_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1))).map Grid.toRows)
private def box17503_12_gram407_run24 : Option (Grid 11) := box17503_12_gram407_run24Rows.map Grid.ofRows
private theorem box17503_12_gram407_run24_eq : (box17503_12_gram407_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1)) = box17503_12_gram407_run24 := by decide +kernel

private def box17503_12_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram407_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271))).map Grid.toRows)
private def box17503_12_gram407_run32 : Option (Grid 11) := box17503_12_gram407_run32Rows.map Grid.ofRows
private theorem box17503_12_gram407_run32_eq : (box17503_12_gram407_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271)) = box17503_12_gram407_run32 := by decide +kernel

private def box17503_12_gram407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram407_run32.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296))).map Grid.toRows)
private def box17503_12_gram407_run40 : Option (Grid 11) := box17503_12_gram407_run40Rows.map Grid.ofRows
private theorem box17503_12_gram407_run40_eq : (box17503_12_gram407_run32.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1a2714280213032a87296)) = box17503_12_gram407_run40 := by decide +kernel

private def box17503_12_gram407_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram407_run40.bind (run row17503Orientation.signs 6 0x219821a77296927682a5a285))).map Grid.toRows)
private def box17503_12_gram407_run48 : Option (Grid 11) := box17503_12_gram407_run48Rows.map Grid.ofRows
private theorem box17503_12_gram407_run48_eq : (box17503_12_gram407_run40.bind (run row17503Orientation.signs 6 0x219821a77296927682a5a285)) = box17503_12_gram407_run48 := by decide +kernel

private theorem box17503_12_gram407_run : box17503_12_gram406_left.bind (run row17503Orientation.signs 54 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a1823121a0a0414031321064a974a14381a94121a091a8a285748387a184a1a381a081) = box17503_12_gram407_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a1823121a0a0414031321064a974a14381a94121a091a8a285748387a184a1a381a081 box17503_12_gram407_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a1823121a0a0414031321064a974a14381a941 box17503_12_gram407_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a18231 box17503_12_gram407_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1 box17503_12_gram407_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271 box17503_12_gram407_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x219821a77296927682a5a285824392a172a1a2714280213032a87296 box17503_12_gram407_run40_eq (box17503_12_gram407_run48_eq))))))

def box17503_12_gram407 : Tree 11 := .close 54 0x219821a77296927682a5a285824392a172a1a2714280213032a87296427682a5a285824392a172a142a1a271a32121a0321072964276a28592a172a1823142a021a032107296a28592a1823121a0a0414031321064a974a14381a94121a091a8a285748387a184a1a381a081
private theorem box17503_12_gram407_checked : box17503_12_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram406_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram407_run (by decide +kernel)

private theorem box17503_12_gram408_run : box17503_12_gram406_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram406_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram406_right

private def box17503_12_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram406_right 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram408_left : Option (Grid 11) := box17503_12_gram408_leftRows.map Grid.ofRows
private theorem box17503_12_gram408_left_eq : splitChild? row17503Orientation.signs box17503_12_gram406_right 0 0 1 8 (187740317091245) false = box17503_12_gram408_left := by decide +kernel

private def box17503_12_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram406_right 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram408_right : Option (Grid 11) := box17503_12_gram408_rightRows.map Grid.ofRows
private theorem box17503_12_gram408_right_eq : splitChild? row17503Orientation.signs box17503_12_gram406_right 0 0 1 8 (187740317091245) true = box17503_12_gram408_right := by decide +kernel

private def box17503_12_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram408_left.bind (run row17503Orientation.signs 8 0x53a8a341a041403121a04381a0414031512051a850a884a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram409_run0 : Option (Grid 11) := box17503_12_gram409_run0Rows.map Grid.ofRows
private theorem box17503_12_gram409_run0_eq : (box17503_12_gram408_left.bind (run row17503Orientation.signs 8 0x53a8a341a041403121a04381a0414031512051a850a884a1a38193814381a0818031)) = box17503_12_gram409_run0 := by decide +kernel

private def box17503_12_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram409_run0.bind (run row17503Orientation.signs 8 0x53a8a341a041403121a04381a04140315120))).map Grid.toRows)
private def box17503_12_gram409_run8 : Option (Grid 11) := box17503_12_gram409_run8Rows.map Grid.ofRows
private theorem box17503_12_gram409_run8_eq : (box17503_12_gram409_run0.bind (run row17503Orientation.signs 8 0x53a8a341a041403121a04381a04140315120)) = box17503_12_gram409_run8 := by decide +kernel

private def box17503_12_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram409_run8.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_12_gram409_run16 : Option (Grid 11) := box17503_12_gram409_run16Rows.map Grid.ofRows
private theorem box17503_12_gram409_run16_eq : (box17503_12_gram409_run8.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_12_gram409_run16 := by decide +kernel

private theorem box17503_12_gram409_run : box17503_12_gram408_left.bind (run row17503Orientation.signs 17 0x53a8a341a041403121a04381a0414031512051a850a884a1a38193814381a0818031) = box17503_12_gram409_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x53a8a341a041403121a04381a0414031512051a850a884a1a38193814381a0818031 box17503_12_gram409_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x53a8a341a041403121a04381a04140315120 box17503_12_gram409_run8_eq (box17503_12_gram409_run16_eq))

private def box17503_12_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram409_run16 0 0 8 10 (-131456694272338) false).map Grid.toRows)
private def box17503_12_gram409_left : Option (Grid 11) := box17503_12_gram409_leftRows.map Grid.ofRows
private theorem box17503_12_gram409_left_eq : splitChild? row17503Orientation.signs box17503_12_gram409_run16 0 0 8 10 (-131456694272338) false = box17503_12_gram409_left := by decide +kernel

private def box17503_12_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram409_run16 0 0 8 10 (-131456694272338) true).map Grid.toRows)
private def box17503_12_gram409_right : Option (Grid 11) := box17503_12_gram409_rightRows.map Grid.ofRows
private theorem box17503_12_gram409_right_eq : splitChild? row17503Orientation.signs box17503_12_gram409_run16 0 0 8 10 (-131456694272338) true = box17503_12_gram409_right := by decide +kernel

private def box17503_12_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram409_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0321051a85198954354a1a251a94121a0512095a853a891a850a8a285a381a081))).map Grid.toRows)
private def box17503_12_gram410_run0 : Option (Grid 11) := box17503_12_gram410_run0Rows.map Grid.ofRows
private theorem box17503_12_gram410_run0_eq : (box17503_12_gram409_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0321051a85198954354a1a251a94121a0512095a853a891a850a8a285a381a081)) = box17503_12_gram410_run0 := by decide +kernel

private def box17503_12_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram410_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0321051a85198954354a1a251a94121a0))).map Grid.toRows)
private def box17503_12_gram410_run8 : Option (Grid 11) := box17503_12_gram410_run8Rows.map Grid.ofRows
private theorem box17503_12_gram410_run8_eq : (box17503_12_gram410_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0321051a85198954354a1a251a94121a0)) = box17503_12_gram410_run8 := by decide +kernel

private def box17503_12_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram410_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0))).map Grid.toRows)
private def box17503_12_gram410_run16 : Option (Grid 11) := box17503_12_gram410_run16Rows.map Grid.ofRows
private theorem box17503_12_gram410_run16_eq : (box17503_12_gram410_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0)) = box17503_12_gram410_run16 := by decide +kernel

private def box17503_12_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram410_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a1a2717251823121303210))).map Grid.toRows)
private def box17503_12_gram410_run24 : Option (Grid 11) := box17503_12_gram410_run24Rows.map Grid.ofRows
private theorem box17503_12_gram410_run24_eq : (box17503_12_gram410_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a1a2717251823121303210)) = box17503_12_gram410_run24 := by decide +kernel

private def box17503_12_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram410_run24.bind (run row17503Orientation.signs 4 0x219821a772969276))).map Grid.toRows)
private def box17503_12_gram410_run32 : Option (Grid 11) := box17503_12_gram410_run32Rows.map Grid.ofRows
private theorem box17503_12_gram410_run32_eq : (box17503_12_gram410_run24.bind (run row17503Orientation.signs 4 0x219821a772969276)) = box17503_12_gram410_run32 := by decide +kernel

private theorem box17503_12_gram410_run : box17503_12_gram409_left.bind (run row17503Orientation.signs 36 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0321051a85198954354a1a251a94121a0512095a853a891a850a8a285a381a081) = box17503_12_gram410_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0321051a85198954354a1a251a94121a0512095a853a891a850a8a285a381a081 box17503_12_gram410_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0321051a85198954354a1a251a94121a0 box17503_12_gram410_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0 box17503_12_gram410_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x219821a77296927682a5a28592a1a2717251823121303210 box17503_12_gram410_run24_eq (box17503_12_gram410_run32_eq))))

def box17503_12_gram410 : Tree 11 := .close 36 0x219821a77296927682a5a28592a1a27172518231213032107296a28575a192a1a2513251823121a0321051a85198954354a1a251a94121a0512095a853a891a850a8a285a381a081
private theorem box17503_12_gram410_checked : box17503_12_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram409_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram410_run (by decide +kernel)

private def box17503_12_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram409_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a2517251325121a0729675a192a1a251a94153a891a851a850a85198954354a1a381))).map Grid.toRows)
private def box17503_12_gram411_run0 : Option (Grid 11) := box17503_12_gram411_run0Rows.map Grid.ofRows
private theorem box17503_12_gram411_run0_eq : (box17503_12_gram409_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a2517251325121a0729675a192a1a251a94153a891a851a850a85198954354a1a381)) = box17503_12_gram411_run0 := by decide +kernel

private def box17503_12_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram411_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a2517251325121a0729675a192a1a251a941))).map Grid.toRows)
private def box17503_12_gram411_run8 : Option (Grid 11) := box17503_12_gram411_run8Rows.map Grid.ofRows
private theorem box17503_12_gram411_run8_eq : (box17503_12_gram411_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a2517251325121a0729675a192a1a251a941)) = box17503_12_gram411_run8 := by decide +kernel

private def box17503_12_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram411_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a251))).map Grid.toRows)
private def box17503_12_gram411_run16 : Option (Grid 11) := box17503_12_gram411_run16Rows.map Grid.ofRows
private theorem box17503_12_gram411_run16_eq : (box17503_12_gram411_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a251)) = box17503_12_gram411_run16 := by decide +kernel

private theorem box17503_12_gram411_run : box17503_12_gram409_right.bind (run row17503Orientation.signs 24 0xa52121305120a210321021a99276a2517251325121a0729675a192a1a251a94153a891a851a850a85198954354a1a381) = box17503_12_gram411_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa52121305120a210321021a99276a2517251325121a0729675a192a1a251a94153a891a851a850a85198954354a1a381 box17503_12_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa52121305120a210321021a99276a2517251325121a0729675a192a1a251a941 box17503_12_gram411_run8_eq (box17503_12_gram411_run16_eq))

def box17503_12_gram411 : Tree 11 := .close 24 0xa52121305120a210321021a99276a2517251325121a0729675a192a1a251a94153a891a851a850a85198954354a1a381
private theorem box17503_12_gram411_checked : box17503_12_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram409_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram411_run (by decide +kernel)

def box17503_12_gram409 : Tree 11 := .split 17 0x53a8a341a041403121a04381a0414031512051a850a884a1a38193814381a0818031 8 10 (-131456694272338) box17503_12_gram410 box17503_12_gram411
private theorem box17503_12_gram409_checked : box17503_12_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram408_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram409_run box17503_12_gram409_left_eq box17503_12_gram409_right_eq box17503_12_gram410_checked box17503_12_gram411_checked

private def box17503_12_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram408_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram412_run0 : Option (Grid 11) := box17503_12_gram412_run0Rows.map Grid.ofRows
private theorem box17503_12_gram412_run0_eq : (box17503_12_gram408_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031)) = box17503_12_gram412_run0 := by decide +kernel

private def box17503_12_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram412_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a8))).map Grid.toRows)
private def box17503_12_gram412_run8 : Option (Grid 11) := box17503_12_gram412_run8Rows.map Grid.ofRows
private theorem box17503_12_gram412_run8_eq : (box17503_12_gram412_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a8)) = box17503_12_gram412_run8 := by decide +kernel

private def box17503_12_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram412_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041))).map Grid.toRows)
private def box17503_12_gram412_run16 : Option (Grid 11) := box17503_12_gram412_run16Rows.map Grid.ofRows
private theorem box17503_12_gram412_run16_eq : (box17503_12_gram412_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041)) = box17503_12_gram412_run16 := by decide +kernel

private def box17503_12_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram412_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a032105198))).map Grid.toRows)
private def box17503_12_gram412_run24 : Option (Grid 11) := box17503_12_gram412_run24Rows.map Grid.ofRows
private theorem box17503_12_gram412_run24_eq : (box17503_12_gram412_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a032105198)) = box17503_12_gram412_run24 := by decide +kernel

private def box17503_12_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram412_run24.bind (run row17503Orientation.signs 4 0x21a772969276a285))).map Grid.toRows)
private def box17503_12_gram412_run32 : Option (Grid 11) := box17503_12_gram412_run32Rows.map Grid.ofRows
private theorem box17503_12_gram412_run32_eq : (box17503_12_gram412_run24.bind (run row17503Orientation.signs 4 0x21a772969276a285)) = box17503_12_gram412_run32 := by decide +kernel

private theorem box17503_12_gram412_run : box17503_12_gram408_right.bind (run row17503Orientation.signs 36 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031) = box17503_12_gram412_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031 box17503_12_gram412_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a8 box17503_12_gram412_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041 box17503_12_gram412_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a772969276a28592a172a1a271a251823121a032105198 box17503_12_gram412_run24_eq (box17503_12_gram412_run32_eq))))

def box17503_12_gram412 : Tree 11 := .close 36 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a05120a21053a891a851a850a89384918484a1a3814381a08184318031
private theorem box17503_12_gram412_checked : box17503_12_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram408_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram412_run (by decide +kernel)

def box17503_12_gram408 : Tree 11 := .split 0 0x0 1 8 (187740317091245) box17503_12_gram409 box17503_12_gram412
private theorem box17503_12_gram408_checked : box17503_12_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram406_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram408_run box17503_12_gram408_left_eq box17503_12_gram408_right_eq box17503_12_gram409_checked box17503_12_gram412_checked

def box17503_12_gram406 : Tree 11 := .split 6 0xa0414031438197a184a1a941 8 10 (-137670265682879) box17503_12_gram407 box17503_12_gram408
private theorem box17503_12_gram406_checked : box17503_12_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram405_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram406_run box17503_12_gram406_left_eq box17503_12_gram406_right_eq box17503_12_gram407_checked box17503_12_gram408_checked

private def box17503_12_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram405_right.bind (run row17503Orientation.signs 8 0x321021a0a310a0414031438191a451a487a184a1a081))).map Grid.toRows)
private def box17503_12_gram413_run0 : Option (Grid 11) := box17503_12_gram413_run0Rows.map Grid.ofRows
private theorem box17503_12_gram413_run0_eq : (box17503_12_gram405_right.bind (run row17503Orientation.signs 8 0x321021a0a310a0414031438191a451a487a184a1a081)) = box17503_12_gram413_run0 := by decide +kernel

private def box17503_12_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram413_run0.bind (run row17503Orientation.signs 3 0x321021a0a310))).map Grid.toRows)
private def box17503_12_gram413_run8 : Option (Grid 11) := box17503_12_gram413_run8Rows.map Grid.ofRows
private theorem box17503_12_gram413_run8_eq : (box17503_12_gram413_run0.bind (run row17503Orientation.signs 3 0x321021a0a310)) = box17503_12_gram413_run8 := by decide +kernel

private theorem box17503_12_gram413_run : box17503_12_gram405_right.bind (run row17503Orientation.signs 11 0x321021a0a310a0414031438191a451a487a184a1a081) = box17503_12_gram413_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321021a0a310a0414031438191a451a487a184a1a081 box17503_12_gram413_run0_eq (box17503_12_gram413_run8_eq)

private def box17503_12_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram413_run8 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram413_left : Option (Grid 11) := box17503_12_gram413_leftRows.map Grid.ofRows
private theorem box17503_12_gram413_left_eq : splitChild? row17503Orientation.signs box17503_12_gram413_run8 0 0 8 10 (-137670265682879) false = box17503_12_gram413_left := by decide +kernel

private def box17503_12_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram413_run8 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram413_right : Option (Grid 11) := box17503_12_gram413_rightRows.map Grid.ofRows
private theorem box17503_12_gram413_right_eq : splitChild? row17503Orientation.signs box17503_12_gram413_run8 0 0 8 10 (-137670265682879) true = box17503_12_gram413_right := by decide +kernel

private def box17503_12_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram413_left.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384954354a193814381a94142a021a0a310a21053a891a851a8a28584a140a1a081))).map Grid.toRows)
private def box17503_12_gram414_run0 : Option (Grid 11) := box17503_12_gram414_run0Rows.map Grid.ofRows
private theorem box17503_12_gram414_run0_eq : (box17503_12_gram413_left.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384954354a193814381a94142a021a0a310a21053a891a851a8a28584a140a1a081)) = box17503_12_gram414_run0 := by decide +kernel

private def box17503_12_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram414_run0.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384954354a193814381a94142a021a0a310))).map Grid.toRows)
private def box17503_12_gram414_run8 : Option (Grid 11) := box17503_12_gram414_run8Rows.map Grid.ofRows
private theorem box17503_12_gram414_run8_eq : (box17503_12_gram414_run0.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384954354a193814381a94142a021a0a310)) = box17503_12_gram414_run8 := by decide +kernel

private def box17503_12_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram414_run8.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384))).map Grid.toRows)
private def box17503_12_gram414_run16 : Option (Grid 11) := box17503_12_gram414_run16Rows.map Grid.ofRows
private theorem box17503_12_gram414_run16_eq : (box17503_12_gram414_run8.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384)) = box17503_12_gram414_run16 := by decide +kernel

private def box17503_12_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram414_run16.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130321032a851984296a285619492a18231))).map Grid.toRows)
private def box17503_12_gram414_run24 : Option (Grid 11) := box17503_12_gram414_run24Rows.map Grid.ofRows
private theorem box17503_12_gram414_run24_eq : (box17503_12_gram414_run16.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130321032a851984296a285619492a18231)) = box17503_12_gram414_run24 := by decide +kernel

private def box17503_12_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram414_run24.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130))).map Grid.toRows)
private def box17503_12_gram414_run32 : Option (Grid 11) := box17503_12_gram414_run32Rows.map Grid.ofRows
private theorem box17503_12_gram414_run32_eq : (box17503_12_gram414_run24.bind (run row17503Orientation.signs 8 0x86528642843242a182316521432142802130)) = box17503_12_gram414_run32 := by decide +kernel

private def box17503_12_gram414_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram414_run32.bind (run row17503Orientation.signs 1 0x8652))).map Grid.toRows)
private def box17503_12_gram414_run40 : Option (Grid 11) := box17503_12_gram414_run40Rows.map Grid.ofRows
private theorem box17503_12_gram414_run40_eq : (box17503_12_gram414_run32.bind (run row17503Orientation.signs 1 0x8652)) = box17503_12_gram414_run40 := by decide +kernel

private theorem box17503_12_gram414_run : box17503_12_gram413_left.bind (run row17503Orientation.signs 41 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384954354a193814381a94142a021a0a310a21053a891a851a8a28584a140a1a081) = box17503_12_gram414_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384954354a193814381a94142a021a0a310a21053a891a851a8a28584a140a1a081 box17503_12_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384954354a193814381a94142a021a0a310 box17503_12_gram414_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384 box17503_12_gram414_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x86528642843242a182316521432142802130321032a851984296a285619492a18231 box17503_12_gram414_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x86528642843242a182316521432142802130 box17503_12_gram414_run32_eq (box17503_12_gram414_run40_eq)))))

def box17503_12_gram414 : Tree 11 := .close 41 0x86528642843242a182316521432142802130321032a851984296a285619492a182312130321064a961a995a832a882a5a384954354a193814381a94142a021a0a310a21053a891a851a8a28584a140a1a081
private theorem box17503_12_gram414_checked : box17503_12_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram413_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram414_run (by decide +kernel)

private def box17503_12_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram413_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8))).map Grid.toRows)
private def box17503_12_gram415_run0 : Option (Grid 11) := box17503_12_gram415_run0Rows.map Grid.ofRows
private theorem box17503_12_gram415_run0_eq : (box17503_12_gram413_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8)) = box17503_12_gram415_run0 := by decide +kernel

private theorem box17503_12_gram415_run : box17503_12_gram413_right.bind (run row17503Orientation.signs 6 0x64a954a1a94153a891a851a8) = box17503_12_gram415_run0 :=
  box17503_12_gram415_run0_eq

private def box17503_12_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram415_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram415_left : Option (Grid 11) := box17503_12_gram415_leftRows.map Grid.ofRows
private theorem box17503_12_gram415_left_eq : splitChild? row17503Orientation.signs box17503_12_gram415_run0 0 0 1 8 (187740317091245) false = box17503_12_gram415_left := by decide +kernel

private def box17503_12_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram415_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram415_right : Option (Grid 11) := box17503_12_gram415_rightRows.map Grid.ofRows
private theorem box17503_12_gram415_right_eq : splitChild? row17503Orientation.signs box17503_12_gram415_run0 0 0 1 8 (187740317091245) true = box17503_12_gram415_right := by decide +kernel

private def box17503_12_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram415_left.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954354a14381a0414031421051a851987183954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_12_gram416_run0 : Option (Grid 11) := box17503_12_gram416_run0Rows.map Grid.ofRows
private theorem box17503_12_gram416_run0_eq : (box17503_12_gram415_left.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954354a14381a0414031421051a851987183954384a140a193814381a0818031)) = box17503_12_gram416_run0 := by decide +kernel

private def box17503_12_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram416_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954354a14381a0414031421051a85198))).map Grid.toRows)
private def box17503_12_gram416_run8 : Option (Grid 11) := box17503_12_gram416_run8Rows.map Grid.ofRows
private theorem box17503_12_gram416_run8_eq : (box17503_12_gram416_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954354a14381a0414031421051a85198)) = box17503_12_gram416_run8 := by decide +kernel

private def box17503_12_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram416_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198))).map Grid.toRows)
private def box17503_12_gram416_run16 : Option (Grid 11) := box17503_12_gram416_run16Rows.map Grid.ofRows
private theorem box17503_12_gram416_run16_eq : (box17503_12_gram416_run8.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198)) = box17503_12_gram416_run16 := by decide +kernel

private def box17503_12_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram416_run16.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a2514251))).map Grid.toRows)
private def box17503_12_gram416_run24 : Option (Grid 11) := box17503_12_gram416_run24Rows.map Grid.ofRows
private theorem box17503_12_gram416_run24_eq : (box17503_12_gram416_run16.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a2514251)) = box17503_12_gram416_run24 := by decide +kernel

private def box17503_12_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram416_run24.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a2858231))).map Grid.toRows)
private def box17503_12_gram416_run32 : Option (Grid 11) := box17503_12_gram416_run32Rows.map Grid.ofRows
private theorem box17503_12_gram416_run32_eq : (box17503_12_gram416_run24.bind (run row17503Orientation.signs 8 0xa285824342a1a2858231321021a0a2858231)) = box17503_12_gram416_run32 := by decide +kernel

private def box17503_12_gram416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram416_run32.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram416_run40 : Option (Grid 11) := box17503_12_gram416_run40Rows.map Grid.ofRows
private theorem box17503_12_gram416_run40_eq : (box17503_12_gram416_run32.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram416_run40 := by decide +kernel

private theorem box17503_12_gram416_run : box17503_12_gram415_left.bind (run row17503Orientation.signs 41 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954354a14381a0414031421051a851987183954384a140a193814381a0818031) = box17503_12_gram416_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954354a14381a0414031421051a851987183954384a140a193814381a0818031 box17503_12_gram416_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954354a14381a0414031421051a85198 box17503_12_gram416_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198 box17503_12_gram416_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a2514251 box17503_12_gram416_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa285824342a1a2858231321021a0a2858231 box17503_12_gram416_run32_eq (box17503_12_gram416_run40_eq)))))

private def box17503_12_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram416_run40 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram416_left : Option (Grid 11) := box17503_12_gram416_leftRows.map Grid.ofRows
private theorem box17503_12_gram416_left_eq : splitChild? row17503Orientation.signs box17503_12_gram416_run40 0 0 1 10 (94175265809088) false = box17503_12_gram416_left := by decide +kernel

private def box17503_12_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram416_run40 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram416_right : Option (Grid 11) := box17503_12_gram416_rightRows.map Grid.ofRows
private theorem box17503_12_gram416_right_eq : splitChild? row17503Orientation.signs box17503_12_gram416_run40 0 0 1 10 (94175265809088) true = box17503_12_gram416_right := by decide +kernel

private def box17503_12_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram416_left.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a14381a27121a0729642969276a285824397a184a192a172a142a1a381a941a341a041))).map Grid.toRows)
private def box17503_12_gram417_run0 : Option (Grid 11) := box17503_12_gram417_run0Rows.map Grid.ofRows
private theorem box17503_12_gram417_run0_eq : (box17503_12_gram416_left.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a14381a27121a0729642969276a285824397a184a192a172a142a1a381a941a341a041)) = box17503_12_gram417_run0 := by decide +kernel

private def box17503_12_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram417_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a14381a27121a0729642969276a285824397a1))).map Grid.toRows)
private def box17503_12_gram417_run8 : Option (Grid 11) := box17503_12_gram417_run8Rows.map Grid.ofRows
private theorem box17503_12_gram417_run8_eq : (box17503_12_gram417_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a14381a27121a0729642969276a285824397a1)) = box17503_12_gram417_run8 := by decide +kernel

private def box17503_12_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram417_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a14381))).map Grid.toRows)
private def box17503_12_gram417_run16 : Option (Grid 11) := box17503_12_gram417_run16Rows.map Grid.ofRows
private theorem box17503_12_gram417_run16_eq : (box17503_12_gram417_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a14381)) = box17503_12_gram417_run16 := by decide +kernel

private def box17503_12_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram417_run16.bind (run row17503Orientation.signs 5 0x321021a932a821a77296))).map Grid.toRows)
private def box17503_12_gram417_run24 : Option (Grid 11) := box17503_12_gram417_run24Rows.map Grid.ofRows
private theorem box17503_12_gram417_run24_eq : (box17503_12_gram417_run16.bind (run row17503Orientation.signs 5 0x321021a932a821a77296)) = box17503_12_gram417_run24 := by decide +kernel

private theorem box17503_12_gram417_run : box17503_12_gram416_left.bind (run row17503Orientation.signs 29 0x321021a932a821a77296927682a5a285824392a172a142a14381a27121a0729642969276a285824397a184a192a172a142a1a381a941a341a041) = box17503_12_gram417_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321021a932a821a77296927682a5a285824392a172a142a14381a27121a0729642969276a285824397a184a192a172a142a1a381a941a341a041 box17503_12_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a932a821a77296927682a5a285824392a172a142a14381a27121a0729642969276a285824397a1 box17503_12_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a821a77296927682a5a285824392a172a142a14381 box17503_12_gram417_run16_eq (box17503_12_gram417_run24_eq)))

def box17503_12_gram417 : Tree 11 := .close 29 0x321021a932a821a77296927682a5a285824392a172a142a14381a27121a0729642969276a285824397a184a192a172a142a1a381a941a341a041
private theorem box17503_12_gram417_checked : box17503_12_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram417_run (by decide +kernel)

private def box17503_12_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram416_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a14381a94121a0a21042103210a28591a47183824387a184a142a140a1a08121a0))).map Grid.toRows)
private def box17503_12_gram418_run0 : Option (Grid 11) := box17503_12_gram418_run0Rows.map Grid.ofRows
private theorem box17503_12_gram418_run0_eq : (box17503_12_gram416_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a14381a94121a0a21042103210a28591a47183824387a184a142a140a1a08121a0)) = box17503_12_gram418_run0 := by decide +kernel

private def box17503_12_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram418_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a14381a94121a0a21042103210a28591a4))).map Grid.toRows)
private def box17503_12_gram418_run8 : Option (Grid 11) := box17503_12_gram418_run8Rows.map Grid.ofRows
private theorem box17503_12_gram418_run8_eq : (box17503_12_gram418_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a14381a94121a0a21042103210a28591a4)) = box17503_12_gram418_run8 := by decide +kernel

private def box17503_12_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram418_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a1))).map Grid.toRows)
private def box17503_12_gram418_run16 : Option (Grid 11) := box17503_12_gram418_run16Rows.map Grid.ofRows
private theorem box17503_12_gram418_run16_eq : (box17503_12_gram418_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a172a142a1)) = box17503_12_gram418_run16 := by decide +kernel

private def box17503_12_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram418_run16.bind (run row17503Orientation.signs 3 0x219821a77296))).map Grid.toRows)
private def box17503_12_gram418_run24 : Option (Grid 11) := box17503_12_gram418_run24Rows.map Grid.ofRows
private theorem box17503_12_gram418_run24_eq : (box17503_12_gram418_run16.bind (run row17503Orientation.signs 3 0x219821a77296)) = box17503_12_gram418_run24 := by decide +kernel

private theorem box17503_12_gram418_run : box17503_12_gram416_right.bind (run row17503Orientation.signs 27 0x219821a77296927682a5a285824397a192a172a142a14381a94121a0a21042103210a28591a47183824387a184a142a140a1a08121a0) = box17503_12_gram418_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x219821a77296927682a5a285824397a192a172a142a14381a94121a0a21042103210a28591a47183824387a184a142a140a1a08121a0 box17503_12_gram418_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x219821a77296927682a5a285824397a192a172a142a14381a94121a0a21042103210a28591a4 box17503_12_gram418_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x219821a77296927682a5a285824397a192a172a142a1 box17503_12_gram418_run16_eq (box17503_12_gram418_run24_eq)))

def box17503_12_gram418 : Tree 11 := .close 27 0x219821a77296927682a5a285824397a192a172a142a14381a94121a0a21042103210a28591a47183824387a184a142a140a1a08121a0
private theorem box17503_12_gram418_checked : box17503_12_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram416_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram418_run (by decide +kernel)

def box17503_12_gram416 : Tree 11 := .split 41 0xa285824342a1a2858231321021a0a285823121a03210a285823121a03210a251425121a05198a251a041403121a095a85198954354a14381a0414031421051a851987183954384a140a193814381a0818031 1 10 (94175265809088) box17503_12_gram417 box17503_12_gram418
private theorem box17503_12_gram416_checked : box17503_12_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram415_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram416_run box17503_12_gram416_left_eq box17503_12_gram416_right_eq box17503_12_gram417_checked box17503_12_gram418_checked

private def box17503_12_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram415_right.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a25142a021a0a210421051989184a084954384a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_12_gram419_run0 : Option (Grid 11) := box17503_12_gram419_run0Rows.map Grid.ofRows
private theorem box17503_12_gram419_run0_eq : (box17503_12_gram415_right.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a25142a021a0a210421051989184a084954384a140a1a38193814381a08184318031)) = box17503_12_gram419_run0 := by decide +kernel

private def box17503_12_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram419_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a25142a021a0a210421051989184a0849543))).map Grid.toRows)
private def box17503_12_gram419_run8 : Option (Grid 11) := box17503_12_gram419_run8Rows.map Grid.ofRows
private theorem box17503_12_gram419_run8_eq : (box17503_12_gram419_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a25142a021a0a210421051989184a0849543)) = box17503_12_gram419_run8 := by decide +kernel

private def box17503_12_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram419_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a251))).map Grid.toRows)
private def box17503_12_gram419_run16 : Option (Grid 11) := box17503_12_gram419_run16Rows.map Grid.ofRows
private theorem box17503_12_gram419_run16_eq : (box17503_12_gram419_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a285a384824342a14381a251)) = box17503_12_gram419_run16 := by decide +kernel

private def box17503_12_gram419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram419_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_12_gram419_run24 : Option (Grid 11) := box17503_12_gram419_run24Rows.map Grid.ofRows
private theorem box17503_12_gram419_run24_eq : (box17503_12_gram419_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_12_gram419_run24 := by decide +kernel

private theorem box17503_12_gram419_run : box17503_12_gram415_right.bind (run row17503Orientation.signs 25 0x321032a882a5a285a384824342a14381a25142a021a0a210421051989184a084954384a140a1a38193814381a08184318031) = box17503_12_gram419_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a882a5a285a384824342a14381a25142a021a0a210421051989184a084954384a140a1a38193814381a08184318031 box17503_12_gram419_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a882a5a285a384824342a14381a25142a021a0a210421051989184a0849543 box17503_12_gram419_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a882a5a285a384824342a14381a251 box17503_12_gram419_run16_eq (box17503_12_gram419_run24_eq)))

def box17503_12_gram419 : Tree 11 := .close 25 0x321032a882a5a285a384824342a14381a25142a021a0a210421051989184a084954384a140a1a38193814381a08184318031
private theorem box17503_12_gram419_checked : box17503_12_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram415_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram419_run (by decide +kernel)

def box17503_12_gram415 : Tree 11 := .split 6 0x64a954a1a94153a891a851a8 1 8 (187740317091245) box17503_12_gram416 box17503_12_gram419
private theorem box17503_12_gram415_checked : box17503_12_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram413_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram415_run box17503_12_gram415_left_eq box17503_12_gram415_right_eq box17503_12_gram416_checked box17503_12_gram419_checked

def box17503_12_gram413 : Tree 11 := .split 11 0x321021a0a310a0414031438191a451a487a184a1a081 8 10 (-137670265682879) box17503_12_gram414 box17503_12_gram415
private theorem box17503_12_gram413_checked : box17503_12_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram405_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram413_run box17503_12_gram413_left_eq box17503_12_gram413_right_eq box17503_12_gram414_checked box17503_12_gram415_checked

def box17503_12_gram405 : Tree 11 := .split 2 0x91a88431 1 10 (87961694398547) box17503_12_gram406 box17503_12_gram413
theorem box17503_12_gram405_checked : box17503_12_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram383_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram405_run box17503_12_gram405_left_eq box17503_12_gram405_right_eq box17503_12_gram406_checked box17503_12_gram413_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
