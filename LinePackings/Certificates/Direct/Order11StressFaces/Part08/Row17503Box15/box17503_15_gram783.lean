module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram782_left.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031))).map Grid.toRows)
private def box17503_15_gram783_run0 : Option (Grid 11) := box17503_15_gram783_run0Rows.map Grid.ofRows
private theorem box17503_15_gram783_run0_eq : (box17503_15_gram782_left.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031)) = box17503_15_gram783_run0 := by decide +kernel

private theorem box17503_15_gram783_run : box17503_15_gram782_left.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031) = box17503_15_gram783_run0 :=
  box17503_15_gram783_run0_eq

private def box17503_15_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram783_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram783_left : Option (Grid 11) := box17503_15_gram783_leftRows.map Grid.ofRows
private theorem box17503_15_gram783_left_eq : splitChild? row17503Orientation.signs box17503_15_gram783_run0 0 0 1 10 (90587810997658) false = box17503_15_gram783_left := by decide +kernel

private def box17503_15_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram783_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram783_right : Option (Grid 11) := box17503_15_gram783_rightRows.map Grid.ofRows
private theorem box17503_15_gram783_right_eq : splitChild? row17503Orientation.signs box17503_15_gram783_run0 0 0 1 10 (90587810997658) true = box17503_15_gram783_right := by decide +kernel

private def box17503_15_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram783_left.bind (run row17503Orientation.signs 8 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a75187a087918371837083817387a175a19381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram784_run0 : Option (Grid 11) := box17503_15_gram784_run0Rows.map Grid.ofRows
private theorem box17503_15_gram784_run0_eq : (box17503_15_gram783_left.bind (run row17503Orientation.signs 8 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a75187a087918371837083817387a175a19381a25151a8918487a384a1a381a081)) = box17503_15_gram784_run0 := by decide +kernel

private def box17503_15_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram784_run0.bind (run row17503Orientation.signs 8 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a75187a087918371837083817387a175a1))).map Grid.toRows)
private def box17503_15_gram784_run8 : Option (Grid 11) := box17503_15_gram784_run8Rows.map Grid.ofRows
private theorem box17503_15_gram784_run8_eq : (box17503_15_gram784_run0.bind (run row17503Orientation.signs 8 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a75187a087918371837083817387a175a1)) = box17503_15_gram784_run8 := by decide +kernel

private def box17503_15_gram784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram784_run8.bind (run row17503Orientation.signs 8 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a7))).map Grid.toRows)
private def box17503_15_gram784_run16 : Option (Grid 11) := box17503_15_gram784_run16Rows.map Grid.ofRows
private theorem box17503_15_gram784_run16_eq : (box17503_15_gram784_run8.bind (run row17503Orientation.signs 8 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a7)) = box17503_15_gram784_run16 := by decide +kernel

private def box17503_15_gram784_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram784_run16.bind (run row17503Orientation.signs 8 0xa19292a1a291a2512130321021a95187927672859184a97475a184a1))).map Grid.toRows)
private def box17503_15_gram784_run24 : Option (Grid 11) := box17503_15_gram784_run24Rows.map Grid.ofRows
private theorem box17503_15_gram784_run24_eq : (box17503_15_gram784_run16.bind (run row17503Orientation.signs 8 0xa19292a1a291a2512130321021a95187927672859184a97475a184a1)) = box17503_15_gram784_run24 := by decide +kernel

private def box17503_15_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram784_run24.bind (run row17503Orientation.signs 6 0xa19292a1a291a25121303210))).map Grid.toRows)
private def box17503_15_gram784_run32 : Option (Grid 11) := box17503_15_gram784_run32Rows.map Grid.ofRows
private theorem box17503_15_gram784_run32_eq : (box17503_15_gram784_run24.bind (run row17503Orientation.signs 6 0xa19292a1a291a25121303210)) = box17503_15_gram784_run32 := by decide +kernel

private theorem box17503_15_gram784_run : box17503_15_gram783_left.bind (run row17503Orientation.signs 38 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a75187a087918371837083817387a175a19381a25151a8918487a384a1a381a081) = box17503_15_gram784_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a75187a087918371837083817387a175a19381a25151a8918487a384a1a381a081 box17503_15_gram784_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a75187a087918371837083817387a175a1 box17503_15_gram784_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a7 box17503_15_gram784_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa19292a1a291a2512130321021a95187927672859184a97475a184a1 box17503_15_gram784_run24_eq (box17503_15_gram784_run32_eq))))

def box17503_15_gram784 : Tree 11 := .close 38 0xa19292a1a291a2512130321021a95187927672859184a97475a184a174a19781a25182a074a871a884a781a75187a087918371837083817387a175a19381a25151a8918487a384a1a381a081
private theorem box17503_15_gram784_checked : box17503_15_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram783_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram784_run (by decide +kernel)

private def box17503_15_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram783_right.bind (run row17503Orientation.signs 7 0x918393819183918487a384a1a381))).map Grid.toRows)
private def box17503_15_gram785_run0 : Option (Grid 11) := box17503_15_gram785_run0Rows.map Grid.ofRows
private theorem box17503_15_gram785_run0_eq : (box17503_15_gram783_right.bind (run row17503Orientation.signs 7 0x918393819183918487a384a1a381)) = box17503_15_gram785_run0 := by decide +kernel

private theorem box17503_15_gram785_run : box17503_15_gram783_right.bind (run row17503Orientation.signs 7 0x918393819183918487a384a1a381) = box17503_15_gram785_run0 :=
  box17503_15_gram785_run0_eq

private def box17503_15_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram785_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram785_left : Option (Grid 11) := box17503_15_gram785_leftRows.map Grid.ofRows
private theorem box17503_15_gram785_left_eq : splitChild? row17503Orientation.signs box17503_15_gram785_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram785_left := by decide +kernel

private def box17503_15_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram785_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram785_right : Option (Grid 11) := box17503_15_gram785_rightRows.map Grid.ofRows
private theorem box17503_15_gram785_right_eq : splitChild? row17503Orientation.signs box17503_15_gram785_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram785_right := by decide +kernel

private def box17503_15_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram785_left.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1938182a084a7a0879184a97475a174a197817481a25171a851a870a887a184a1))).map Grid.toRows)
private def box17503_15_gram786_run0 : Option (Grid 11) := box17503_15_gram786_run0Rows.map Grid.ofRows
private theorem box17503_15_gram786_run0_eq : (box17503_15_gram785_left.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1938182a084a7a0879184a97475a174a197817481a25171a851a870a887a184a1)) = box17503_15_gram786_run0 := by decide +kernel

private def box17503_15_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram786_run0.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1938182a084a7a0879184a97475a174a1))).map Grid.toRows)
private def box17503_15_gram786_run8 : Option (Grid 11) := box17503_15_gram786_run8Rows.map Grid.ofRows
private theorem box17503_15_gram786_run8_eq : (box17503_15_gram786_run0.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1938182a084a7a0879184a97475a174a1)) = box17503_15_gram786_run8 := by decide +kernel

private def box17503_15_gram786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram786_run8.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1))).map Grid.toRows)
private def box17503_15_gram786_run16 : Option (Grid 11) := box17503_15_gram786_run16Rows.map Grid.ofRows
private theorem box17503_15_gram786_run16_eq : (box17503_15_gram786_run8.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1)) = box17503_15_gram786_run16 := by decide +kernel

private def box17503_15_gram786_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram786_run16.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a2857285))).map Grid.toRows)
private def box17503_15_gram786_run24 : Option (Grid 11) := box17503_15_gram786_run24Rows.map Grid.ofRows
private theorem box17503_15_gram786_run24_eq : (box17503_15_gram786_run16.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a2857285)) = box17503_15_gram786_run24 := by decide +kernel

private def box17503_15_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram786_run24.bind (run row17503Orientation.signs 5 0x219772969276728597a4))).map Grid.toRows)
private def box17503_15_gram786_run32 : Option (Grid 11) := box17503_15_gram786_run32Rows.map Grid.ofRows
private theorem box17503_15_gram786_run32_eq : (box17503_15_gram786_run24.bind (run row17503Orientation.signs 5 0x219772969276728597a4)) = box17503_15_gram786_run32 := by decide +kernel

private theorem box17503_15_gram786_run : box17503_15_gram785_left.bind (run row17503Orientation.signs 37 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1938182a084a7a0879184a97475a174a197817481a25171a851a870a887a184a1) = box17503_15_gram786_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1938182a084a7a0879184a97475a174a197817481a25171a851a870a887a184a1 box17503_15_gram786_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1938182a084a7a0879184a97475a174a1 box17503_15_gram786_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1 box17503_15_gram786_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x219772969276728597a491a492a1a92182a021a09276a2857285 box17503_15_gram786_run24_eq (box17503_15_gram786_run32_eq))))

def box17503_15_gram786 : Tree 11 := .close 37 0x219772969276728597a491a492a1a92182a021a09276a28572859184978184a082a0a2859184918340a1938182a084a7a0879184a97475a174a197817481a25171a851a870a887a184a1
private theorem box17503_15_gram786_checked : box17503_15_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram785_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram786_run (by decide +kernel)

private def box17503_15_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram785_right.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a197819381a2519031703195a874a871a851a884a7a0879184708387a184a1a081))).map Grid.toRows)
private def box17503_15_gram787_run0 : Option (Grid 11) := box17503_15_gram787_run0Rows.map Grid.ofRows
private theorem box17503_15_gram787_run0_eq : (box17503_15_gram785_right.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a197819381a2519031703195a874a871a851a884a7a0879184708387a184a1a081)) = box17503_15_gram787_run0 := by decide +kernel

private def box17503_15_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram787_run0.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a197819381a2519031703195a874a871a8))).map Grid.toRows)
private def box17503_15_gram787_run8 : Option (Grid 11) := box17503_15_gram787_run8Rows.map Grid.ofRows
private theorem box17503_15_gram787_run8_eq : (box17503_15_gram787_run0.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a197819381a2519031703195a874a871a8)) = box17503_15_gram787_run8 := by decide +kernel

private def box17503_15_gram787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram787_run8.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a1))).map Grid.toRows)
private def box17503_15_gram787_run16 : Option (Grid 11) := box17503_15_gram787_run16Rows.map Grid.ofRows
private theorem box17503_15_gram787_run16_eq : (box17503_15_gram787_run8.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a1)) = box17503_15_gram787_run16 := by decide +kernel

private def box17503_15_gram787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram787_run16.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a8))).map Grid.toRows)
private def box17503_15_gram787_run24 : Option (Grid 11) := box17503_15_gram787_run24Rows.map Grid.ofRows
private theorem box17503_15_gram787_run24_eq : (box17503_15_gram787_run16.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a8)) = box17503_15_gram787_run24 := by decide +kernel

private def box17503_15_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram787_run24.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a28572859184))).map Grid.toRows)
private def box17503_15_gram787_run32 : Option (Grid 11) := box17503_15_gram787_run32Rows.map Grid.ofRows
private theorem box17503_15_gram787_run32_eq : (box17503_15_gram787_run24.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a28572859184)) = box17503_15_gram787_run32 := by decide +kernel

private def box17503_15_gram787_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram787_run32.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a921))).map Grid.toRows)
private def box17503_15_gram787_run40 : Option (Grid 11) := box17503_15_gram787_run40Rows.map Grid.ofRows
private theorem box17503_15_gram787_run40_eq : (box17503_15_gram787_run32.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a921)) = box17503_15_gram787_run40 := by decide +kernel

private def box17503_15_gram787_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram787_run40.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276))).map Grid.toRows)
private def box17503_15_gram787_run48 : Option (Grid 11) := box17503_15_gram787_run48Rows.map Grid.ofRows
private theorem box17503_15_gram787_run48_eq : (box17503_15_gram787_run40.bind (run row17503Orientation.signs 8 0xa92191a0a9402130a920321021a99276)) = box17503_15_gram787_run48 := by decide +kernel

private theorem box17503_15_gram787_run : box17503_15_gram785_right.bind (run row17503Orientation.signs 56 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a197819381a2519031703195a874a871a851a884a7a0879184708387a184a1a081) = box17503_15_gram787_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a197819381a2519031703195a874a871a851a884a7a0879184708387a184a1a081 box17503_15_gram787_run0_eq (run_from_eq row17503Orientation.signs 8 40 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a197819381a2519031703195a874a871a8 box17503_15_gram787_run8_eq (run_from_eq row17503Orientation.signs 8 32 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a1 box17503_15_gram787_run16_eq (run_from_eq row17503Orientation.signs 8 24 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a8 box17503_15_gram787_run24_eq (run_from_eq row17503Orientation.signs 8 16 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a28572859184 box17503_15_gram787_run32_eq (run_from_eq row17503Orientation.signs 8 8 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a921 box17503_15_gram787_run40_eq (box17503_15_gram787_run48_eq))))))

def box17503_15_gram787 : Tree 11 := .close 56 0xa92191a0a9402130a920321021a99276a28572859184905292a19781a251a92184a082a021a095809276a285728591849084918340a19781938184a082a050a884a7a0879184a974918375a174a140a197819381a2519031703195a874a871a851a884a7a0879184708387a184a1a081
private theorem box17503_15_gram787_checked : box17503_15_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram785_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram787_run (by decide +kernel)

def box17503_15_gram785 : Tree 11 := .split 7 0x918393819183918487a384a1a381 8 10 (-41473249224938) box17503_15_gram786 box17503_15_gram787
private theorem box17503_15_gram785_checked : box17503_15_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram783_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram785_run box17503_15_gram785_left_eq box17503_15_gram785_right_eq box17503_15_gram786_checked box17503_15_gram787_checked

def box17503_15_gram783 : Tree 11 := .split 6 0x5183a08153a8a083a3818031 1 10 (90587810997658) box17503_15_gram784 box17503_15_gram785
theorem box17503_15_gram783_checked : box17503_15_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram782_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram783_run box17503_15_gram783_left_eq box17503_15_gram783_right_eq box17503_15_gram784_checked box17503_15_gram785_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
