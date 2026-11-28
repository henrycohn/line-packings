module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram1062_run : box17503_7_gram1061_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1061_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1061_left

private def box17503_7_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1061_left 0 0 8 10 (-20257553397647) false).map Grid.toRows)
private def box17503_7_gram1062_left : Option (Grid 11) := box17503_7_gram1062_leftRows.map Grid.ofRows
private theorem box17503_7_gram1062_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1061_left 0 0 8 10 (-20257553397647) false = box17503_7_gram1062_left := by decide +kernel

private def box17503_7_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1061_left 0 0 8 10 (-20257553397647) true).map Grid.toRows)
private def box17503_7_gram1062_right : Option (Grid 11) := box17503_7_gram1062_rightRows.map Grid.ofRows
private theorem box17503_7_gram1062_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1061_left 0 0 8 10 (-20257553397647) true = box17503_7_gram1062_right := by decide +kernel

private theorem box17503_7_gram1063_run : box17503_7_gram1062_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1062_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1062_left

private def box17503_7_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1062_left 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram1063_left : Option (Grid 11) := box17503_7_gram1063_leftRows.map Grid.ofRows
private theorem box17503_7_gram1063_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1062_left 0 0 1 10 (121628468289456) false = box17503_7_gram1063_left := by decide +kernel

private def box17503_7_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1062_left 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram1063_right : Option (Grid 11) := box17503_7_gram1063_rightRows.map Grid.ofRows
private theorem box17503_7_gram1063_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1062_left 0 0 1 10 (121628468289456) true = box17503_7_gram1063_right := by decide +kernel

private def box17503_7_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1063_left.bind (run row17503Orientation.signs 5 0x903191a440a1a9819381))).map Grid.toRows)
private def box17503_7_gram1064_run0 : Option (Grid 11) := box17503_7_gram1064_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1064_run0_eq : (box17503_7_gram1063_left.bind (run row17503Orientation.signs 5 0x903191a440a1a9819381)) = box17503_7_gram1064_run0 := by decide +kernel

private theorem box17503_7_gram1064_run : box17503_7_gram1063_left.bind (run row17503Orientation.signs 5 0x903191a440a1a9819381) = box17503_7_gram1064_run0 :=
  box17503_7_gram1064_run0_eq

private def box17503_7_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1064_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1064_left : Option (Grid 11) := box17503_7_gram1064_leftRows.map Grid.ofRows
private theorem box17503_7_gram1064_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1064_run0 0 0 1 8 (123978338667382) false = box17503_7_gram1064_left := by decide +kernel

private def box17503_7_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1064_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1064_right : Option (Grid 11) := box17503_7_gram1064_rightRows.map Grid.ofRows
private theorem box17503_7_gram1064_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1064_run0 0 0 1 8 (123978338667382) true = box17503_7_gram1064_right := by decide +kernel

private def box17503_7_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1064_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_7_gram1065_run0 : Option (Grid 11) := box17503_7_gram1065_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1065_run0_eq : (box17503_7_gram1064_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_7_gram1065_run0 := by decide +kernel

private theorem box17503_7_gram1065_run : box17503_7_gram1064_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_7_gram1065_run0 :=
  box17503_7_gram1065_run0_eq

def box17503_7_gram1065 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_7_gram1065_checked : box17503_7_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1064_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1065_run (by decide +kernel)

private def box17503_7_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1064_right.bind (run row17503Orientation.signs 5 0x518353a884a1a3818031))).map Grid.toRows)
private def box17503_7_gram1066_run0 : Option (Grid 11) := box17503_7_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1066_run0_eq : (box17503_7_gram1064_right.bind (run row17503Orientation.signs 5 0x518353a884a1a3818031)) = box17503_7_gram1066_run0 := by decide +kernel

private theorem box17503_7_gram1066_run : box17503_7_gram1064_right.bind (run row17503Orientation.signs 5 0x518353a884a1a3818031) = box17503_7_gram1066_run0 :=
  box17503_7_gram1066_run0_eq

private def box17503_7_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1066_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1066_left : Option (Grid 11) := box17503_7_gram1066_leftRows.map Grid.ofRows
private theorem box17503_7_gram1066_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1066_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1066_left := by decide +kernel

private def box17503_7_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1066_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1066_right : Option (Grid 11) := box17503_7_gram1066_rightRows.map Grid.ofRows
private theorem box17503_7_gram1066_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1066_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1066_right := by decide +kernel

private def box17503_7_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1066_left.bind (run row17503Orientation.signs 8 0x907690846073976292a1a98197814081a871a251725187318031703184a0215075a850a8a1875187a08771837083817387a175a175a871a851a8918487a34081))).map Grid.toRows)
private def box17503_7_gram1067_run0 : Option (Grid 11) := box17503_7_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1067_run0_eq : (box17503_7_gram1066_left.bind (run row17503Orientation.signs 8 0x907690846073976292a1a98197814081a871a251725187318031703184a0215075a850a8a1875187a08771837083817387a175a175a871a851a8918487a34081)) = box17503_7_gram1067_run0 := by decide +kernel

private def box17503_7_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1067_run0.bind (run row17503Orientation.signs 8 0x907690846073976292a1a98197814081a871a251725187318031703184a0215075a850a8a1875187a087718370838173))).map Grid.toRows)
private def box17503_7_gram1067_run8 : Option (Grid 11) := box17503_7_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1067_run8_eq : (box17503_7_gram1067_run0.bind (run row17503Orientation.signs 8 0x907690846073976292a1a98197814081a871a251725187318031703184a0215075a850a8a1875187a087718370838173)) = box17503_7_gram1067_run8 := by decide +kernel

private def box17503_7_gram1067_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1067_run8.bind (run row17503Orientation.signs 8 0x907690846073976292a1a98197814081a871a251725187318031703184a02150))).map Grid.toRows)
private def box17503_7_gram1067_run16 : Option (Grid 11) := box17503_7_gram1067_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1067_run16_eq : (box17503_7_gram1067_run8.bind (run row17503Orientation.signs 8 0x907690846073976292a1a98197814081a871a251725187318031703184a02150)) = box17503_7_gram1067_run16 := by decide +kernel

private def box17503_7_gram1067_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1067_run16.bind (run row17503Orientation.signs 8 0x907690846073976292a1a98197814081))).map Grid.toRows)
private def box17503_7_gram1067_run24 : Option (Grid 11) := box17503_7_gram1067_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1067_run24_eq : (box17503_7_gram1067_run16.bind (run row17503Orientation.signs 8 0x907690846073976292a1a98197814081)) = box17503_7_gram1067_run24 := by decide +kernel

private theorem box17503_7_gram1067_run : box17503_7_gram1066_left.bind (run row17503Orientation.signs 32 0x907690846073976292a1a98197814081a871a251725187318031703184a0215075a850a8a1875187a08771837083817387a175a175a871a851a8918487a34081) = box17503_7_gram1067_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x907690846073976292a1a98197814081a871a251725187318031703184a0215075a850a8a1875187a08771837083817387a175a175a871a851a8918487a34081 box17503_7_gram1067_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x907690846073976292a1a98197814081a871a251725187318031703184a0215075a850a8a1875187a087718370838173 box17503_7_gram1067_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x907690846073976292a1a98197814081a871a251725187318031703184a02150 box17503_7_gram1067_run16_eq (box17503_7_gram1067_run24_eq)))

def box17503_7_gram1067 : Tree 11 := .close 32 0x907690846073976292a1a98197814081a871a251725187318031703184a0215075a850a8a1875187a08771837083817387a175a175a871a851a8918487a34081
private theorem box17503_7_gram1067_checked : box17503_7_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1066_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1067_run (by decide +kernel)

private def box17503_7_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1066_right.bind (run row17503Orientation.signs 3 0x817387a187a3))).map Grid.toRows)
private def box17503_7_gram1068_run0 : Option (Grid 11) := box17503_7_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1068_run0_eq : (box17503_7_gram1066_right.bind (run row17503Orientation.signs 3 0x817387a187a3)) = box17503_7_gram1068_run0 := by decide +kernel

private theorem box17503_7_gram1068_run : box17503_7_gram1066_right.bind (run row17503Orientation.signs 3 0x817387a187a3) = box17503_7_gram1068_run0 :=
  box17503_7_gram1068_run0_eq

def box17503_7_gram1068 : Tree 11 := .close 3 0x817387a187a3
private theorem box17503_7_gram1068_checked : box17503_7_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1066_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1068_run (by decide +kernel)

def box17503_7_gram1066 : Tree 11 := .split 5 0x518353a884a1a3818031 8 10 (-32928917759124) box17503_7_gram1067 box17503_7_gram1068
private theorem box17503_7_gram1066_checked : box17503_7_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1064_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1066_run box17503_7_gram1066_left_eq box17503_7_gram1066_right_eq box17503_7_gram1067_checked box17503_7_gram1068_checked

def box17503_7_gram1064 : Tree 11 := .split 5 0x903191a440a1a9819381 1 8 (123978338667382) box17503_7_gram1065 box17503_7_gram1066
private theorem box17503_7_gram1064_checked : box17503_7_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1063_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1064_run box17503_7_gram1064_left_eq box17503_7_gram1064_right_eq box17503_7_gram1065_checked box17503_7_gram1066_checked

private def box17503_7_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1063_right.bind (run row17503Orientation.signs 4 0x51a4918484a1a041))).map Grid.toRows)
private def box17503_7_gram1069_run0 : Option (Grid 11) := box17503_7_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1069_run0_eq : (box17503_7_gram1063_right.bind (run row17503Orientation.signs 4 0x51a4918484a1a041)) = box17503_7_gram1069_run0 := by decide +kernel

private theorem box17503_7_gram1069_run : box17503_7_gram1063_right.bind (run row17503Orientation.signs 4 0x51a4918484a1a041) = box17503_7_gram1069_run0 :=
  box17503_7_gram1069_run0_eq

private def box17503_7_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1069_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1069_left : Option (Grid 11) := box17503_7_gram1069_leftRows.map Grid.ofRows
private theorem box17503_7_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1069_run0 0 0 1 8 (123978338667382) false = box17503_7_gram1069_left := by decide +kernel

private def box17503_7_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1069_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1069_right : Option (Grid 11) := box17503_7_gram1069_rightRows.map Grid.ofRows
private theorem box17503_7_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1069_run0 0 0 1 8 (123978338667382) true = box17503_7_gram1069_right := by decide +kernel

private def box17503_7_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1069_left.bind (run row17503Orientation.signs 8 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a021303210a2859381408184a082a021a0a25050a891a4a981a381a08140818031))).map Grid.toRows)
private def box17503_7_gram1070_run0 : Option (Grid 11) := box17503_7_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1070_run0_eq : (box17503_7_gram1069_left.bind (run row17503Orientation.signs 8 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a021303210a2859381408184a082a021a0a25050a891a4a981a381a08140818031)) = box17503_7_gram1070_run0 := by decide +kernel

private def box17503_7_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1070_run0.bind (run row17503Orientation.signs 8 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a021303210a2859381408184a082a021a0))).map Grid.toRows)
private def box17503_7_gram1070_run8 : Option (Grid 11) := box17503_7_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1070_run8_eq : (box17503_7_gram1070_run0.bind (run row17503Orientation.signs 8 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a021303210a2859381408184a082a021a0)) = box17503_7_gram1070_run8 := by decide +kernel

private def box17503_7_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1070_run8.bind (run row17503Orientation.signs 8 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a0))).map Grid.toRows)
private def box17503_7_gram1070_run16 : Option (Grid 11) := box17503_7_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1070_run16_eq : (box17503_7_gram1070_run8.bind (run row17503Orientation.signs 8 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a0)) = box17503_7_gram1070_run16 := by decide +kernel

private def box17503_7_gram1070_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1070_run16.bind (run row17503Orientation.signs 8 0x92719761726121306120321060a86198219386928652923182a0))).map Grid.toRows)
private def box17503_7_gram1070_run24 : Option (Grid 11) := box17503_7_gram1070_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1070_run24_eq : (box17503_7_gram1070_run16.bind (run row17503Orientation.signs 8 0x92719761726121306120321060a86198219386928652923182a0)) = box17503_7_gram1070_run24 := by decide +kernel

private def box17503_7_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1070_run24.bind (run row17503Orientation.signs 5 0x92719761726121306120))).map Grid.toRows)
private def box17503_7_gram1070_run32 : Option (Grid 11) := box17503_7_gram1070_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1070_run32_eq : (box17503_7_gram1070_run24.bind (run row17503Orientation.signs 5 0x92719761726121306120)) = box17503_7_gram1070_run32 := by decide +kernel

private theorem box17503_7_gram1070_run : box17503_7_gram1069_left.bind (run row17503Orientation.signs 37 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a021303210a2859381408184a082a021a0a25050a891a4a981a381a08140818031) = box17503_7_gram1070_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a021303210a2859381408184a082a021a0a25050a891a4a981a381a08140818031 box17503_7_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a021303210a2859381408184a082a021a0 box17503_7_gram1070_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a0 box17503_7_gram1070_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x92719761726121306120321060a86198219386928652923182a0 box17503_7_gram1070_run24_eq (box17503_7_gram1070_run32_eq))))

def box17503_7_gram1070 : Tree 11 := .close 37 0x92719761726121306120321060a86198219386928652923182a032a02130321021a8a285918484a082a021303210a2859381408184a082a021a0a25050a891a4a981a381a08140818031
private theorem box17503_7_gram1070_checked : box17503_7_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1069_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1070_run (by decide +kernel)

private def box17503_7_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1069_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031))).map Grid.toRows)
private def box17503_7_gram1071_run0 : Option (Grid 11) := box17503_7_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1071_run0_eq : (box17503_7_gram1069_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031)) = box17503_7_gram1071_run0 := by decide +kernel

private theorem box17503_7_gram1071_run : box17503_7_gram1069_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031) = box17503_7_gram1071_run0 :=
  box17503_7_gram1071_run0_eq

private def box17503_7_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1071_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram1071_left : Option (Grid 11) := box17503_7_gram1071_leftRows.map Grid.ofRows
private theorem box17503_7_gram1071_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1071_run0 0 0 1 10 (134299832650932) false = box17503_7_gram1071_left := by decide +kernel

private def box17503_7_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1071_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram1071_right : Option (Grid 11) := box17503_7_gram1071_rightRows.map Grid.ofRows
private theorem box17503_7_gram1071_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1071_run0 0 0 1 10 (134299832650932) true = box17503_7_gram1071_right := by decide +kernel

private def box17503_7_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1071_left.bind (run row17503Orientation.signs 8 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a042a0a28582a0a285938182a09580918490844381a25184a051a850a840a1a081))).map Grid.toRows)
private def box17503_7_gram1072_run0 : Option (Grid 11) := box17503_7_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1072_run0_eq : (box17503_7_gram1071_left.bind (run row17503Orientation.signs 8 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a042a0a28582a0a285938182a09580918490844381a25184a051a850a840a1a081)) = box17503_7_gram1072_run0 := by decide +kernel

private def box17503_7_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1072_run0.bind (run row17503Orientation.signs 8 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a042a0a28582a0a285938182a095809184))).map Grid.toRows)
private def box17503_7_gram1072_run8 : Option (Grid 11) := box17503_7_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1072_run8_eq : (box17503_7_gram1072_run0.bind (run row17503Orientation.signs 8 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a042a0a28582a0a285938182a095809184)) = box17503_7_gram1072_run8 := by decide +kernel

private def box17503_7_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1072_run8.bind (run row17503Orientation.signs 8 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a0))).map Grid.toRows)
private def box17503_7_gram1072_run16 : Option (Grid 11) := box17503_7_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1072_run16_eq : (box17503_7_gram1072_run8.bind (run row17503Orientation.signs 8 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a0)) = box17503_7_gram1072_run16 := by decide +kernel

private def box17503_7_gram1072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1072_run16.bind (run row17503Orientation.signs 8 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982))).map Grid.toRows)
private def box17503_7_gram1072_run24 : Option (Grid 11) := box17503_7_gram1072_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1072_run24_eq : (box17503_7_gram1072_run16.bind (run row17503Orientation.signs 8 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982)) = box17503_7_gram1072_run24 := by decide +kernel

private def box17503_7_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1072_run24.bind (run row17503Orientation.signs 7 0x93212130321091a421a442939231))).map Grid.toRows)
private def box17503_7_gram1072_run32 : Option (Grid 11) := box17503_7_gram1072_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1072_run32_eq : (box17503_7_gram1072_run24.bind (run row17503Orientation.signs 7 0x93212130321091a421a442939231)) = box17503_7_gram1072_run32 := by decide +kernel

private theorem box17503_7_gram1072_run : box17503_7_gram1071_left.bind (run row17503Orientation.signs 39 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a042a0a28582a0a285938182a09580918490844381a25184a051a850a840a1a081) = box17503_7_gram1072_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a042a0a28582a0a285938182a09580918490844381a25184a051a850a840a1a081 box17503_7_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a042a0a28582a0a285938182a095809184 box17503_7_gram1072_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a0 box17503_7_gram1072_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982 box17503_7_gram1072_run24_eq (box17503_7_gram1072_run32_eq))))

def box17503_7_gram1072 : Tree 11 := .close 39 0x93212130321091a421a442939231a92121a032404298a28591a421a4a982923182a021a032404298a285928582a042a0a28582a0a285938182a09580918490844381a25184a051a850a840a1a081
private theorem box17503_7_gram1072_checked : box17503_7_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1071_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1072_run (by decide +kernel)

private def box17503_7_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1071_right.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0a28582a09580a285938182a0918490844381a25184a051a850a851a440a1a041))).map Grid.toRows)
private def box17503_7_gram1073_run0 : Option (Grid 11) := box17503_7_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1073_run0_eq : (box17503_7_gram1071_right.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0a28582a09580a285938182a0918490844381a25184a051a850a851a440a1a041)) = box17503_7_gram1073_run0 := by decide +kernel

private def box17503_7_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1073_run0.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0a28582a09580a285938182a091849084))).map Grid.toRows)
private def box17503_7_gram1073_run8 : Option (Grid 11) := box17503_7_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1073_run8_eq : (box17503_7_gram1073_run0.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0a28582a09580a285938182a091849084)) = box17503_7_gram1073_run8 := by decide +kernel

private def box17503_7_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1073_run8.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0))).map Grid.toRows)
private def box17503_7_gram1073_run16 : Option (Grid 11) := box17503_7_gram1073_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1073_run16_eq : (box17503_7_gram1073_run8.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0)) = box17503_7_gram1073_run16 := by decide +kernel

private def box17503_7_gram1073_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1073_run16.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a0))).map Grid.toRows)
private def box17503_7_gram1073_run24 : Option (Grid 11) := box17503_7_gram1073_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1073_run24_eq : (box17503_7_gram1073_run16.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a0)) = box17503_7_gram1073_run24 := by decide +kernel

private def box17503_7_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1073_run24.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a0))).map Grid.toRows)
private def box17503_7_gram1073_run32 : Option (Grid 11) := box17503_7_gram1073_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1073_run32_eq : (box17503_7_gram1073_run24.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92121a0)) = box17503_7_gram1073_run32 := by decide +kernel

private def box17503_7_gram1073_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1073_run32.bind (run row17503Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box17503_7_gram1073_run40 : Option (Grid 11) := box17503_7_gram1073_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1073_run40_eq : (box17503_7_gram1073_run32.bind (run row17503Orientation.signs 2 0x93212130)) = box17503_7_gram1073_run40 := by decide +kernel

private theorem box17503_7_gram1073_run : box17503_7_gram1071_right.bind (run row17503Orientation.signs 42 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0a28582a09580a285938182a0918490844381a25184a051a850a851a440a1a041) = box17503_7_gram1073_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0a28582a09580a285938182a0918490844381a25184a051a850a851a440a1a041 box17503_7_gram1073_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0a28582a09580a285938182a091849084 box17503_7_gram1073_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0 box17503_7_gram1073_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a0 box17503_7_gram1073_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x93212130321091a421a4429393819231a92121a0 box17503_7_gram1073_run32_eq (box17503_7_gram1073_run40_eq)))))

def box17503_7_gram1073 : Tree 11 := .close 42 0x93212130321091a421a4429393819231a92121a032404298a28591a421a4a982923182a021a0324032a84298a285928582a042a0a28582a09580a285938182a0918490844381a25184a051a850a851a440a1a041
private theorem box17503_7_gram1073_checked : box17503_7_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1071_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1073_run (by decide +kernel)

def box17503_7_gram1071 : Tree 11 := .split 6 0x9031918484a19381a0818031 1 10 (134299832650932) box17503_7_gram1072 box17503_7_gram1073
private theorem box17503_7_gram1071_checked : box17503_7_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1069_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1071_run box17503_7_gram1071_left_eq box17503_7_gram1071_right_eq box17503_7_gram1072_checked box17503_7_gram1073_checked

def box17503_7_gram1069 : Tree 11 := .split 4 0x51a4918484a1a041 1 8 (123978338667382) box17503_7_gram1070 box17503_7_gram1071
private theorem box17503_7_gram1069_checked : box17503_7_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1063_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1069_run box17503_7_gram1069_left_eq box17503_7_gram1069_right_eq box17503_7_gram1070_checked box17503_7_gram1071_checked

def box17503_7_gram1063 : Tree 11 := .split 0 0x0 1 10 (121628468289456) box17503_7_gram1064 box17503_7_gram1069
private theorem box17503_7_gram1063_checked : box17503_7_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1062_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1063_run box17503_7_gram1063_left_eq box17503_7_gram1063_right_eq box17503_7_gram1064_checked box17503_7_gram1069_checked

private theorem box17503_7_gram1074_run : box17503_7_gram1062_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1062_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1062_right

private def box17503_7_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1062_right 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram1074_left : Option (Grid 11) := box17503_7_gram1074_leftRows.map Grid.ofRows
private theorem box17503_7_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1062_right 0 0 1 10 (121628468289456) false = box17503_7_gram1074_left := by decide +kernel

private def box17503_7_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1062_right 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram1074_right : Option (Grid 11) := box17503_7_gram1074_rightRows.map Grid.ofRows
private theorem box17503_7_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1062_right 0 0 1 10 (121628468289456) true = box17503_7_gram1074_right := by decide +kernel

private def box17503_7_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1074_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram1075_run0 : Option (Grid 11) := box17503_7_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1075_run0_eq : (box17503_7_gram1074_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram1075_run0 := by decide +kernel

private theorem box17503_7_gram1075_run : box17503_7_gram1074_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram1075_run0 :=
  box17503_7_gram1075_run0_eq

def box17503_7_gram1075 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram1075_checked : box17503_7_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1074_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1075_run (by decide +kernel)

private def box17503_7_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1074_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_7_gram1076_run0 : Option (Grid 11) := box17503_7_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1076_run0_eq : (box17503_7_gram1074_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram1076_run0 := by decide +kernel

private theorem box17503_7_gram1076_run : box17503_7_gram1074_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram1076_run0 :=
  box17503_7_gram1076_run0_eq

private def box17503_7_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1076_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1076_left : Option (Grid 11) := box17503_7_gram1076_leftRows.map Grid.ofRows
private theorem box17503_7_gram1076_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1076_run0 0 0 1 8 (123978338667382) false = box17503_7_gram1076_left := by decide +kernel

private def box17503_7_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1076_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1076_right : Option (Grid 11) := box17503_7_gram1076_rightRows.map Grid.ofRows
private theorem box17503_7_gram1076_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1076_run0 0 0 1 8 (123978338667382) true = box17503_7_gram1076_right := by decide +kernel

private def box17503_7_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1076_left.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a081))).map Grid.toRows)
private def box17503_7_gram1077_run0 : Option (Grid 11) := box17503_7_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1077_run0_eq : (box17503_7_gram1076_left.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a081)) = box17503_7_gram1077_run0 := by decide +kernel

private def box17503_7_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1077_run0.bind (run row17503Orientation.signs 8 0x60736392609290629231903121303210))).map Grid.toRows)
private def box17503_7_gram1077_run8 : Option (Grid 11) := box17503_7_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1077_run8_eq : (box17503_7_gram1077_run0.bind (run row17503Orientation.signs 8 0x60736392609290629231903121303210)) = box17503_7_gram1077_run8 := by decide +kernel

private theorem box17503_7_gram1077_run : box17503_7_gram1076_left.bind (run row17503Orientation.signs 16 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a081) = box17503_7_gram1077_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a081 box17503_7_gram1077_run0_eq (box17503_7_gram1077_run8_eq)

def box17503_7_gram1077 : Tree 11 := .close 16 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a081
private theorem box17503_7_gram1077_checked : box17503_7_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1076_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1077_run (by decide +kernel)

private def box17503_7_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1076_right.bind (run row17503Orientation.signs 5 0x408140314381a0818031))).map Grid.toRows)
private def box17503_7_gram1078_run0 : Option (Grid 11) := box17503_7_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1078_run0_eq : (box17503_7_gram1076_right.bind (run row17503Orientation.signs 5 0x408140314381a0818031)) = box17503_7_gram1078_run0 := by decide +kernel

private theorem box17503_7_gram1078_run : box17503_7_gram1076_right.bind (run row17503Orientation.signs 5 0x408140314381a0818031) = box17503_7_gram1078_run0 :=
  box17503_7_gram1078_run0_eq

private def box17503_7_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1078_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram1078_left : Option (Grid 11) := box17503_7_gram1078_leftRows.map Grid.ofRows
private theorem box17503_7_gram1078_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1078_run0 0 0 1 10 (134299832650932) false = box17503_7_gram1078_left := by decide +kernel

private def box17503_7_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1078_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram1078_right : Option (Grid 11) := box17503_7_gram1078_rightRows.map Grid.ofRows
private theorem box17503_7_gram1078_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1078_run0 0 0 1 10 (134299832650932) true = box17503_7_gram1078_right := by decide +kernel

private def box17503_7_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1078_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_7_gram1079_run0 : Option (Grid 11) := box17503_7_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1079_run0_eq : (box17503_7_gram1078_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_7_gram1079_run0 := by decide +kernel

private theorem box17503_7_gram1079_run : box17503_7_gram1078_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_7_gram1079_run0 :=
  box17503_7_gram1079_run0_eq

def box17503_7_gram1079 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_7_gram1079_checked : box17503_7_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1078_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1079_run (by decide +kernel)

private def box17503_7_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1078_right.bind (run row17503Orientation.signs 8 0x4398918487a39381a341403184a043109184403184a043104398403184a04310403143104398403184a043104031439884a04031439884a04031438184a0a380a041))).map Grid.toRows)
private def box17503_7_gram1080_run0 : Option (Grid 11) := box17503_7_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1080_run0_eq : (box17503_7_gram1078_right.bind (run row17503Orientation.signs 8 0x4398918487a39381a341403184a043109184403184a043104398403184a04310403143104398403184a043104031439884a04031439884a04031438184a0a380a041)) = box17503_7_gram1080_run0 := by decide +kernel

private def box17503_7_gram1080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1080_run0.bind (run row17503Orientation.signs 8 0x4398918487a39381a341403184a043109184403184a043104398403184a04310403143104398403184a043104031439884a0))).map Grid.toRows)
private def box17503_7_gram1080_run8 : Option (Grid 11) := box17503_7_gram1080_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1080_run8_eq : (box17503_7_gram1080_run0.bind (run row17503Orientation.signs 8 0x4398918487a39381a341403184a043109184403184a043104398403184a04310403143104398403184a043104031439884a0)) = box17503_7_gram1080_run8 := by decide +kernel

private def box17503_7_gram1080_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1080_run8.bind (run row17503Orientation.signs 8 0x4398918487a39381a341403184a043109184403184a043104398403184a043104031))).map Grid.toRows)
private def box17503_7_gram1080_run16 : Option (Grid 11) := box17503_7_gram1080_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1080_run16_eq : (box17503_7_gram1080_run8.bind (run row17503Orientation.signs 8 0x4398918487a39381a341403184a043109184403184a043104398403184a043104031)) = box17503_7_gram1080_run16 := by decide +kernel

private def box17503_7_gram1080_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1080_run16.bind (run row17503Orientation.signs 8 0x4398918487a39381a341403184a043109184))).map Grid.toRows)
private def box17503_7_gram1080_run24 : Option (Grid 11) := box17503_7_gram1080_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1080_run24_eq : (box17503_7_gram1080_run16.bind (run row17503Orientation.signs 8 0x4398918487a39381a341403184a043109184)) = box17503_7_gram1080_run24 := by decide +kernel

private def box17503_7_gram1080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1080_run24.bind (run row17503Orientation.signs 1 0x4398))).map Grid.toRows)
private def box17503_7_gram1080_run32 : Option (Grid 11) := box17503_7_gram1080_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1080_run32_eq : (box17503_7_gram1080_run24.bind (run row17503Orientation.signs 1 0x4398)) = box17503_7_gram1080_run32 := by decide +kernel

private theorem box17503_7_gram1080_run : box17503_7_gram1078_right.bind (run row17503Orientation.signs 33 0x4398918487a39381a341403184a043109184403184a043104398403184a04310403143104398403184a043104031439884a04031439884a04031438184a0a380a041) = box17503_7_gram1080_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4398918487a39381a341403184a043109184403184a043104398403184a04310403143104398403184a043104031439884a04031439884a04031438184a0a380a041 box17503_7_gram1080_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4398918487a39381a341403184a043109184403184a043104398403184a04310403143104398403184a043104031439884a0 box17503_7_gram1080_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4398918487a39381a341403184a043109184403184a043104398403184a043104031 box17503_7_gram1080_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4398918487a39381a341403184a043109184 box17503_7_gram1080_run24_eq (box17503_7_gram1080_run32_eq))))

private def box17503_7_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1080_run32 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1080_left : Option (Grid 11) := box17503_7_gram1080_leftRows.map Grid.ofRows
private theorem box17503_7_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1080_run32 0 0 8 10 (-7586189036171) false = box17503_7_gram1080_left := by decide +kernel

private def box17503_7_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1080_run32 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1080_right : Option (Grid 11) := box17503_7_gram1080_rightRows.map Grid.ofRows
private theorem box17503_7_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1080_run32 0 0 8 10 (-7586189036171) true = box17503_7_gram1080_right := by decide +kernel

private def box17503_7_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1080_left.bind (run row17503Orientation.signs 8 0x5420429882a742a772969276a285978174819271403182a042a0a2507230431054a871a870a850a843987296a2859184978387a193819231403184a04310))).map Grid.toRows)
private def box17503_7_gram1081_run0 : Option (Grid 11) := box17503_7_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1081_run0_eq : (box17503_7_gram1080_left.bind (run row17503Orientation.signs 8 0x5420429882a742a772969276a285978174819271403182a042a0a2507230431054a871a870a850a843987296a2859184978387a193819231403184a04310)) = box17503_7_gram1081_run0 := by decide +kernel

private def box17503_7_gram1081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1081_run0.bind (run row17503Orientation.signs 8 0x5420429882a742a772969276a285978174819271403182a042a0a2507230431054a871a870a850a843987296a285))).map Grid.toRows)
private def box17503_7_gram1081_run8 : Option (Grid 11) := box17503_7_gram1081_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1081_run8_eq : (box17503_7_gram1081_run0.bind (run row17503Orientation.signs 8 0x5420429882a742a772969276a285978174819271403182a042a0a2507230431054a871a870a850a843987296a285)) = box17503_7_gram1081_run8 := by decide +kernel

private def box17503_7_gram1081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1081_run8.bind (run row17503Orientation.signs 8 0x5420429882a742a772969276a285978174819271403182a042a0a2507230))).map Grid.toRows)
private def box17503_7_gram1081_run16 : Option (Grid 11) := box17503_7_gram1081_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1081_run16_eq : (box17503_7_gram1081_run8.bind (run row17503Orientation.signs 8 0x5420429882a742a772969276a285978174819271403182a042a0a2507230)) = box17503_7_gram1081_run16 := by decide +kernel

private def box17503_7_gram1081_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1081_run16.bind (run row17503Orientation.signs 7 0x5420429882a742a772969276a285))).map Grid.toRows)
private def box17503_7_gram1081_run24 : Option (Grid 11) := box17503_7_gram1081_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1081_run24_eq : (box17503_7_gram1081_run16.bind (run row17503Orientation.signs 7 0x5420429882a742a772969276a285)) = box17503_7_gram1081_run24 := by decide +kernel

private theorem box17503_7_gram1081_run : box17503_7_gram1080_left.bind (run row17503Orientation.signs 31 0x5420429882a742a772969276a285978174819271403182a042a0a2507230431054a871a870a850a843987296a2859184978387a193819231403184a04310) = box17503_7_gram1081_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x5420429882a742a772969276a285978174819271403182a042a0a2507230431054a871a870a850a843987296a2859184978387a193819231403184a04310 box17503_7_gram1081_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x5420429882a742a772969276a285978174819271403182a042a0a2507230431054a871a870a850a843987296a285 box17503_7_gram1081_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x5420429882a742a772969276a285978174819271403182a042a0a2507230 box17503_7_gram1081_run16_eq (box17503_7_gram1081_run24_eq)))

def box17503_7_gram1081 : Tree 11 := .close 31 0x5420429882a742a772969276a285978174819271403182a042a0a2507230431054a871a870a850a843987296a2859184978387a193819231403184a04310
private theorem box17503_7_gram1081_checked : box17503_7_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1080_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1081_run (by decide +kernel)

private def box17503_7_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1080_right.bind (run row17503Orientation.signs 8 0x932121303210218772969184978387a19381923184a021a0a285918487a3a081a34184a0))).map Grid.toRows)
private def box17503_7_gram1082_run0 : Option (Grid 11) := box17503_7_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1082_run0_eq : (box17503_7_gram1080_right.bind (run row17503Orientation.signs 8 0x932121303210218772969184978387a19381923184a021a0a285918487a3a081a34184a0)) = box17503_7_gram1082_run0 := by decide +kernel

private def box17503_7_gram1082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1082_run0.bind (run row17503Orientation.signs 8 0x932121303210218772969184978387a193819231))).map Grid.toRows)
private def box17503_7_gram1082_run8 : Option (Grid 11) := box17503_7_gram1082_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1082_run8_eq : (box17503_7_gram1082_run0.bind (run row17503Orientation.signs 8 0x932121303210218772969184978387a193819231)) = box17503_7_gram1082_run8 := by decide +kernel

private def box17503_7_gram1082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1082_run8.bind (run row17503Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box17503_7_gram1082_run16 : Option (Grid 11) := box17503_7_gram1082_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1082_run16_eq : (box17503_7_gram1082_run8.bind (run row17503Orientation.signs 2 0x93212130)) = box17503_7_gram1082_run16 := by decide +kernel

private theorem box17503_7_gram1082_run : box17503_7_gram1080_right.bind (run row17503Orientation.signs 18 0x932121303210218772969184978387a19381923184a021a0a285918487a3a081a34184a0) = box17503_7_gram1082_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x932121303210218772969184978387a19381923184a021a0a285918487a3a081a34184a0 box17503_7_gram1082_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x932121303210218772969184978387a193819231 box17503_7_gram1082_run8_eq (box17503_7_gram1082_run16_eq))

def box17503_7_gram1082 : Tree 11 := .close 18 0x932121303210218772969184978387a19381923184a021a0a285918487a3a081a34184a0
private theorem box17503_7_gram1082_checked : box17503_7_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1080_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1082_run (by decide +kernel)

def box17503_7_gram1080 : Tree 11 := .split 33 0x4398918487a39381a341403184a043109184403184a043104398403184a04310403143104398403184a043104031439884a04031439884a04031438184a0a380a041 8 10 (-7586189036171) box17503_7_gram1081 box17503_7_gram1082
private theorem box17503_7_gram1080_checked : box17503_7_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1078_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1080_run box17503_7_gram1080_left_eq box17503_7_gram1080_right_eq box17503_7_gram1081_checked box17503_7_gram1082_checked

def box17503_7_gram1078 : Tree 11 := .split 5 0x408140314381a0818031 1 10 (134299832650932) box17503_7_gram1079 box17503_7_gram1080
private theorem box17503_7_gram1078_checked : box17503_7_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1076_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1078_run box17503_7_gram1078_left_eq box17503_7_gram1078_right_eq box17503_7_gram1079_checked box17503_7_gram1080_checked

def box17503_7_gram1076 : Tree 11 := .split 1 0xa041 1 8 (123978338667382) box17503_7_gram1077 box17503_7_gram1078
private theorem box17503_7_gram1076_checked : box17503_7_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1074_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1076_run box17503_7_gram1076_left_eq box17503_7_gram1076_right_eq box17503_7_gram1077_checked box17503_7_gram1078_checked

def box17503_7_gram1074 : Tree 11 := .split 0 0x0 1 10 (121628468289456) box17503_7_gram1075 box17503_7_gram1076
private theorem box17503_7_gram1074_checked : box17503_7_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1062_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1074_run box17503_7_gram1074_left_eq box17503_7_gram1074_right_eq box17503_7_gram1075_checked box17503_7_gram1076_checked

def box17503_7_gram1062 : Tree 11 := .split 0 0x0 8 10 (-20257553397647) box17503_7_gram1063 box17503_7_gram1074
theorem box17503_7_gram1062_checked : box17503_7_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1061_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1062_run box17503_7_gram1062_left_eq box17503_7_gram1062_right_eq box17503_7_gram1063_checked box17503_7_gram1074_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
