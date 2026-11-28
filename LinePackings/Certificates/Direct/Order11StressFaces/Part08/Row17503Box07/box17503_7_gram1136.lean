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
private def box17503_7_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1135_left.bind (run row17503Orientation.signs 3 0x84a554a151a8))).map Grid.toRows)
private def box17503_7_gram1136_run0 : Option (Grid 11) := box17503_7_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1136_run0_eq : (box17503_7_gram1135_left.bind (run row17503Orientation.signs 3 0x84a554a151a8)) = box17503_7_gram1136_run0 := by decide +kernel

private theorem box17503_7_gram1136_run : box17503_7_gram1135_left.bind (run row17503Orientation.signs 3 0x84a554a151a8) = box17503_7_gram1136_run0 :=
  box17503_7_gram1136_run0_eq

private def box17503_7_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1136_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1136_left : Option (Grid 11) := box17503_7_gram1136_leftRows.map Grid.ofRows
private theorem box17503_7_gram1136_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1136_run0 0 0 1 8 (173097215861337) false = box17503_7_gram1136_left := by decide +kernel

private def box17503_7_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1136_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1136_right : Option (Grid 11) := box17503_7_gram1136_rightRows.map Grid.ofRows
private theorem box17503_7_gram1136_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1136_run0 0 0 1 8 (173097215861337) true = box17503_7_gram1136_right := by decide +kernel

private def box17503_7_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1136_left.bind (run row17503Orientation.signs 7 0x5183938153a8918484a1a3818031))).map Grid.toRows)
private def box17503_7_gram1137_run0 : Option (Grid 11) := box17503_7_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1137_run0_eq : (box17503_7_gram1136_left.bind (run row17503Orientation.signs 7 0x5183938153a8918484a1a3818031)) = box17503_7_gram1137_run0 := by decide +kernel

private theorem box17503_7_gram1137_run : box17503_7_gram1136_left.bind (run row17503Orientation.signs 7 0x5183938153a8918484a1a3818031) = box17503_7_gram1137_run0 :=
  box17503_7_gram1137_run0_eq

private def box17503_7_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1137_run0 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1137_left : Option (Grid 11) := box17503_7_gram1137_leftRows.map Grid.ofRows
private theorem box17503_7_gram1137_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1137_run0 0 0 8 10 (-7586189036171) false = box17503_7_gram1137_left := by decide +kernel

private def box17503_7_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1137_run0 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1137_right : Option (Grid 11) := box17503_7_gram1137_rightRows.map Grid.ofRows
private theorem box17503_7_gram1137_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1137_run0 0 0 8 10 (-7586189036171) true = box17503_7_gram1137_right := by decide +kernel

private def box17503_7_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1137_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a850a881a7a187a08791837083817387a17451a25154a871a851a8a28587a3a381))).map Grid.toRows)
private def box17503_7_gram1138_run0 : Option (Grid 11) := box17503_7_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1138_run0_eq : (box17503_7_gram1137_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a850a881a7a187a08791837083817387a17451a25154a871a851a8a28587a3a381)) = box17503_7_gram1138_run0 := by decide +kernel

private def box17503_7_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1138_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a850a881a7a187a08791837083817387a1))).map Grid.toRows)
private def box17503_7_gram1138_run8 : Option (Grid 11) := box17503_7_gram1138_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1138_run8_eq : (box17503_7_gram1138_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a850a881a7a187a08791837083817387a1)) = box17503_7_gram1138_run8 := by decide +kernel

private def box17503_7_gram1138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1138_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a8))).map Grid.toRows)
private def box17503_7_gram1138_run16 : Option (Grid 11) := box17503_7_gram1138_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1138_run16_eq : (box17503_7_gram1138_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a8)) = box17503_7_gram1138_run16 := by decide +kernel

private def box17503_7_gram1138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1138_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a1))).map Grid.toRows)
private def box17503_7_gram1138_run24 : Option (Grid 11) := box17503_7_gram1138_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1138_run24_eq : (box17503_7_gram1138_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a1)) = box17503_7_gram1138_run24 := by decide +kernel

private def box17503_7_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1138_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram1138_run32 : Option (Grid 11) := box17503_7_gram1138_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1138_run32_eq : (box17503_7_gram1138_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram1138_run32 := by decide +kernel

private theorem box17503_7_gram1138_run : box17503_7_gram1137_left.bind (run row17503Orientation.signs 33 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a850a881a7a187a08791837083817387a17451a25154a871a851a8a28587a3a381) = box17503_7_gram1138_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a850a881a7a187a08791837083817387a17451a25154a871a851a8a28587a3a381 box17503_7_gram1138_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a850a881a7a187a08791837083817387a1 box17503_7_gram1138_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a8 box17503_7_gram1138_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a89276a2857285a97475a1 box17503_7_gram1138_run24_eq (box17503_7_gram1138_run32_eq))))

def box17503_7_gram1138 : Tree 11 := .close 33 0x321032a921a993a89276a2857285a97475a174a1a9819781a37182a0215071a851a850a881a7a187a08791837083817387a17451a25154a871a851a8a28587a3a381
private theorem box17503_7_gram1138_checked : box17503_7_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1137_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1138_run (by decide +kernel)

private def box17503_7_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1137_right.bind (run row17503Orientation.signs 5 0x817387a1873171a887a3))).map Grid.toRows)
private def box17503_7_gram1139_run0 : Option (Grid 11) := box17503_7_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1139_run0_eq : (box17503_7_gram1137_right.bind (run row17503Orientation.signs 5 0x817387a1873171a887a3)) = box17503_7_gram1139_run0 := by decide +kernel

private theorem box17503_7_gram1139_run : box17503_7_gram1137_right.bind (run row17503Orientation.signs 5 0x817387a1873171a887a3) = box17503_7_gram1139_run0 :=
  box17503_7_gram1139_run0_eq

def box17503_7_gram1139 : Tree 11 := .close 5 0x817387a1873171a887a3
private theorem box17503_7_gram1139_checked : box17503_7_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1137_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1139_run (by decide +kernel)

def box17503_7_gram1137 : Tree 11 := .split 7 0x5183938153a8918484a1a3818031 8 10 (-7586189036171) box17503_7_gram1138 box17503_7_gram1139
private theorem box17503_7_gram1137_checked : box17503_7_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1136_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1137_run box17503_7_gram1137_left_eq box17503_7_gram1137_right_eq box17503_7_gram1138_checked box17503_7_gram1139_checked

private def box17503_7_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1136_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381a081904191849183a08384a1a38184318031))).map Grid.toRows)
private def box17503_7_gram1140_run0 : Option (Grid 11) := box17503_7_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1140_run0_eq : (box17503_7_gram1136_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381a081904191849183a08384a1a38184318031)) = box17503_7_gram1140_run0 := by decide +kernel

private def box17503_7_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1140_run0.bind (run row17503Orientation.signs 7 0x918393819183938191839381a081))).map Grid.toRows)
private def box17503_7_gram1140_run8 : Option (Grid 11) := box17503_7_gram1140_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1140_run8_eq : (box17503_7_gram1140_run0.bind (run row17503Orientation.signs 7 0x918393819183938191839381a081)) = box17503_7_gram1140_run8 := by decide +kernel

private theorem box17503_7_gram1140_run : box17503_7_gram1136_right.bind (run row17503Orientation.signs 15 0x918393819183938191839381a081904191849183a08384a1a38184318031) = box17503_7_gram1140_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x918393819183938191839381a081904191849183a08384a1a38184318031 box17503_7_gram1140_run0_eq (box17503_7_gram1140_run8_eq)

private def box17503_7_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1140_run8 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1140_left : Option (Grid 11) := box17503_7_gram1140_leftRows.map Grid.ofRows
private theorem box17503_7_gram1140_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1140_run8 0 0 8 10 (-7586189036171) false = box17503_7_gram1140_left := by decide +kernel

private def box17503_7_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1140_run8 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1140_right : Option (Grid 11) := box17503_7_gram1140_rightRows.map Grid.ofRows
private theorem box17503_7_gram1140_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1140_run8 0 0 8 10 (-7586189036171) true = box17503_7_gram1140_right := by decide +kernel

private def box17503_7_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1140_left.bind (run row17503Orientation.signs 7 0x87a351a8a387a2859183a3819381))).map Grid.toRows)
private def box17503_7_gram1141_run0 : Option (Grid 11) := box17503_7_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1141_run0_eq : (box17503_7_gram1140_left.bind (run row17503Orientation.signs 7 0x87a351a8a387a2859183a3819381)) = box17503_7_gram1141_run0 := by decide +kernel

private theorem box17503_7_gram1141_run : box17503_7_gram1140_left.bind (run row17503Orientation.signs 7 0x87a351a8a387a2859183a3819381) = box17503_7_gram1141_run0 :=
  box17503_7_gram1141_run0_eq

private def box17503_7_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1141_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram1141_left : Option (Grid 11) := box17503_7_gram1141_leftRows.map Grid.ofRows
private theorem box17503_7_gram1141_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1141_run0 0 0 1 10 (108957103927980) false = box17503_7_gram1141_left := by decide +kernel

private def box17503_7_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1141_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram1141_right : Option (Grid 11) := box17503_7_gram1141_rightRows.map Grid.ofRows
private theorem box17503_7_gram1141_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1141_run0 0 0 1 10 (108957103927980) true = box17503_7_gram1141_right := by decide +kernel

private def box17503_7_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1141_left.bind (run row17503Orientation.signs 8 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183a3717251a9418031703175a893a871a851a881a7a3879184708387a184a1a941))).map Grid.toRows)
private def box17503_7_gram1142_run0 : Option (Grid 11) := box17503_7_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1142_run0_eq : (box17503_7_gram1141_left.bind (run row17503Orientation.signs 8 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183a3717251a9418031703175a893a871a851a881a7a3879184708387a184a1a941)) = box17503_7_gram1142_run0 := by decide +kernel

private def box17503_7_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1142_run0.bind (run row17503Orientation.signs 8 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183a3717251a9418031703175a893a871a8))).map Grid.toRows)
private def box17503_7_gram1142_run8 : Option (Grid 11) := box17503_7_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1142_run8_eq : (box17503_7_gram1142_run0.bind (run row17503Orientation.signs 8 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183a3717251a9418031703175a893a871a8)) = box17503_7_gram1142_run8 := by decide +kernel

private def box17503_7_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1142_run8.bind (run row17503Orientation.signs 8 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183))).map Grid.toRows)
private def box17503_7_gram1142_run16 : Option (Grid 11) := box17503_7_gram1142_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1142_run16_eq : (box17503_7_gram1142_run8.bind (run row17503Orientation.signs 8 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183)) = box17503_7_gram1142_run16 := by decide +kernel

private def box17503_7_gram1142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1142_run16.bind (run row17503Orientation.signs 8 0x312021a9a298927691a4a983a251a9419231827032702150723097a8))).map Grid.toRows)
private def box17503_7_gram1142_run24 : Option (Grid 11) := box17503_7_gram1142_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1142_run24_eq : (box17503_7_gram1142_run16.bind (run row17503Orientation.signs 8 0x312021a9a298927691a4a983a251a9419231827032702150723097a8)) = box17503_7_gram1142_run24 := by decide +kernel

private def box17503_7_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1142_run24.bind (run row17503Orientation.signs 6 0x312021a9a298927691a4a983))).map Grid.toRows)
private def box17503_7_gram1142_run32 : Option (Grid 11) := box17503_7_gram1142_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1142_run32_eq : (box17503_7_gram1142_run24.bind (run row17503Orientation.signs 6 0x312021a9a298927691a4a983)) = box17503_7_gram1142_run32 := by decide +kernel

private theorem box17503_7_gram1142_run : box17503_7_gram1141_left.bind (run row17503Orientation.signs 38 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183a3717251a9418031703175a893a871a851a881a7a3879184708387a184a1a941) = box17503_7_gram1142_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183a3717251a9418031703175a893a871a851a881a7a3879184708387a184a1a941 box17503_7_gram1142_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183a3717251a9418031703175a893a871a8 box17503_7_gram1142_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183 box17503_7_gram1142_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a9a298927691a4a983a251a9419231827032702150723097a8 box17503_7_gram1142_run24_eq (box17503_7_gram1142_run32_eq))))

def box17503_7_gram1142 : Tree 11 := .close 38 0x312021a9a298927691a4a983a251a9419231827032702150723097a893a850a851a7a08791a4a98397839183a3717251a9418031703175a893a871a851a881a7a3879184708387a184a1a941
private theorem box17503_7_gram1142_checked : box17503_7_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1141_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1142_run (by decide +kernel)

private def box17503_7_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1141_right.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a3879183708387a17451a251a94193a851a887a551a4918475a184a1a381a371a941))).map Grid.toRows)
private def box17503_7_gram1143_run0 : Option (Grid 11) := box17503_7_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run0_eq : (box17503_7_gram1141_right.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a3879183708387a17451a251a94193a851a887a551a4918475a184a1a381a371a941)) = box17503_7_gram1143_run0 := by decide +kernel

private def box17503_7_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1143_run0.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a3879183708387a17451a251a94193a851a8))).map Grid.toRows)
private def box17503_7_gram1143_run8 : Option (Grid 11) := box17503_7_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run8_eq : (box17503_7_gram1143_run0.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a3879183708387a17451a251a94193a851a8)) = box17503_7_gram1143_run8 := by decide +kernel

private def box17503_7_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1143_run8.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a387))).map Grid.toRows)
private def box17503_7_gram1143_run16 : Option (Grid 11) := box17503_7_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run16_eq : (box17503_7_gram1143_run8.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a387)) = box17503_7_gram1143_run16 := by decide +kernel

private def box17503_7_gram1143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1143_run16.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_7_gram1143_run24 : Option (Grid 11) := box17503_7_gram1143_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run24_eq : (box17503_7_gram1143_run16.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8)) = box17503_7_gram1143_run24 := by decide +kernel

private def box17503_7_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1143_run24.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a8))).map Grid.toRows)
private def box17503_7_gram1143_run32 : Option (Grid 11) := box17503_7_gram1143_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run32_eq : (box17503_7_gram1143_run24.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a8)) = box17503_7_gram1143_run32 := by decide +kernel

private def box17503_7_gram1143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1143_run32.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a8))).map Grid.toRows)
private def box17503_7_gram1143_run40 : Option (Grid 11) := box17503_7_gram1143_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run40_eq : (box17503_7_gram1143_run32.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a8)) = box17503_7_gram1143_run40 := by decide +kernel

private def box17503_7_gram1143_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1143_run40.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271))).map Grid.toRows)
private def box17503_7_gram1143_run48 : Option (Grid 11) := box17503_7_gram1143_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run48_eq : (box17503_7_gram1143_run40.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271)) = box17503_7_gram1143_run48 := by decide +kernel

private def box17503_7_gram1143_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1143_run48.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380))).map Grid.toRows)
private def box17503_7_gram1143_run56 : Option (Grid 11) := box17503_7_gram1143_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run56_eq : (box17503_7_gram1143_run48.bind (run row17503Orientation.signs 8 0x3190931093a8907697a491a46072a980a380)) = box17503_7_gram1143_run56 := by decide +kernel

private def box17503_7_gram1143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1143_run56.bind (run row17503Orientation.signs 1 0x3190))).map Grid.toRows)
private def box17503_7_gram1143_run64 : Option (Grid 11) := box17503_7_gram1143_run64Rows.map Grid.ofRows
private theorem box17503_7_gram1143_run64_eq : (box17503_7_gram1143_run56.bind (run row17503Orientation.signs 1 0x3190)) = box17503_7_gram1143_run64 := by decide +kernel

private theorem box17503_7_gram1143_run : box17503_7_gram1141_right.bind (run row17503Orientation.signs 65 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a3879183708387a17451a251a94193a851a887a551a4918475a184a1a381a371a941) = box17503_7_gram1143_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a3879183708387a17451a251a94193a851a887a551a4918475a184a1a381a371a941 box17503_7_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a3879183708387a17451a251a94193a851a8 box17503_7_gram1143_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a387 box17503_7_gram1143_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8 box17503_7_gram1143_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a8 box17503_7_gram1143_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a8 box17503_7_gram1143_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271 box17503_7_gram1143_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x3190931093a8907697a491a46072a980a380 box17503_7_gram1143_run56_eq (box17503_7_gram1143_run64_eq))))))))

def box17503_7_gram1143 : Tree 11 := .close 65 0x3190931093a8907697a491a46072a980a380a098729690766072927197a872969271a94197a891a890a872969271a94197a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a8918374a1a371a941703193a871a8a3879183708387a17451a251a94193a851a887a551a4918475a184a1a381a371a941
private theorem box17503_7_gram1143_checked : box17503_7_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1141_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1143_run (by decide +kernel)

def box17503_7_gram1141 : Tree 11 := .split 7 0x87a351a8a387a2859183a3819381 1 10 (108957103927980) box17503_7_gram1142 box17503_7_gram1143
private theorem box17503_7_gram1141_checked : box17503_7_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1140_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1141_run box17503_7_gram1141_left_eq box17503_7_gram1141_right_eq box17503_7_gram1142_checked box17503_7_gram1143_checked

private def box17503_7_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1140_right.bind (run row17503Orientation.signs 8 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a941703193a853a871a8a387a18787a1a94170a887a5918375a1938151a8a285918484a1))).map Grid.toRows)
private def box17503_7_gram1144_run0 : Option (Grid 11) := box17503_7_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1144_run0_eq : (box17503_7_gram1140_right.bind (run row17503Orientation.signs 8 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a941703193a853a871a8a387a18787a1a94170a887a5918375a1938151a8a285918484a1)) = box17503_7_gram1144_run0 := by decide +kernel

private def box17503_7_gram1144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1144_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a941703193a853a871a8a387a18787a1a94170a8))).map Grid.toRows)
private def box17503_7_gram1144_run8 : Option (Grid 11) := box17503_7_gram1144_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1144_run8_eq : (box17503_7_gram1144_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a941703193a853a871a8a387a18787a1a94170a8)) = box17503_7_gram1144_run8 := by decide +kernel

private def box17503_7_gram1144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1144_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a9417031))).map Grid.toRows)
private def box17503_7_gram1144_run16 : Option (Grid 11) := box17503_7_gram1144_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1144_run16_eq : (box17503_7_gram1144_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a9417031)) = box17503_7_gram1144_run16 := by decide +kernel

private def box17503_7_gram1144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1144_run16.bind (run row17503Orientation.signs 8 0x93212130321021977296927691a4a983923172302130))).map Grid.toRows)
private def box17503_7_gram1144_run24 : Option (Grid 11) := box17503_7_gram1144_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1144_run24_eq : (box17503_7_gram1144_run16.bind (run row17503Orientation.signs 8 0x93212130321021977296927691a4a983923172302130)) = box17503_7_gram1144_run24 := by decide +kernel

private def box17503_7_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1144_run24.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_7_gram1144_run32 : Option (Grid 11) := box17503_7_gram1144_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1144_run32_eq : (box17503_7_gram1144_run24.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_7_gram1144_run32 := by decide +kernel

private theorem box17503_7_gram1144_run : box17503_7_gram1140_right.bind (run row17503Orientation.signs 35 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a941703193a853a871a8a387a18787a1a94170a887a5918375a1938151a8a285918484a1) = box17503_7_gram1144_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a941703193a853a871a8a387a18787a1a94170a887a5918375a1938151a8a285918484a1 box17503_7_gram1144_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a941703193a853a871a8a387a18787a1a94170a8 box17503_7_gram1144_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a9417031 box17503_7_gram1144_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x93212130321021977296927691a4a983923172302130 box17503_7_gram1144_run24_eq (box17503_7_gram1144_run32_eq))))

def box17503_7_gram1144 : Tree 11 := .close 35 0x93212130321021977296927691a4a98392317230213097a893a832a591a4a983a371a941703193a853a871a8a387a18787a1a94170a887a5918375a1938151a8a285918484a1
private theorem box17503_7_gram1144_checked : box17503_7_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1140_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1144_run (by decide +kernel)

def box17503_7_gram1140 : Tree 11 := .split 15 0x918393819183938191839381a081904191849183a08384a1a38184318031 8 10 (-7586189036171) box17503_7_gram1141 box17503_7_gram1144
private theorem box17503_7_gram1140_checked : box17503_7_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1136_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1140_run box17503_7_gram1140_left_eq box17503_7_gram1140_right_eq box17503_7_gram1141_checked box17503_7_gram1144_checked

def box17503_7_gram1136 : Tree 11 := .split 3 0x84a554a151a8 1 8 (173097215861337) box17503_7_gram1137 box17503_7_gram1140
theorem box17503_7_gram1136_checked : box17503_7_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1135_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1136_run box17503_7_gram1136_left_eq box17503_7_gram1136_right_eq box17503_7_gram1137_checked box17503_7_gram1140_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
