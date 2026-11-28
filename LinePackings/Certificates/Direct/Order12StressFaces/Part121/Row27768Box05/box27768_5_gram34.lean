module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box05.Bounds

/-! # Gram checks for row 27768 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_5_gram34_run : box27768_5_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_5_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_5_gram0_right

private def box27768_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram0_right 0 0 1 2 (85077630362261) false).map Grid.toRows)
private def box27768_5_gram34_left : Option (Grid 12) := box27768_5_gram34_leftRows.map Grid.ofRows
private theorem box27768_5_gram34_left_eq : splitChild? row27768Orientation.signs box27768_5_gram0_right 0 0 1 2 (85077630362261) false = box27768_5_gram34_left := by decide +kernel

private def box27768_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram0_right 0 0 1 2 (85077630362261) true).map Grid.toRows)
private def box27768_5_gram34_right : Option (Grid 12) := box27768_5_gram34_rightRows.map Grid.ofRows
private theorem box27768_5_gram34_right_eq : splitChild? row27768Orientation.signs box27768_5_gram0_right 0 0 1 2 (85077630362261) true = box27768_5_gram34_right := by decide +kernel

private def box27768_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram34_left.bind (run row27768Orientation.signs 1 0x52a1))).map Grid.toRows)
private def box27768_5_gram35_run0 : Option (Grid 12) := box27768_5_gram35_run0Rows.map Grid.ofRows
private theorem box27768_5_gram35_run0_eq : (box27768_5_gram34_left.bind (run row27768Orientation.signs 1 0x52a1)) = box27768_5_gram35_run0 := by decide +kernel

private theorem box27768_5_gram35_run : box27768_5_gram34_left.bind (run row27768Orientation.signs 1 0x52a1) = box27768_5_gram35_run0 :=
  box27768_5_gram35_run0_eq

private def box27768_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram35_run0 0 0 0 5 (160380393783412) false).map Grid.toRows)
private def box27768_5_gram35_left : Option (Grid 12) := box27768_5_gram35_leftRows.map Grid.ofRows
private theorem box27768_5_gram35_left_eq : splitChild? row27768Orientation.signs box27768_5_gram35_run0 0 0 0 5 (160380393783412) false = box27768_5_gram35_left := by decide +kernel

private def box27768_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram35_run0 0 0 0 5 (160380393783412) true).map Grid.toRows)
private def box27768_5_gram35_right : Option (Grid 12) := box27768_5_gram35_rightRows.map Grid.ofRows
private theorem box27768_5_gram35_right_eq : splitChild? row27768Orientation.signs box27768_5_gram35_run0 0 0 0 5 (160380393783412) true = box27768_5_gram35_right := by decide +kernel

private def box27768_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram35_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_5_gram36_run0 : Option (Grid 12) := box27768_5_gram36_run0Rows.map Grid.ofRows
private theorem box27768_5_gram36_run0_eq : (box27768_5_gram35_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_5_gram36_run0 := by decide +kernel

private theorem box27768_5_gram36_run : box27768_5_gram35_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_5_gram36_run0 :=
  box27768_5_gram36_run0_eq

private def box27768_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram36_run0 0 0 1 2 (52030592299973) false).map Grid.toRows)
private def box27768_5_gram36_left : Option (Grid 12) := box27768_5_gram36_leftRows.map Grid.ofRows
private theorem box27768_5_gram36_left_eq : splitChild? row27768Orientation.signs box27768_5_gram36_run0 0 0 1 2 (52030592299973) false = box27768_5_gram36_left := by decide +kernel

private def box27768_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram36_run0 0 0 1 2 (52030592299973) true).map Grid.toRows)
private def box27768_5_gram36_right : Option (Grid 12) := box27768_5_gram36_rightRows.map Grid.ofRows
private theorem box27768_5_gram36_right_eq : splitChild? row27768Orientation.signs box27768_5_gram36_run0 0 0 1 2 (52030592299973) true = box27768_5_gram36_right := by decide +kernel

private def box27768_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram36_left.bind (run row27768Orientation.signs 7 0x82a182a773a27642a27163203210))).map Grid.toRows)
private def box27768_5_gram37_run0 : Option (Grid 12) := box27768_5_gram37_run0Rows.map Grid.ofRows
private theorem box27768_5_gram37_run0_eq : (box27768_5_gram36_left.bind (run row27768Orientation.signs 7 0x82a182a773a27642a27163203210)) = box27768_5_gram37_run0 := by decide +kernel

private theorem box27768_5_gram37_run : box27768_5_gram36_left.bind (run row27768Orientation.signs 7 0x82a182a773a27642a27163203210) = box27768_5_gram37_run0 :=
  box27768_5_gram37_run0_eq

private def box27768_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram37_run0 0 0 0 5 (137568341385063) false).map Grid.toRows)
private def box27768_5_gram37_left : Option (Grid 12) := box27768_5_gram37_leftRows.map Grid.ofRows
private theorem box27768_5_gram37_left_eq : splitChild? row27768Orientation.signs box27768_5_gram37_run0 0 0 0 5 (137568341385063) false = box27768_5_gram37_left := by decide +kernel

private def box27768_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram37_run0 0 0 0 5 (137568341385063) true).map Grid.toRows)
private def box27768_5_gram37_right : Option (Grid 12) := box27768_5_gram37_rightRows.map Grid.ofRows
private theorem box27768_5_gram37_right_eq : splitChild? row27768Orientation.signs box27768_5_gram37_run0 0 0 0 5 (137568341385063) true = box27768_5_gram37_right := by decide +kernel

private def box27768_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram37_left.bind (run row27768Orientation.signs 4 0xb593954040515310))).map Grid.toRows)
private def box27768_5_gram38_run0 : Option (Grid 12) := box27768_5_gram38_run0Rows.map Grid.ofRows
private theorem box27768_5_gram38_run0_eq : (box27768_5_gram37_left.bind (run row27768Orientation.signs 4 0xb593954040515310)) = box27768_5_gram38_run0 := by decide +kernel

private theorem box27768_5_gram38_run : box27768_5_gram37_left.bind (run row27768Orientation.signs 4 0xb593954040515310) = box27768_5_gram38_run0 :=
  box27768_5_gram38_run0_eq

private def box27768_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram38_run0 0 0 1 2 (35507073268829) false).map Grid.toRows)
private def box27768_5_gram38_left : Option (Grid 12) := box27768_5_gram38_leftRows.map Grid.ofRows
private theorem box27768_5_gram38_left_eq : splitChild? row27768Orientation.signs box27768_5_gram38_run0 0 0 1 2 (35507073268829) false = box27768_5_gram38_left := by decide +kernel

private def box27768_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram38_run0 0 0 1 2 (35507073268829) true).map Grid.toRows)
private def box27768_5_gram38_right : Option (Grid 12) := box27768_5_gram38_rightRows.map Grid.ofRows
private theorem box27768_5_gram38_right_eq : splitChild? row27768Orientation.signs box27768_5_gram38_run0 0 0 1 2 (35507073268829) true = box27768_5_gram38_right := by decide +kernel

private def box27768_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram38_left.bind (run row27768Orientation.signs 18 0xa182a172a28182b6b285b264859385a2a152983282a1a271425186219250612082105210))).map Grid.toRows)
private def box27768_5_gram39_run0 : Option (Grid 12) := box27768_5_gram39_run0Rows.map Grid.ofRows
private theorem box27768_5_gram39_run0_eq : (box27768_5_gram38_left.bind (run row27768Orientation.signs 18 0xa182a172a28182b6b285b264859385a2a152983282a1a271425186219250612082105210)) = box27768_5_gram39_run0 := by decide +kernel

private theorem box27768_5_gram39_run : box27768_5_gram38_left.bind (run row27768Orientation.signs 18 0xa182a172a28182b6b285b264859385a2a152983282a1a271425186219250612082105210) = box27768_5_gram39_run0 :=
  box27768_5_gram39_run0_eq

def box27768_5_gram39 : Tree 12 := .close 18 0xa182a172a28182b6b285b264859385a2a152983282a1a271425186219250612082105210
private theorem box27768_5_gram39_checked : box27768_5_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box27768_5_gram39_run (by decide +kernel)

private def box27768_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram38_right.bind (run row27768Orientation.signs 4 0x8672a27182103210))).map Grid.toRows)
private def box27768_5_gram40_run0 : Option (Grid 12) := box27768_5_gram40_run0Rows.map Grid.ofRows
private theorem box27768_5_gram40_run0_eq : (box27768_5_gram38_right.bind (run row27768Orientation.signs 4 0x8672a27182103210)) = box27768_5_gram40_run0 := by decide +kernel

private theorem box27768_5_gram40_run : box27768_5_gram38_right.bind (run row27768Orientation.signs 4 0x8672a27182103210) = box27768_5_gram40_run0 :=
  box27768_5_gram40_run0_eq

private def box27768_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram40_run0 0 0 0 5 (126162315185888) false).map Grid.toRows)
private def box27768_5_gram40_left : Option (Grid 12) := box27768_5_gram40_leftRows.map Grid.ofRows
private theorem box27768_5_gram40_left_eq : splitChild? row27768Orientation.signs box27768_5_gram40_run0 0 0 0 5 (126162315185888) false = box27768_5_gram40_left := by decide +kernel

private def box27768_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram40_run0 0 0 0 5 (126162315185888) true).map Grid.toRows)
private def box27768_5_gram40_right : Option (Grid 12) := box27768_5_gram40_rightRows.map Grid.ofRows
private theorem box27768_5_gram40_right_eq : splitChild? row27768Orientation.signs box27768_5_gram40_run0 0 0 0 5 (126162315185888) true = box27768_5_gram40_right := by decide +kernel

private def box27768_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram40_left.bind (run row27768Orientation.signs 17 0x964082b6862182b686216340b264b593859361526052983242514350925095405210))).map Grid.toRows)
private def box27768_5_gram41_run0 : Option (Grid 12) := box27768_5_gram41_run0Rows.map Grid.ofRows
private theorem box27768_5_gram41_run0_eq : (box27768_5_gram40_left.bind (run row27768Orientation.signs 17 0x964082b6862182b686216340b264b593859361526052983242514350925095405210)) = box27768_5_gram41_run0 := by decide +kernel

private theorem box27768_5_gram41_run : box27768_5_gram40_left.bind (run row27768Orientation.signs 17 0x964082b6862182b686216340b264b593859361526052983242514350925095405210) = box27768_5_gram41_run0 :=
  box27768_5_gram41_run0_eq

private def box27768_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram41_run0 0 0 1 2 (43768832784401) false).map Grid.toRows)
private def box27768_5_gram41_left : Option (Grid 12) := box27768_5_gram41_leftRows.map Grid.ofRows
private theorem box27768_5_gram41_left_eq : splitChild? row27768Orientation.signs box27768_5_gram41_run0 0 0 1 2 (43768832784401) false = box27768_5_gram41_left := by decide +kernel

private def box27768_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram41_run0 0 0 1 2 (43768832784401) true).map Grid.toRows)
private def box27768_5_gram41_right : Option (Grid 12) := box27768_5_gram41_rightRows.map Grid.ofRows
private theorem box27768_5_gram41_right_eq : splitChild? row27768Orientation.signs box27768_5_gram41_run0 0 0 1 2 (43768832784401) true = box27768_5_gram41_right := by decide +kernel

private def box27768_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram41_left.bind (run row27768Orientation.signs 19 0xa182a172a281a27182b6b285b264715485a2a152753282a1a271425186217521732152103210))).map Grid.toRows)
private def box27768_5_gram42_run0 : Option (Grid 12) := box27768_5_gram42_run0Rows.map Grid.ofRows
private theorem box27768_5_gram42_run0_eq : (box27768_5_gram41_left.bind (run row27768Orientation.signs 19 0xa182a172a281a27182b6b285b264715485a2a152753282a1a271425186217521732152103210)) = box27768_5_gram42_run0 := by decide +kernel

private theorem box27768_5_gram42_run : box27768_5_gram41_left.bind (run row27768Orientation.signs 19 0xa182a172a281a27182b6b285b264715485a2a152753282a1a271425186217521732152103210) = box27768_5_gram42_run0 :=
  box27768_5_gram42_run0_eq

def box27768_5_gram42 : Tree 12 := .close 19 0xa182a172a281a27182b6b285b264715485a2a152753282a1a271425186217521732152103210
private theorem box27768_5_gram42_checked : box27768_5_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box27768_5_gram42_run (by decide +kernel)

private def box27768_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram41_right.bind (run row27768Orientation.signs 17 0x862186b996b898b682b686a58593a6539653635261529832a3215321925052103210))).map Grid.toRows)
private def box27768_5_gram43_run0 : Option (Grid 12) := box27768_5_gram43_run0Rows.map Grid.ofRows
private theorem box27768_5_gram43_run0_eq : (box27768_5_gram41_right.bind (run row27768Orientation.signs 17 0x862186b996b898b682b686a58593a6539653635261529832a3215321925052103210)) = box27768_5_gram43_run0 := by decide +kernel

private theorem box27768_5_gram43_run : box27768_5_gram41_right.bind (run row27768Orientation.signs 17 0x862186b996b898b682b686a58593a6539653635261529832a3215321925052103210) = box27768_5_gram43_run0 :=
  box27768_5_gram43_run0_eq

def box27768_5_gram43 : Tree 12 := .close 17 0x862186b996b898b682b686a58593a6539653635261529832a3215321925052103210
private theorem box27768_5_gram43_checked : box27768_5_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram43_run (by decide +kernel)

def box27768_5_gram41 : Tree 12 := .split 17 0x964082b6862182b686216340b264b593859361526052983242514350925095405210 1 2 (43768832784401) box27768_5_gram42 box27768_5_gram43
private theorem box27768_5_gram41_checked : box27768_5_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box27768_5_gram41_run box27768_5_gram41_left_eq box27768_5_gram41_right_eq box27768_5_gram42_checked box27768_5_gram43_checked

private def box27768_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram40_right.bind (run row27768Orientation.signs 21 0x826186b996b8618798b686a585939832a621762196509250964095409053615260524051954053105210))).map Grid.toRows)
private def box27768_5_gram44_run0 : Option (Grid 12) := box27768_5_gram44_run0Rows.map Grid.ofRows
private theorem box27768_5_gram44_run0_eq : (box27768_5_gram40_right.bind (run row27768Orientation.signs 21 0x826186b996b8618798b686a585939832a621762196509250964095409053615260524051954053105210)) = box27768_5_gram44_run0 := by decide +kernel

private theorem box27768_5_gram44_run : box27768_5_gram40_right.bind (run row27768Orientation.signs 21 0x826186b996b8618798b686a585939832a621762196509250964095409053615260524051954053105210) = box27768_5_gram44_run0 :=
  box27768_5_gram44_run0_eq

def box27768_5_gram44 : Tree 12 := .close 21 0x826186b996b8618798b686a585939832a621762196509250964095409053615260524051954053105210
private theorem box27768_5_gram44_checked : box27768_5_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram44_run (by decide +kernel)

def box27768_5_gram40 : Tree 12 := .split 4 0x8672a27182103210 0 5 (126162315185888) box27768_5_gram41 box27768_5_gram44
private theorem box27768_5_gram40_checked : box27768_5_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box27768_5_gram40_run box27768_5_gram40_left_eq box27768_5_gram40_right_eq box27768_5_gram41_checked box27768_5_gram44_checked

def box27768_5_gram38 : Tree 12 := .split 4 0xb593954040515310 1 2 (35507073268829) box27768_5_gram39 box27768_5_gram40
private theorem box27768_5_gram38_checked : box27768_5_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box27768_5_gram38_run box27768_5_gram38_left_eq box27768_5_gram38_right_eq box27768_5_gram39_checked box27768_5_gram40_checked

private def box27768_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram37_right.bind (run row27768Orientation.signs 32 0x5094a0839053914353414031a32160214390325061509540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090535043534140314390954043109053504353414031439095404310905350435341403143909540431090535043534140314390954043109053534140314390954090434390431090534051435095405310))).map Grid.toRows)
private def box27768_5_gram45_run0 : Option (Grid 12) := box27768_5_gram45_run0Rows.map Grid.ofRows
private theorem box27768_5_gram45_run0_eq : (box27768_5_gram37_right.bind (run row27768Orientation.signs 32 0x5094a0839053914353414031a32160214390325061509540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090535043534140314390954043109053504353414031439095404310905350435341403143909540431090535043534140314390954043109053534140314390954090434390431090534051435095405310)) = box27768_5_gram45_run0 := by decide +kernel

private def box27768_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram45_run0.bind (run row27768Orientation.signs 32 0x5094a0839053914353414031a321602143903250615095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310905350435341403143909540431090535043))).map Grid.toRows)
private def box27768_5_gram45_run32 : Option (Grid 12) := box27768_5_gram45_run32Rows.map Grid.ofRows
private theorem box27768_5_gram45_run32_eq : (box27768_5_gram45_run0.bind (run row27768Orientation.signs 32 0x5094a0839053914353414031a321602143903250615095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310905350435341403143909540431090535043)) = box27768_5_gram45_run32 := by decide +kernel

private def box27768_5_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram45_run32.bind (run row27768Orientation.signs 23 0x5094a0839053914353414031a3216021439032506150954053104310509490535341403143909540531043105094))).map Grid.toRows)
private def box27768_5_gram45_run64 : Option (Grid 12) := box27768_5_gram45_run64Rows.map Grid.ofRows
private theorem box27768_5_gram45_run64_eq : (box27768_5_gram45_run32.bind (run row27768Orientation.signs 23 0x5094a0839053914353414031a3216021439032506150954053104310509490535341403143909540531043105094)) = box27768_5_gram45_run64 := by decide +kernel

private theorem box27768_5_gram45_run : box27768_5_gram37_right.bind (run row27768Orientation.signs 87 0x5094a0839053914353414031a32160214390325061509540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090535043534140314390954043109053504353414031439095404310905350435341403143909540431090535043534140314390954043109053534140314390954090434390431090534051435095405310) = box27768_5_gram45_run64 :=
  run_from_eq row27768Orientation.signs 32 55 0x5094a0839053914353414031a32160214390325061509540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090535043534140314390954043109053504353414031439095404310905350435341403143909540431090535043534140314390954043109053534140314390954090434390431090534051435095405310 box27768_5_gram45_run0_eq (run_from_eq row27768Orientation.signs 32 23 0x5094a0839053914353414031a321602143903250615095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310905350435341403143909540431090535043 box27768_5_gram45_run32_eq (box27768_5_gram45_run64_eq))

private def box27768_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram45_run64 0 0 1 2 (35507073268829) false).map Grid.toRows)
private def box27768_5_gram45_left : Option (Grid 12) := box27768_5_gram45_leftRows.map Grid.ofRows
private theorem box27768_5_gram45_left_eq : splitChild? row27768Orientation.signs box27768_5_gram45_run64 0 0 1 2 (35507073268829) false = box27768_5_gram45_left := by decide +kernel

private def box27768_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram45_run64 0 0 1 2 (35507073268829) true).map Grid.toRows)
private def box27768_5_gram45_right : Option (Grid 12) := box27768_5_gram45_rightRows.map Grid.ofRows
private theorem box27768_5_gram45_right_eq : splitChild? row27768Orientation.signs box27768_5_gram45_run64 0 0 1 2 (35507073268829) true = box27768_5_gram45_right := by decide +kernel

private def box27768_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram45_left.bind (run row27768Orientation.signs 32 0x409898b6847696a586a5a68585939053984385a26472a952843287a153414231a6217621802184904390a98096506150954053104310521086b996b882b6a09550946084b2648493a98390539843804361826472607298328432813282a13281a0817081a2718271534184319231403186218021439096509540612053104310821042103210))).map Grid.toRows)
private def box27768_5_gram46_run0 : Option (Grid 12) := box27768_5_gram46_run0Rows.map Grid.ofRows
private theorem box27768_5_gram46_run0_eq : (box27768_5_gram45_left.bind (run row27768Orientation.signs 32 0x409898b6847696a586a5a68585939053984385a26472a952843287a153414231a6217621802184904390a98096506150954053104310521086b996b882b6a09550946084b2648493a98390539843804361826472607298328432813282a13281a0817081a2718271534184319231403186218021439096509540612053104310821042103210)) = box27768_5_gram46_run0 := by decide +kernel

private def box27768_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram46_run0.bind (run row27768Orientation.signs 32 0x409898b6847696a586a5a68585939053984385a26472a952843287a153414231a6217621802184904390a98096506150954053104310521086b996b882b6a09550946084b264))).map Grid.toRows)
private def box27768_5_gram46_run32 : Option (Grid 12) := box27768_5_gram46_run32Rows.map Grid.ofRows
private theorem box27768_5_gram46_run32_eq : (box27768_5_gram46_run0.bind (run row27768Orientation.signs 32 0x409898b6847696a586a5a68585939053984385a26472a952843287a153414231a6217621802184904390a98096506150954053104310521086b996b882b6a09550946084b264)) = box27768_5_gram46_run32 := by decide +kernel

private def box27768_5_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram46_run32.bind (run row27768Orientation.signs 3 0x409898b68476))).map Grid.toRows)
private def box27768_5_gram46_run64 : Option (Grid 12) := box27768_5_gram46_run64Rows.map Grid.ofRows
private theorem box27768_5_gram46_run64_eq : (box27768_5_gram46_run32.bind (run row27768Orientation.signs 3 0x409898b68476)) = box27768_5_gram46_run64 := by decide +kernel

private theorem box27768_5_gram46_run : box27768_5_gram45_left.bind (run row27768Orientation.signs 67 0x409898b6847696a586a5a68585939053984385a26472a952843287a153414231a6217621802184904390a98096506150954053104310521086b996b882b6a09550946084b2648493a98390539843804361826472607298328432813282a13281a0817081a2718271534184319231403186218021439096509540612053104310821042103210) = box27768_5_gram46_run64 :=
  run_from_eq row27768Orientation.signs 32 35 0x409898b6847696a586a5a68585939053984385a26472a952843287a153414231a6217621802184904390a98096506150954053104310521086b996b882b6a09550946084b2648493a98390539843804361826472607298328432813282a13281a0817081a2718271534184319231403186218021439096509540612053104310821042103210 box27768_5_gram46_run0_eq (run_from_eq row27768Orientation.signs 32 3 0x409898b6847696a586a5a68585939053984385a26472a952843287a153414231a6217621802184904390a98096506150954053104310521086b996b882b6a09550946084b264 box27768_5_gram46_run32_eq (box27768_5_gram46_run64_eq))

def box27768_5_gram46 : Tree 12 := .close 67 0x409898b6847696a586a5a68585939053984385a26472a952843287a153414231a6217621802184904390a98096506150954053104310521086b996b882b6a09550946084b2648493a98390539843804361826472607298328432813282a13281a0817081a2718271534184319231403186218021439096509540612053104310821042103210
private theorem box27768_5_gram46_checked : box27768_5_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box27768_5_gram46_run (by decide +kernel)

private def box27768_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram45_right.bind (run row27768Orientation.signs 32 0x409898b6847686a564a5a68585938493984380435341a621762198a084a0a4904390a980965095405310431096b886a5a095509485938493a983a953a6539053804363526152605260429832843282a1a081a271425153418431923142314031a32180214390954063405310431052103210))).map Grid.toRows)
private def box27768_5_gram47_run0 : Option (Grid 12) := box27768_5_gram47_run0Rows.map Grid.ofRows
private theorem box27768_5_gram47_run0_eq : (box27768_5_gram45_right.bind (run row27768Orientation.signs 32 0x409898b6847686a564a5a68585938493984380435341a621762198a084a0a4904390a980965095405310431096b886a5a095509485938493a983a953a6539053804363526152605260429832843282a1a081a271425153418431923142314031a32180214390954063405310431052103210)) = box27768_5_gram47_run0 := by decide +kernel

private def box27768_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram47_run0.bind (run row27768Orientation.signs 25 0x409898b6847686a564a5a68585938493984380435341a621762198a084a0a4904390a980965095405310431096b886a5a095))).map Grid.toRows)
private def box27768_5_gram47_run32 : Option (Grid 12) := box27768_5_gram47_run32Rows.map Grid.ofRows
private theorem box27768_5_gram47_run32_eq : (box27768_5_gram47_run0.bind (run row27768Orientation.signs 25 0x409898b6847686a564a5a68585938493984380435341a621762198a084a0a4904390a980965095405310431096b886a5a095)) = box27768_5_gram47_run32 := by decide +kernel

private theorem box27768_5_gram47_run : box27768_5_gram45_right.bind (run row27768Orientation.signs 57 0x409898b6847686a564a5a68585938493984380435341a621762198a084a0a4904390a980965095405310431096b886a5a095509485938493a983a953a6539053804363526152605260429832843282a1a081a271425153418431923142314031a32180214390954063405310431052103210) = box27768_5_gram47_run32 :=
  run_from_eq row27768Orientation.signs 32 25 0x409898b6847686a564a5a68585938493984380435341a621762198a084a0a4904390a980965095405310431096b886a5a095509485938493a983a953a6539053804363526152605260429832843282a1a081a271425153418431923142314031a32180214390954063405310431052103210 box27768_5_gram47_run0_eq (box27768_5_gram47_run32_eq)

def box27768_5_gram47 : Tree 12 := .close 57 0x409898b6847686a564a5a68585938493984380435341a621762198a084a0a4904390a980965095405310431096b886a5a095509485938493a983a953a6539053804363526152605260429832843282a1a081a271425153418431923142314031a32180214390954063405310431052103210
private theorem box27768_5_gram47_checked : box27768_5_gram47.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram47_run (by decide +kernel)

def box27768_5_gram45 : Tree 12 := .split 87 0x5094a0839053914353414031a32160214390325061509540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090535043534140314390954043109053504353414031439095404310905350435341403143909540431090535043534140314390954043109053534140314390954090434390431090534051435095405310 1 2 (35507073268829) box27768_5_gram46 box27768_5_gram47
private theorem box27768_5_gram45_checked : box27768_5_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box27768_5_gram45_run box27768_5_gram45_left_eq box27768_5_gram45_right_eq box27768_5_gram46_checked box27768_5_gram47_checked

def box27768_5_gram37 : Tree 12 := .split 7 0x82a182a773a27642a27163203210 0 5 (137568341385063) box27768_5_gram38 box27768_5_gram45
private theorem box27768_5_gram37_checked : box27768_5_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box27768_5_gram37_run box27768_5_gram37_left_eq box27768_5_gram37_right_eq box27768_5_gram38_checked box27768_5_gram45_checked

private def box27768_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram36_right.bind (run row27768Orientation.signs 13 0x732173a18271a32182a7a452764252a1a271a251632052103210))).map Grid.toRows)
private def box27768_5_gram48_run0 : Option (Grid 12) := box27768_5_gram48_run0Rows.map Grid.ofRows
private theorem box27768_5_gram48_run0_eq : (box27768_5_gram36_right.bind (run row27768Orientation.signs 13 0x732173a18271a32182a7a452764252a1a271a251632052103210)) = box27768_5_gram48_run0 := by decide +kernel

private theorem box27768_5_gram48_run : box27768_5_gram36_right.bind (run row27768Orientation.signs 13 0x732173a18271a32182a7a452764252a1a271a251632052103210) = box27768_5_gram48_run0 :=
  box27768_5_gram48_run0_eq

private def box27768_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram48_run0 0 0 0 5 (137568341385063) false).map Grid.toRows)
private def box27768_5_gram48_left : Option (Grid 12) := box27768_5_gram48_leftRows.map Grid.ofRows
private theorem box27768_5_gram48_left_eq : splitChild? row27768Orientation.signs box27768_5_gram48_run0 0 0 0 5 (137568341385063) false = box27768_5_gram48_left := by decide +kernel

private def box27768_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram48_run0 0 0 0 5 (137568341385063) true).map Grid.toRows)
private def box27768_5_gram48_right : Option (Grid 12) := box27768_5_gram48_rightRows.map Grid.ofRows
private theorem box27768_5_gram48_right_eq : splitChild? row27768Orientation.signs box27768_5_gram48_run0 0 0 0 5 (137568341385063) true = box27768_5_gram48_right := by decide +kernel

private def box27768_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram48_left.bind (run row27768Orientation.signs 7 0x9053954090534051435091505310))).map Grid.toRows)
private def box27768_5_gram49_run0 : Option (Grid 12) := box27768_5_gram49_run0Rows.map Grid.ofRows
private theorem box27768_5_gram49_run0_eq : (box27768_5_gram48_left.bind (run row27768Orientation.signs 7 0x9053954090534051435091505310)) = box27768_5_gram49_run0 := by decide +kernel

private theorem box27768_5_gram49_run : box27768_5_gram48_left.bind (run row27768Orientation.signs 7 0x9053954090534051435091505310) = box27768_5_gram49_run0 :=
  box27768_5_gram49_run0_eq

private def box27768_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram49_run0 0 0 1 2 (68554111331117) false).map Grid.toRows)
private def box27768_5_gram49_left : Option (Grid 12) := box27768_5_gram49_leftRows.map Grid.ofRows
private theorem box27768_5_gram49_left_eq : splitChild? row27768Orientation.signs box27768_5_gram49_run0 0 0 1 2 (68554111331117) false = box27768_5_gram49_left := by decide +kernel

private def box27768_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram49_run0 0 0 1 2 (68554111331117) true).map Grid.toRows)
private def box27768_5_gram49_right : Option (Grid 12) := box27768_5_gram49_rightRows.map Grid.ofRows
private theorem box27768_5_gram49_right_eq : splitChild? row27768Orientation.signs box27768_5_gram49_run0 0 0 1 2 (68554111331117) true = box27768_5_gram49_right := by decide +kernel

private def box27768_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram49_left.bind (run row27768Orientation.signs 32 0x826186b996b8618798b682b686a58593a621965086b996b898b6867176216021965096b8618798b686717621602196509640b26461526052983282a1a2719231602152103210))).map Grid.toRows)
private def box27768_5_gram50_run0 : Option (Grid 12) := box27768_5_gram50_run0Rows.map Grid.ofRows
private theorem box27768_5_gram50_run0_eq : (box27768_5_gram49_left.bind (run row27768Orientation.signs 32 0x826186b996b8618798b682b686a58593a621965086b996b898b6867176216021965096b8618798b686717621602196509640b26461526052983282a1a2719231602152103210)) = box27768_5_gram50_run0 := by decide +kernel

private def box27768_5_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram50_run0.bind (run row27768Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27768_5_gram50_run32 : Option (Grid 12) := box27768_5_gram50_run32Rows.map Grid.ofRows
private theorem box27768_5_gram50_run32_eq : (box27768_5_gram50_run0.bind (run row27768Orientation.signs 3 0x826186b996b8)) = box27768_5_gram50_run32 := by decide +kernel

private theorem box27768_5_gram50_run : box27768_5_gram49_left.bind (run row27768Orientation.signs 35 0x826186b996b8618798b682b686a58593a621965086b996b898b6867176216021965096b8618798b686717621602196509640b26461526052983282a1a2719231602152103210) = box27768_5_gram50_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0x826186b996b8618798b682b686a58593a621965086b996b898b6867176216021965096b8618798b686717621602196509640b26461526052983282a1a2719231602152103210 box27768_5_gram50_run0_eq (box27768_5_gram50_run32_eq)

def box27768_5_gram50 : Tree 12 := .close 35 0x826186b996b8618798b682b686a58593a621965086b996b898b6867176216021965096b8618798b686717621602196509640b26461526052983282a1a2719231602152103210
private theorem box27768_5_gram50_checked : box27768_5_gram50.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box27768_5_gram50_run (by decide +kernel)

private def box27768_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram49_right.bind (run row27768Orientation.signs 32 0x768387636372736276327681732186b963b996b8b39898b67154983287a175a1867182717621964071546352615260526342753252a142519231732152103210))).map Grid.toRows)
private def box27768_5_gram51_run0 : Option (Grid 12) := box27768_5_gram51_run0Rows.map Grid.ofRows
private theorem box27768_5_gram51_run0_eq : (box27768_5_gram49_right.bind (run row27768Orientation.signs 32 0x768387636372736276327681732186b963b996b8b39898b67154983287a175a1867182717621964071546352615260526342753252a142519231732152103210)) = box27768_5_gram51_run0 := by decide +kernel

private theorem box27768_5_gram51_run : box27768_5_gram49_right.bind (run row27768Orientation.signs 32 0x768387636372736276327681732186b963b996b8b39898b67154983287a175a1867182717621964071546352615260526342753252a142519231732152103210) = box27768_5_gram51_run0 :=
  box27768_5_gram51_run0_eq

def box27768_5_gram51 : Tree 12 := .close 32 0x768387636372736276327681732186b963b996b8b39898b67154983287a175a1867182717621964071546352615260526342753252a142519231732152103210
private theorem box27768_5_gram51_checked : box27768_5_gram51.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram51_run (by decide +kernel)

def box27768_5_gram49 : Tree 12 := .split 7 0x9053954090534051435091505310 1 2 (68554111331117) box27768_5_gram50 box27768_5_gram51
private theorem box27768_5_gram49_checked : box27768_5_gram49.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box27768_5_gram49_run box27768_5_gram49_left_eq box27768_5_gram49_right_eq box27768_5_gram50_checked box27768_5_gram51_checked

private def box27768_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram48_right.bind (run row27768Orientation.signs 32 0x86b996b898b6984398a084a08490a9809640864098b6a0956084a9548493804384a04390a9809640954098b6a05490438043803286717621a0214390a9409640431084a5a4757154a0548593a953905361526052a04298327532a032a251425160514051923143509150954053105210))).map Grid.toRows)
private def box27768_5_gram52_run0 : Option (Grid 12) := box27768_5_gram52_run0Rows.map Grid.ofRows
private theorem box27768_5_gram52_run0_eq : (box27768_5_gram48_right.bind (run row27768Orientation.signs 32 0x86b996b898b6984398a084a08490a9809640864098b6a0956084a9548493804384a04390a9809640954098b6a05490438043803286717621a0214390a9409640431084a5a4757154a0548593a953905361526052a04298327532a032a251425160514051923143509150954053105210)) = box27768_5_gram52_run0 := by decide +kernel

private def box27768_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram52_run0.bind (run row27768Orientation.signs 24 0x86b996b898b6984398a084a08490a9809640864098b6a0956084a9548493804384a04390a9809640954098b6a0549043))).map Grid.toRows)
private def box27768_5_gram52_run32 : Option (Grid 12) := box27768_5_gram52_run32Rows.map Grid.ofRows
private theorem box27768_5_gram52_run32_eq : (box27768_5_gram52_run0.bind (run row27768Orientation.signs 24 0x86b996b898b6984398a084a08490a9809640864098b6a0956084a9548493804384a04390a9809640954098b6a0549043)) = box27768_5_gram52_run32 := by decide +kernel

private theorem box27768_5_gram52_run : box27768_5_gram48_right.bind (run row27768Orientation.signs 56 0x86b996b898b6984398a084a08490a9809640864098b6a0956084a9548493804384a04390a9809640954098b6a05490438043803286717621a0214390a9409640431084a5a4757154a0548593a953905361526052a04298327532a032a251425160514051923143509150954053105210) = box27768_5_gram52_run32 :=
  run_from_eq row27768Orientation.signs 32 24 0x86b996b898b6984398a084a08490a9809640864098b6a0956084a9548493804384a04390a9809640954098b6a05490438043803286717621a0214390a9409640431084a5a4757154a0548593a953905361526052a04298327532a032a251425160514051923143509150954053105210 box27768_5_gram52_run0_eq (box27768_5_gram52_run32_eq)

def box27768_5_gram52 : Tree 12 := .close 56 0x86b996b898b6984398a084a08490a9809640864098b6a0956084a9548493804384a04390a9809640954098b6a05490438043803286717621a0214390a9409640431084a5a4757154a0548593a953905361526052a04298327532a032a251425160514051923143509150954053105210
private theorem box27768_5_gram52_checked : box27768_5_gram52.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram52_run (by decide +kernel)

def box27768_5_gram48 : Tree 12 := .split 13 0x732173a18271a32182a7a452764252a1a271a251632052103210 0 5 (137568341385063) box27768_5_gram49 box27768_5_gram52
private theorem box27768_5_gram48_checked : box27768_5_gram48.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box27768_5_gram48_run box27768_5_gram48_left_eq box27768_5_gram48_right_eq box27768_5_gram49_checked box27768_5_gram52_checked

def box27768_5_gram36 : Tree 12 := .split 1 0x4051 1 2 (52030592299973) box27768_5_gram37 box27768_5_gram48
private theorem box27768_5_gram36_checked : box27768_5_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box27768_5_gram36_run box27768_5_gram36_left_eq box27768_5_gram36_right_eq box27768_5_gram37_checked box27768_5_gram48_checked

private def box27768_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram35_right.bind (run row27768Orientation.signs 6 0x4390a271a251a05140515210))).map Grid.toRows)
private def box27768_5_gram53_run0 : Option (Grid 12) := box27768_5_gram53_run0Rows.map Grid.ofRows
private theorem box27768_5_gram53_run0_eq : (box27768_5_gram35_right.bind (run row27768Orientation.signs 6 0x4390a271a251a05140515210)) = box27768_5_gram53_run0 := by decide +kernel

private theorem box27768_5_gram53_run : box27768_5_gram35_right.bind (run row27768Orientation.signs 6 0x4390a271a251a05140515210) = box27768_5_gram53_run0 :=
  box27768_5_gram53_run0_eq

private def box27768_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram53_run0 0 0 1 2 (52030592299973) false).map Grid.toRows)
private def box27768_5_gram53_left : Option (Grid 12) := box27768_5_gram53_leftRows.map Grid.ofRows
private theorem box27768_5_gram53_left_eq : splitChild? row27768Orientation.signs box27768_5_gram53_run0 0 0 1 2 (52030592299973) false = box27768_5_gram53_left := by decide +kernel

private def box27768_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram53_run0 0 0 1 2 (52030592299973) true).map Grid.toRows)
private def box27768_5_gram53_right : Option (Grid 12) := box27768_5_gram53_rightRows.map Grid.ofRows
private theorem box27768_5_gram53_right_eq : splitChild? row27768Orientation.signs box27768_5_gram53_run0 0 0 1 2 (52030592299973) true = box27768_5_gram53_right := by decide +kernel

private theorem box27768_5_gram54_run : box27768_5_gram53_left.bind (run row27768Orientation.signs 0 0x0) = box27768_5_gram53_left :=
  run_from_zero row27768Orientation.signs 0 box27768_5_gram53_left

private def box27768_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram53_left 0 0 0 5 (183192446181761) false).map Grid.toRows)
private def box27768_5_gram54_left : Option (Grid 12) := box27768_5_gram54_leftRows.map Grid.ofRows
private theorem box27768_5_gram54_left_eq : splitChild? row27768Orientation.signs box27768_5_gram53_left 0 0 0 5 (183192446181761) false = box27768_5_gram54_left := by decide +kernel

private def box27768_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram53_left 0 0 0 5 (183192446181761) true).map Grid.toRows)
private def box27768_5_gram54_right : Option (Grid 12) := box27768_5_gram54_rightRows.map Grid.ofRows
private theorem box27768_5_gram54_right_eq : splitChild? row27768Orientation.signs box27768_5_gram53_left 0 0 0 5 (183192446181761) true = box27768_5_gram54_right := by decide +kernel

private def box27768_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram54_left.bind (run row27768Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27768_5_gram55_run0 : Option (Grid 12) := box27768_5_gram55_run0Rows.map Grid.ofRows
private theorem box27768_5_gram55_run0_eq : (box27768_5_gram54_left.bind (run row27768Orientation.signs 3 0x304143505310)) = box27768_5_gram55_run0 := by decide +kernel

private theorem box27768_5_gram55_run : box27768_5_gram54_left.bind (run row27768Orientation.signs 3 0x304143505310) = box27768_5_gram55_run0 :=
  box27768_5_gram55_run0_eq

def box27768_5_gram55 : Tree 12 := .close 3 0x304143505310
private theorem box27768_5_gram55_checked : box27768_5_gram55.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box27768_5_gram55_run (by decide +kernel)

private def box27768_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram54_right.bind (run row27768Orientation.signs 3 0x543143505340))).map Grid.toRows)
private def box27768_5_gram56_run0 : Option (Grid 12) := box27768_5_gram56_run0Rows.map Grid.ofRows
private theorem box27768_5_gram56_run0_eq : (box27768_5_gram54_right.bind (run row27768Orientation.signs 3 0x543143505340)) = box27768_5_gram56_run0 := by decide +kernel

private theorem box27768_5_gram56_run : box27768_5_gram54_right.bind (run row27768Orientation.signs 3 0x543143505340) = box27768_5_gram56_run0 :=
  box27768_5_gram56_run0_eq

def box27768_5_gram56 : Tree 12 := .close 3 0x543143505340
private theorem box27768_5_gram56_checked : box27768_5_gram56.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram56_run (by decide +kernel)

def box27768_5_gram54 : Tree 12 := .split 0 0x0 0 5 (183192446181761) box27768_5_gram55 box27768_5_gram56
private theorem box27768_5_gram54_checked : box27768_5_gram54.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box27768_5_gram54_run box27768_5_gram54_left_eq box27768_5_gram54_right_eq box27768_5_gram55_checked box27768_5_gram56_checked

private def box27768_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram53_right.bind (run row27768Orientation.signs 12 0xa52121a0a120a210521021a5a032a251a321502152103210))).map Grid.toRows)
private def box27768_5_gram57_run0 : Option (Grid 12) := box27768_5_gram57_run0Rows.map Grid.ofRows
private theorem box27768_5_gram57_run0_eq : (box27768_5_gram53_right.bind (run row27768Orientation.signs 12 0xa52121a0a120a210521021a5a032a251a321502152103210)) = box27768_5_gram57_run0 := by decide +kernel

private theorem box27768_5_gram57_run : box27768_5_gram53_right.bind (run row27768Orientation.signs 12 0xa52121a0a120a210521021a5a032a251a321502152103210) = box27768_5_gram57_run0 :=
  box27768_5_gram57_run0_eq

def box27768_5_gram57 : Tree 12 := .close 12 0xa52121a0a120a210521021a5a032a251a321502152103210
private theorem box27768_5_gram57_checked : box27768_5_gram57.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram57_run (by decide +kernel)

def box27768_5_gram53 : Tree 12 := .split 6 0x4390a271a251a05140515210 1 2 (52030592299973) box27768_5_gram54 box27768_5_gram57
private theorem box27768_5_gram53_checked : box27768_5_gram53.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box27768_5_gram53_run box27768_5_gram53_left_eq box27768_5_gram53_right_eq box27768_5_gram54_checked box27768_5_gram57_checked

def box27768_5_gram35 : Tree 12 := .split 1 0x52a1 0 5 (160380393783412) box27768_5_gram36 box27768_5_gram53
private theorem box27768_5_gram35_checked : box27768_5_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box27768_5_gram35_run box27768_5_gram35_left_eq box27768_5_gram35_right_eq box27768_5_gram36_checked box27768_5_gram53_checked

private def box27768_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram34_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b6983282a18671a2519231762163219640213032107154914361526042753252a142514051532143215021213063205210321082a773a27642604252a1a25142515021213052103210))).map Grid.toRows)
private def box27768_5_gram58_run0 : Option (Grid 12) := box27768_5_gram58_run0Rows.map Grid.ofRows
private theorem box27768_5_gram58_run0_eq : (box27768_5_gram34_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b6983282a18671a2519231762163219640213032107154914361526042753252a142514051532143215021213063205210321082a773a27642604252a1a25142515021213052103210)) = box27768_5_gram58_run0 := by decide +kernel

private def box27768_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram58_run0.bind (run row27768Orientation.signs 8 0x63b996b8b39898b6983282a18671a251))).map Grid.toRows)
private def box27768_5_gram58_run32 : Option (Grid 12) := box27768_5_gram58_run32Rows.map Grid.ofRows
private theorem box27768_5_gram58_run32_eq : (box27768_5_gram58_run0.bind (run row27768Orientation.signs 8 0x63b996b8b39898b6983282a18671a251)) = box27768_5_gram58_run32 := by decide +kernel

private theorem box27768_5_gram58_run : box27768_5_gram34_right.bind (run row27768Orientation.signs 40 0x63b996b8b39898b6983282a18671a2519231762163219640213032107154914361526042753252a142514051532143215021213063205210321082a773a27642604252a1a25142515021213052103210) = box27768_5_gram58_run32 :=
  run_from_eq row27768Orientation.signs 32 8 0x63b996b8b39898b6983282a18671a2519231762163219640213032107154914361526042753252a142514051532143215021213063205210321082a773a27642604252a1a25142515021213052103210 box27768_5_gram58_run0_eq (box27768_5_gram58_run32_eq)

def box27768_5_gram58 : Tree 12 := .close 40 0x63b996b8b39898b6983282a18671a2519231762163219640213032107154914361526042753252a142514051532143215021213063205210321082a773a27642604252a1a25142515021213052103210
private theorem box27768_5_gram58_checked : box27768_5_gram58.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram58_run (by decide +kernel)

def box27768_5_gram34 : Tree 12 := .split 0 0x0 1 2 (85077630362261) box27768_5_gram35 box27768_5_gram58
theorem box27768_5_gram34_checked : box27768_5_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_5_gram34_run box27768_5_gram34_left_eq box27768_5_gram34_right_eq box27768_5_gram35_checked box27768_5_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
