module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram58_left.bind (run row27658Orientation.signs 6 0xb38486534350502154718071))).map Grid.toRows)
private def box27658_9_gram59_run0 : Option (Grid 12) := box27658_9_gram59_run0Rows.map Grid.ofRows
private theorem box27658_9_gram59_run0_eq : (box27658_9_gram58_left.bind (run row27658Orientation.signs 6 0xb38486534350502154718071)) = box27658_9_gram59_run0 := by decide +kernel

private theorem box27658_9_gram59_run : box27658_9_gram58_left.bind (run row27658Orientation.signs 6 0xb38486534350502154718071) = box27658_9_gram59_run0 :=
  box27658_9_gram59_run0_eq

private def box27658_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram59_run0 0 0 0 7 (79629762084595) false).map Grid.toRows)
private def box27658_9_gram59_left : Option (Grid 12) := box27658_9_gram59_leftRows.map Grid.ofRows
private theorem box27658_9_gram59_left_eq : splitChild? row27658Orientation.signs box27658_9_gram59_run0 0 0 0 7 (79629762084595) false = box27658_9_gram59_left := by decide +kernel

private def box27658_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram59_run0 0 0 0 7 (79629762084595) true).map Grid.toRows)
private def box27658_9_gram59_right : Option (Grid 12) := box27658_9_gram59_rightRows.map Grid.ofRows
private theorem box27658_9_gram59_right_eq : splitChild? row27658Orientation.signs box27658_9_gram59_run0 0 0 0 7 (79629762084595) true = box27658_9_gram59_right := by decide +kernel

private def box27658_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram59_left.bind (run row27658Orientation.signs 7 0x21305074b0838073407132707310))).map Grid.toRows)
private def box27658_9_gram60_run0 : Option (Grid 12) := box27658_9_gram60_run0Rows.map Grid.ofRows
private theorem box27658_9_gram60_run0_eq : (box27658_9_gram59_left.bind (run row27658Orientation.signs 7 0x21305074b0838073407132707310)) = box27658_9_gram60_run0 := by decide +kernel

private theorem box27658_9_gram60_run : box27658_9_gram59_left.bind (run row27658Orientation.signs 7 0x21305074b0838073407132707310) = box27658_9_gram60_run0 :=
  box27658_9_gram60_run0_eq

private def box27658_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram60_run0 0 0 1 7 (-109150172965077) false).map Grid.toRows)
private def box27658_9_gram60_left : Option (Grid 12) := box27658_9_gram60_leftRows.map Grid.ofRows
private theorem box27658_9_gram60_left_eq : splitChild? row27658Orientation.signs box27658_9_gram60_run0 0 0 1 7 (-109150172965077) false = box27658_9_gram60_left := by decide +kernel

private def box27658_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram60_run0 0 0 1 7 (-109150172965077) true).map Grid.toRows)
private def box27658_9_gram60_right : Option (Grid 12) := box27658_9_gram60_rightRows.map Grid.ofRows
private theorem box27658_9_gram60_right_eq : splitChild? row27658Orientation.signs box27658_9_gram60_run0 0 0 1 7 (-109150172965077) true = box27658_9_gram60_right := by decide +kernel

private def box27658_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram60_left.bind (run row27658Orientation.signs 24 0xb2909270b184b193905391529270974095409140b384b084905340515341954054714371527180715071437021707310))).map Grid.toRows)
private def box27658_9_gram61_run0 : Option (Grid 12) := box27658_9_gram61_run0Rows.map Grid.ofRows
private theorem box27658_9_gram61_run0_eq : (box27658_9_gram60_left.bind (run row27658Orientation.signs 24 0xb2909270b184b193905391529270974095409140b384b084905340515341954054714371527180715071437021707310)) = box27658_9_gram61_run0 := by decide +kernel

private theorem box27658_9_gram61_run : box27658_9_gram60_left.bind (run row27658Orientation.signs 24 0xb2909270b184b193905391529270974095409140b384b084905340515341954054714371527180715071437021707310) = box27658_9_gram61_run0 :=
  box27658_9_gram61_run0_eq

private def box27658_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram61_run0 0 0 0 7 (73998526562327) false).map Grid.toRows)
private def box27658_9_gram61_left : Option (Grid 12) := box27658_9_gram61_leftRows.map Grid.ofRows
private theorem box27658_9_gram61_left_eq : splitChild? row27658Orientation.signs box27658_9_gram61_run0 0 0 0 7 (73998526562327) false = box27658_9_gram61_left := by decide +kernel

private def box27658_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram61_run0 0 0 0 7 (73998526562327) true).map Grid.toRows)
private def box27658_9_gram61_right : Option (Grid 12) := box27658_9_gram61_rightRows.map Grid.ofRows
private theorem box27658_9_gram61_right_eq : splitChild? row27658Orientation.signs box27658_9_gram61_run0 0 0 0 7 (73998526562327) true = box27658_9_gram61_right := by decide +kernel

private def box27658_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram61_left.bind (run row27658Orientation.signs 32 0xb2a5a265b59365939562b35263526532b2815341437065bab296b5938193b6814051534186219870437092708270974095408130b3849073807361324371827152715071407132709170217097407310))).map Grid.toRows)
private def box27658_9_gram62_run0 : Option (Grid 12) := box27658_9_gram62_run0Rows.map Grid.ofRows
private theorem box27658_9_gram62_run0_eq : (box27658_9_gram61_left.bind (run row27658Orientation.signs 32 0xb2a5a265b59365939562b35263526532b2815341437065bab296b5938193b6814051534186219870437092708270974095408130b3849073807361324371827152715071407132709170217097407310)) = box27658_9_gram62_run0 := by decide +kernel

private def box27658_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram62_run0.bind (run row27658Orientation.signs 8 0xb2a5a265b59365939562b35263526532))).map Grid.toRows)
private def box27658_9_gram62_run32 : Option (Grid 12) := box27658_9_gram62_run32Rows.map Grid.ofRows
private theorem box27658_9_gram62_run32_eq : (box27658_9_gram62_run0.bind (run row27658Orientation.signs 8 0xb2a5a265b59365939562b35263526532)) = box27658_9_gram62_run32 := by decide +kernel

private theorem box27658_9_gram62_run : box27658_9_gram61_left.bind (run row27658Orientation.signs 40 0xb2a5a265b59365939562b35263526532b2815341437065bab296b5938193b6814051534186219870437092708270974095408130b3849073807361324371827152715071407132709170217097407310) = box27658_9_gram62_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb2a5a265b59365939562b35263526532b2815341437065bab296b5938193b6814051534186219870437092708270974095408130b3849073807361324371827152715071407132709170217097407310 box27658_9_gram62_run0_eq (box27658_9_gram62_run32_eq)

def box27658_9_gram62 : Tree 12 := .close 40 0xb2a5a265b59365939562b35263526532b2815341437065bab296b5938193b6814051534186219870437092708270974095408130b3849073807361324371827152715071407132709170217097407310
private theorem box27658_9_gram62_checked : box27658_9_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram62_run (by decide +kernel)

private def box27658_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram61_right.bind (run row27658Orientation.signs 32 0x956292709740954065bab5a6b6a5b5939053b3526532b261b6219540b19391739053b352b1526152954065ba6397b296b6a565326132b281b621974065ba6397b296b6a59174b593b19391739253905365325341b621927097409540b3849174907376326132b28143718271527150713270217097407310))).map Grid.toRows)
private def box27658_9_gram63_run0 : Option (Grid 12) := box27658_9_gram63_run0Rows.map Grid.ofRows
private theorem box27658_9_gram63_run0_eq : (box27658_9_gram61_right.bind (run row27658Orientation.signs 32 0x956292709740954065bab5a6b6a5b5939053b3526532b261b6219540b19391739053b352b1526152954065ba6397b296b6a565326132b281b621974065ba6397b296b6a59174b593b19391739253905365325341b621927097409540b3849174907376326132b28143718271527150713270217097407310)) = box27658_9_gram63_run0 := by decide +kernel

private def box27658_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram63_run0.bind (run row27658Orientation.signs 28 0x956292709740954065bab5a6b6a5b5939053b3526532b261b6219540b19391739053b352b1526152954065ba6397b296b6a565326132b281))).map Grid.toRows)
private def box27658_9_gram63_run32 : Option (Grid 12) := box27658_9_gram63_run32Rows.map Grid.ofRows
private theorem box27658_9_gram63_run32_eq : (box27658_9_gram63_run0.bind (run row27658Orientation.signs 28 0x956292709740954065bab5a6b6a5b5939053b3526532b261b6219540b19391739053b352b1526152954065ba6397b296b6a565326132b281)) = box27658_9_gram63_run32 := by decide +kernel

private theorem box27658_9_gram63_run : box27658_9_gram61_right.bind (run row27658Orientation.signs 60 0x956292709740954065bab5a6b6a5b5939053b3526532b261b6219540b19391739053b352b1526152954065ba6397b296b6a565326132b281b621974065ba6397b296b6a59174b593b19391739253905365325341b621927097409540b3849174907376326132b28143718271527150713270217097407310) = box27658_9_gram63_run32 :=
  run_from_eq row27658Orientation.signs 32 28 0x956292709740954065bab5a6b6a5b5939053b3526532b261b6219540b19391739053b352b1526152954065ba6397b296b6a565326132b281b621974065ba6397b296b6a59174b593b19391739253905365325341b621927097409540b3849174907376326132b28143718271527150713270217097407310 box27658_9_gram63_run0_eq (box27658_9_gram63_run32_eq)

def box27658_9_gram63 : Tree 12 := .close 60 0x956292709740954065bab5a6b6a5b5939053b3526532b261b6219540b19391739053b352b1526152954065ba6397b296b6a565326132b281b621974065ba6397b296b6a59174b593b19391739253905365325341b621927097409540b3849174907376326132b28143718271527150713270217097407310
private theorem box27658_9_gram63_checked : box27658_9_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram63_run (by decide +kernel)

def box27658_9_gram61 : Tree 12 := .split 24 0xb2909270b184b193905391529270974095409140b384b084905340515341954054714371527180715071437021707310 0 7 (73998526562327) box27658_9_gram62 box27658_9_gram63
private theorem box27658_9_gram61_checked : box27658_9_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram61_run box27658_9_gram61_left_eq box27658_9_gram61_right_eq box27658_9_gram62_checked box27658_9_gram63_checked

private def box27658_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram60_right.bind (run row27658Orientation.signs 32 0x329592659563956263526532927065ba63959053b62165bab2966152b2818271b621954065bab296b1848193b6219870927098409740b540b296b284b184b0849174b1938193925390539152b28198708470974095409140b3849253905361324251405153418270b17043509540b2403210b08480736152547143718271527142715071407142515021327021707310))).map Grid.toRows)
private def box27658_9_gram64_run0 : Option (Grid 12) := box27658_9_gram64_run0Rows.map Grid.ofRows
private theorem box27658_9_gram64_run0_eq : (box27658_9_gram60_right.bind (run row27658Orientation.signs 32 0x329592659563956263526532927065ba63959053b62165bab2966152b2818271b621954065bab296b1848193b6219870927098409740b540b296b284b184b0849174b1938193925390539152b28198708470974095409140b3849253905361324251405153418270b17043509540b2403210b08480736152547143718271527142715071407142515021327021707310)) = box27658_9_gram64_run0 := by decide +kernel

private def box27658_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram64_run0.bind (run row27658Orientation.signs 32 0x329592659563956263526532927065ba63959053b62165bab2966152b2818271b621954065bab296b1848193b6219870927098409740b540b296b284b184b0849174b1938193925390539152b2819870))).map Grid.toRows)
private def box27658_9_gram64_run32 : Option (Grid 12) := box27658_9_gram64_run32Rows.map Grid.ofRows
private theorem box27658_9_gram64_run32_eq : (box27658_9_gram64_run0.bind (run row27658Orientation.signs 32 0x329592659563956263526532927065ba63959053b62165bab2966152b2818271b621954065bab296b1848193b6219870927098409740b540b296b284b184b0849174b1938193925390539152b2819870)) = box27658_9_gram64_run32 := by decide +kernel

private def box27658_9_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram64_run32.bind (run row27658Orientation.signs 8 0x329592659563956263526532927065ba))).map Grid.toRows)
private def box27658_9_gram64_run64 : Option (Grid 12) := box27658_9_gram64_run64Rows.map Grid.ofRows
private theorem box27658_9_gram64_run64_eq : (box27658_9_gram64_run32.bind (run row27658Orientation.signs 8 0x329592659563956263526532927065ba)) = box27658_9_gram64_run64 := by decide +kernel

private theorem box27658_9_gram64_run : box27658_9_gram60_right.bind (run row27658Orientation.signs 72 0x329592659563956263526532927065ba63959053b62165bab2966152b2818271b621954065bab296b1848193b6219870927098409740b540b296b284b184b0849174b1938193925390539152b28198708470974095409140b3849253905361324251405153418270b17043509540b2403210b08480736152547143718271527142715071407142515021327021707310) = box27658_9_gram64_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0x329592659563956263526532927065ba63959053b62165bab2966152b2818271b621954065bab296b1848193b6219870927098409740b540b296b284b184b0849174b1938193925390539152b28198708470974095409140b3849253905361324251405153418270b17043509540b2403210b08480736152547143718271527142715071407142515021327021707310 box27658_9_gram64_run0_eq (run_from_eq row27658Orientation.signs 32 8 0x329592659563956263526532927065ba63959053b62165bab2966152b2818271b621954065bab296b1848193b6219870927098409740b540b296b284b184b0849174b1938193925390539152b2819870 box27658_9_gram64_run32_eq (box27658_9_gram64_run64_eq))

def box27658_9_gram64 : Tree 12 := .close 72 0x329592659563956263526532927065ba63959053b62165bab2966152b2818271b621954065bab296b1848193b6219870927098409740b540b296b284b184b0849174b1938193925390539152b28198708470974095409140b3849253905361324251405153418270b17043509540b2403210b08480736152547143718271527142715071407142515021327021707310
private theorem box27658_9_gram64_checked : box27658_9_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram64_run (by decide +kernel)

def box27658_9_gram60 : Tree 12 := .split 7 0x21305074b0838073407132707310 1 7 (-109150172965077) box27658_9_gram61 box27658_9_gram64
private theorem box27658_9_gram60_checked : box27658_9_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram60_run box27658_9_gram60_left_eq box27658_9_gram60_right_eq box27658_9_gram61_checked box27658_9_gram64_checked

private def box27658_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram59_right.bind (run row27658Orientation.signs 6 0xb08321308071437032707310))).map Grid.toRows)
private def box27658_9_gram65_run0 : Option (Grid 12) := box27658_9_gram65_run0Rows.map Grid.ofRows
private theorem box27658_9_gram65_run0_eq : (box27658_9_gram59_right.bind (run row27658Orientation.signs 6 0xb08321308071437032707310)) = box27658_9_gram65_run0 := by decide +kernel

private theorem box27658_9_gram65_run : box27658_9_gram59_right.bind (run row27658Orientation.signs 6 0xb08321308071437032707310) = box27658_9_gram65_run0 :=
  box27658_9_gram65_run0_eq

private def box27658_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram65_run0 0 0 1 7 (-109150172965077) false).map Grid.toRows)
private def box27658_9_gram65_left : Option (Grid 12) := box27658_9_gram65_leftRows.map Grid.ofRows
private theorem box27658_9_gram65_left_eq : splitChild? row27658Orientation.signs box27658_9_gram65_run0 0 0 1 7 (-109150172965077) false = box27658_9_gram65_left := by decide +kernel

private def box27658_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram65_run0 0 0 1 7 (-109150172965077) true).map Grid.toRows)
private def box27658_9_gram65_right : Option (Grid 12) := box27658_9_gram65_rightRows.map Grid.ofRows
private theorem box27658_9_gram65_right_eq : splitChild? row27658Orientation.signs box27658_9_gram65_run0 0 0 1 7 (-109150172965077) true = box27658_9_gram65_right := by decide +kernel

private def box27658_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram65_left.bind (run row27658Orientation.signs 21 0x954065ba9174b59390539740954090539540534150414031a175b3846172763254714371507132707310))).map Grid.toRows)
private def box27658_9_gram66_run0 : Option (Grid 12) := box27658_9_gram66_run0Rows.map Grid.ofRows
private theorem box27658_9_gram66_run0_eq : (box27658_9_gram65_left.bind (run row27658Orientation.signs 21 0x954065ba9174b59390539740954090539540534150414031a175b3846172763254714371507132707310)) = box27658_9_gram66_run0 := by decide +kernel

private theorem box27658_9_gram66_run : box27658_9_gram65_left.bind (run row27658Orientation.signs 21 0x954065ba9174b59390539740954090539540534150414031a175b3846172763254714371507132707310) = box27658_9_gram66_run0 :=
  box27658_9_gram66_run0_eq

private def box27658_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram66_run0 0 0 0 7 (85260997606863) false).map Grid.toRows)
private def box27658_9_gram66_left : Option (Grid 12) := box27658_9_gram66_leftRows.map Grid.ofRows
private theorem box27658_9_gram66_left_eq : splitChild? row27658Orientation.signs box27658_9_gram66_run0 0 0 0 7 (85260997606863) false = box27658_9_gram66_left := by decide +kernel

private def box27658_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram66_run0 0 0 0 7 (85260997606863) true).map Grid.toRows)
private def box27658_9_gram66_right : Option (Grid 12) := box27658_9_gram66_rightRows.map Grid.ofRows
private theorem box27658_9_gram66_right_eq : splitChild? row27658Orientation.signs box27658_9_gram66_run0 0 0 0 7 (85260997606863) true = box27658_9_gram66_right := by decide +kernel

private def box27658_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram66_left.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a9509740954065bab296b6a5b593b1939053a152a052a351b621954065bab296a2969174b593b193917390536532b281b6219270a95097409540b296b6a59174b593b1935273917392539053a0526532b28182715271405153414031b29092702170974095402130b3849174b193b08391736173807390537632613243715071327097407310))).map Grid.toRows)
private def box27658_9_gram67_run0 : Option (Grid 12) := box27658_9_gram67_run0Rows.map Grid.ofRows
private theorem box27658_9_gram67_run0_eq : (box27658_9_gram66_left.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a9509740954065bab296b6a5b593b1939053a152a052a351b621954065bab296a2969174b593b193917390536532b281b6219270a95097409540b296b6a59174b593b1935273917392539053a0526532b28182715271405153414031b29092702170974095402130b3849174b193b08391736173807390537632613243715071327097407310)) = box27658_9_gram67_run0 := by decide +kernel

private def box27658_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram67_run0.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a9509740954065bab296b6a5b593b1939053a152a052a351b621954065bab296a2969174b593b193917390536532b281b6219270a95097409540b296b6a59174b593b1935273))).map Grid.toRows)
private def box27658_9_gram67_run32 : Option (Grid 12) := box27658_9_gram67_run32Rows.map Grid.ofRows
private theorem box27658_9_gram67_run32_eq : (box27658_9_gram67_run0.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a9509740954065bab296b6a5b593b1939053a152a052a351b621954065bab296a2969174b593b193917390536532b281b6219270a95097409540b296b6a59174b593b1935273)) = box27658_9_gram67_run32 := by decide +kernel

private def box27658_9_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram67_run32.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a95097409540))).map Grid.toRows)
private def box27658_9_gram67_run64 : Option (Grid 12) := box27658_9_gram67_run64Rows.map Grid.ofRows
private theorem box27658_9_gram67_run64_eq : (box27658_9_gram67_run32.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a95097409540)) = box27658_9_gram67_run64 := by decide +kernel

private def box27658_9_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram67_run64.bind (run row27658Orientation.signs 7 0xb2a3a263b253b5a2b3a2a352b281))).map Grid.toRows)
private def box27658_9_gram67_run96 : Option (Grid 12) := box27658_9_gram67_run96Rows.map Grid.ofRows
private theorem box27658_9_gram67_run96_eq : (box27658_9_gram67_run64.bind (run row27658Orientation.signs 7 0xb2a3a263b253b5a2b3a2a352b281)) = box27658_9_gram67_run96 := by decide +kernel

private theorem box27658_9_gram67_run : box27658_9_gram66_left.bind (run row27658Orientation.signs 103 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a9509740954065bab296b6a5b593b1939053a152a052a351b621954065bab296a2969174b593b193917390536532b281b6219270a95097409540b296b6a59174b593b1935273917392539053a0526532b28182715271405153414031b29092702170974095402130b3849174b193b08391736173807390537632613243715071327097407310) = box27658_9_gram67_run96 :=
  run_from_eq row27658Orientation.signs 32 71 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a9509740954065bab296b6a5b593b1939053a152a052a351b621954065bab296a2969174b593b193917390536532b281b6219270a95097409540b296b6a59174b593b1935273917392539053a0526532b28182715271405153414031b29092702170974095402130b3849174b193b08391736173807390537632613243715071327097407310 box27658_9_gram67_run0_eq (run_from_eq row27658Orientation.signs 32 39 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a9509740954065bab296b6a5b593b1939053a152a052a351b621954065bab296a2969174b593b193917390536532b281b6219270a95097409540b296b6a59174b593b1935273 box27658_9_gram67_run32_eq (run_from_eq row27658Orientation.signs 32 7 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a95097409540 box27658_9_gram67_run64_eq (box27658_9_gram67_run96_eq)))

def box27658_9_gram67 : Tree 12 := .close 103 0xb2a3a263b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a975a175b593b193a763a263a753b352a352b740a3b9a9b6a296b6a5b2a5a265b593b083b352b261b621a3219270a9509740954065bab296b6a5b593b1939053a152a052a351b621954065bab296a2969174b593b193917390536532b281b6219270a95097409540b296b6a59174b593b1935273917392539053a0526532b28182715271405153414031b29092702170974095402130b3849174b193b08391736173807390537632613243715071327097407310
private theorem box27658_9_gram67_checked : box27658_9_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram67_run (by decide +kernel)

private def box27658_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram66_right.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b59365735273a763a753a35276325341a321b790a3b96397a9b6b6a5a265a165b384b593b193b08365738273527391736173763261324371a35153414370327097407310))).map Grid.toRows)
private def box27658_9_gram68_run0 : Option (Grid 12) := box27658_9_gram68_run0Rows.map Grid.ofRows
private theorem box27658_9_gram68_run0_eq : (box27658_9_gram66_right.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b59365735273a763a753a35276325341a321b790a3b96397a9b6b6a5a265a165b384b593b193b08365738273527391736173763261324371a35153414370327097407310)) = box27658_9_gram68_run0 := by decide +kernel

private def box27658_9_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram68_run0.bind (run row27658Orientation.signs 12 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b5936573))).map Grid.toRows)
private def box27658_9_gram68_run32 : Option (Grid 12) := box27658_9_gram68_run32Rows.map Grid.ofRows
private theorem box27658_9_gram68_run32_eq : (box27658_9_gram68_run0.bind (run row27658Orientation.signs 12 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b5936573)) = box27658_9_gram68_run32 := by decide +kernel

private theorem box27658_9_gram68_run : box27658_9_gram66_right.bind (run row27658Orientation.signs 44 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b59365735273a763a753a35276325341a321b790a3b96397a9b6b6a5a265a165b384b593b193b08365738273527391736173763261324371a35153414370327097407310) = box27658_9_gram68_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b59365735273a763a753a35276325341a321b790a3b96397a9b6b6a5a265a165b384b593b193b08365738273527391736173763261324371a35153414370327097407310 box27658_9_gram68_run0_eq (box27658_9_gram68_run32_eq)

def box27658_9_gram68 : Tree 12 := .close 44 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b59365735273a763a753a35276325341a321b790a3b96397a9b6b6a5a265a165b384b593b193b08365738273527391736173763261324371a35153414370327097407310
private theorem box27658_9_gram68_checked : box27658_9_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram68_run (by decide +kernel)

def box27658_9_gram66 : Tree 12 := .split 21 0x954065ba9174b59390539740954090539540534150414031a175b3846172763254714371507132707310 0 7 (85260997606863) box27658_9_gram67 box27658_9_gram68
private theorem box27658_9_gram66_checked : box27658_9_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram66_run box27658_9_gram66_left_eq box27658_9_gram66_right_eq box27658_9_gram67_checked box27658_9_gram68_checked

private def box27658_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram65_right.bind (run row27658Orientation.signs 16 0xb1939540917591749053974095409053534150419540b3845471437150714071))).map Grid.toRows)
private def box27658_9_gram69_run0 : Option (Grid 12) := box27658_9_gram69_run0Rows.map Grid.ofRows
private theorem box27658_9_gram69_run0_eq : (box27658_9_gram65_right.bind (run row27658Orientation.signs 16 0xb1939540917591749053974095409053534150419540b3845471437150714071)) = box27658_9_gram69_run0 := by decide +kernel

private theorem box27658_9_gram69_run : box27658_9_gram65_right.bind (run row27658Orientation.signs 16 0xb1939540917591749053974095409053534150419540b3845471437150714071) = box27658_9_gram69_run0 :=
  box27658_9_gram69_run0_eq

private def box27658_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram69_run0 0 0 0 7 (85260997606863) false).map Grid.toRows)
private def box27658_9_gram69_left : Option (Grid 12) := box27658_9_gram69_leftRows.map Grid.ofRows
private theorem box27658_9_gram69_left_eq : splitChild? row27658Orientation.signs box27658_9_gram69_run0 0 0 0 7 (85260997606863) false = box27658_9_gram69_left := by decide +kernel

private def box27658_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram69_run0 0 0 0 7 (85260997606863) true).map Grid.toRows)
private def box27658_9_gram69_right : Option (Grid 12) := box27658_9_gram69_rightRows.map Grid.ofRows
private theorem box27658_9_gram69_right_eq : splitChild? row27658Orientation.signs box27658_9_gram69_run0 0 0 0 7 (85260997606863) true = box27658_9_gram69_right := by decide +kernel

private def box27658_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram69_left.bind (run row27658Orientation.signs 32 0x9563635265bab593b6219540b296b6a5b284b184b593925390536532b28142515341b2908470927082709540b384b084807361324371527150714071327021707310))).map Grid.toRows)
private def box27658_9_gram70_run0 : Option (Grid 12) := box27658_9_gram70_run0Rows.map Grid.ofRows
private theorem box27658_9_gram70_run0_eq : (box27658_9_gram69_left.bind (run row27658Orientation.signs 32 0x9563635265bab593b6219540b296b6a5b284b184b593925390536532b28142515341b2908470927082709540b384b084807361324371527150714071327021707310)) = box27658_9_gram70_run0 := by decide +kernel

private def box27658_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram70_run0.bind (run row27658Orientation.signs 1 0x9563))).map Grid.toRows)
private def box27658_9_gram70_run32 : Option (Grid 12) := box27658_9_gram70_run32Rows.map Grid.ofRows
private theorem box27658_9_gram70_run32_eq : (box27658_9_gram70_run0.bind (run row27658Orientation.signs 1 0x9563)) = box27658_9_gram70_run32 := by decide +kernel

private theorem box27658_9_gram70_run : box27658_9_gram69_left.bind (run row27658Orientation.signs 33 0x9563635265bab593b6219540b296b6a5b284b184b593925390536532b28142515341b2908470927082709540b384b084807361324371527150714071327021707310) = box27658_9_gram70_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x9563635265bab593b6219540b296b6a5b284b184b593925390536532b28142515341b2908470927082709540b384b084807361324371527150714071327021707310 box27658_9_gram70_run0_eq (box27658_9_gram70_run32_eq)

def box27658_9_gram70 : Tree 12 := .close 33 0x9563635265bab593b6219540b296b6a5b284b184b593925390536532b28142515341b2908470927082709540b384b084807361324371527150714071327021707310
private theorem box27658_9_gram70_checked : box27658_9_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram70_run (by decide +kernel)

private def box27658_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram69_right.bind (run row27658Orientation.signs 32 0xb2a5b593b253b5a2b352b281a296b2a5b593b1939173a263a952a3529270a3b9a29691749053a3519270a950974095409053a152a052a2969270a950974095409053a0528271527140515341b29092702170974095402130b384b0849053437180715071407132707310))).map Grid.toRows)
private def box27658_9_gram71_run0 : Option (Grid 12) := box27658_9_gram71_run0Rows.map Grid.ofRows
private theorem box27658_9_gram71_run0_eq : (box27658_9_gram69_right.bind (run row27658Orientation.signs 32 0xb2a5b593b253b5a2b352b281a296b2a5b593b1939173a263a952a3529270a3b9a29691749053a3519270a950974095409053a152a052a2969270a950974095409053a0528271527140515341b29092702170974095402130b384b0849053437180715071407132707310)) = box27658_9_gram71_run0 := by decide +kernel

private def box27658_9_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram71_run0.bind (run row27658Orientation.signs 21 0xb2a5b593b253b5a2b352b281a296b2a5b593b1939173a263a952a3529270a3b9a29691749053a3519270))).map Grid.toRows)
private def box27658_9_gram71_run32 : Option (Grid 12) := box27658_9_gram71_run32Rows.map Grid.ofRows
private theorem box27658_9_gram71_run32_eq : (box27658_9_gram71_run0.bind (run row27658Orientation.signs 21 0xb2a5b593b253b5a2b352b281a296b2a5b593b1939173a263a952a3529270a3b9a29691749053a3519270)) = box27658_9_gram71_run32 := by decide +kernel

private theorem box27658_9_gram71_run : box27658_9_gram69_right.bind (run row27658Orientation.signs 53 0xb2a5b593b253b5a2b352b281a296b2a5b593b1939173a263a952a3529270a3b9a29691749053a3519270a950974095409053a152a052a2969270a950974095409053a0528271527140515341b29092702170974095402130b384b0849053437180715071407132707310) = box27658_9_gram71_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0xb2a5b593b253b5a2b352b281a296b2a5b593b1939173a263a952a3529270a3b9a29691749053a3519270a950974095409053a152a052a2969270a950974095409053a0528271527140515341b29092702170974095402130b384b0849053437180715071407132707310 box27658_9_gram71_run0_eq (box27658_9_gram71_run32_eq)

def box27658_9_gram71 : Tree 12 := .close 53 0xb2a5b593b253b5a2b352b281a296b2a5b593b1939173a263a952a3529270a3b9a29691749053a3519270a950974095409053a152a052a2969270a950974095409053a0528271527140515341b29092702170974095402130b384b0849053437180715071407132707310
private theorem box27658_9_gram71_checked : box27658_9_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram71_run (by decide +kernel)

def box27658_9_gram69 : Tree 12 := .split 16 0xb1939540917591749053974095409053534150419540b3845471437150714071 0 7 (85260997606863) box27658_9_gram70 box27658_9_gram71
private theorem box27658_9_gram69_checked : box27658_9_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram69_run box27658_9_gram69_left_eq box27658_9_gram69_right_eq box27658_9_gram70_checked box27658_9_gram71_checked

def box27658_9_gram65 : Tree 12 := .split 6 0xb08321308071437032707310 1 7 (-109150172965077) box27658_9_gram66 box27658_9_gram69
private theorem box27658_9_gram65_checked : box27658_9_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram65_run box27658_9_gram65_left_eq box27658_9_gram65_right_eq box27658_9_gram66_checked box27658_9_gram69_checked

def box27658_9_gram59 : Tree 12 := .split 6 0xb38486534350502154718071 0 7 (79629762084595) box27658_9_gram60 box27658_9_gram65
theorem box27658_9_gram59_checked : box27658_9_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram59_run box27658_9_gram59_left_eq box27658_9_gram59_right_eq box27658_9_gram60_checked box27658_9_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
