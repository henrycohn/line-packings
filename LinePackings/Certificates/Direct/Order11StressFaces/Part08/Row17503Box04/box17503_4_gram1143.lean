module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1111_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083))).map Grid.toRows)
private def box17503_4_gram1143_run0 : Option (Grid 11) := box17503_4_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1143_run0_eq : (box17503_4_gram1111_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083)) = box17503_4_gram1143_run0 := by decide +kernel

private theorem box17503_4_gram1143_run : box17503_4_gram1111_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083) = box17503_4_gram1143_run0 :=
  box17503_4_gram1143_run0_eq

private def box17503_4_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1143_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram1143_left : Option (Grid 11) := box17503_4_gram1143_leftRows.map Grid.ofRows
private theorem box17503_4_gram1143_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1143_run0 0 0 1 8 (171556306646228) false = box17503_4_gram1143_left := by decide +kernel

private def box17503_4_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1143_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram1143_right : Option (Grid 11) := box17503_4_gram1143_rightRows.map Grid.ofRows
private theorem box17503_4_gram1143_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1143_run0 0 0 1 8 (171556306646228) true = box17503_4_gram1143_right := by decide +kernel

private def box17503_4_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1143_left.bind (run row17503Orientation.signs 6 0x9381918484a14381a0818031))).map Grid.toRows)
private def box17503_4_gram1144_run0 : Option (Grid 11) := box17503_4_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1144_run0_eq : (box17503_4_gram1143_left.bind (run row17503Orientation.signs 6 0x9381918484a14381a0818031)) = box17503_4_gram1144_run0 := by decide +kernel

private theorem box17503_4_gram1144_run : box17503_4_gram1143_left.bind (run row17503Orientation.signs 6 0x9381918484a14381a0818031) = box17503_4_gram1144_run0 :=
  box17503_4_gram1144_run0_eq

private def box17503_4_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1144_run0 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram1144_left : Option (Grid 11) := box17503_4_gram1144_leftRows.map Grid.ofRows
private theorem box17503_4_gram1144_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1144_run0 0 0 8 10 (-4128141779637) false = box17503_4_gram1144_left := by decide +kernel

private def box17503_4_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1144_run0 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram1144_right : Option (Grid 11) := box17503_4_gram1144_rightRows.map Grid.ofRows
private theorem box17503_4_gram1144_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1144_run0 0 0 8 10 (-4128141779637) true = box17503_4_gram1144_right := by decide +kernel

private theorem box17503_4_gram1145_run : box17503_4_gram1144_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1144_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1144_left

private def box17503_4_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1144_left 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1145_left : Option (Grid 11) := box17503_4_gram1145_leftRows.map Grid.ofRows
private theorem box17503_4_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1144_left 0 0 1 10 (157919275764189) false = box17503_4_gram1145_left := by decide +kernel

private def box17503_4_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1144_left 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1145_right : Option (Grid 11) := box17503_4_gram1145_rightRows.map Grid.ofRows
private theorem box17503_4_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1144_left 0 0 1 10 (157919275764189) true = box17503_4_gram1145_right := by decide +kernel

private def box17503_4_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1145_left.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a28582a0a28582a0a285918382a0a28582a0a25151a84398918484a140a1a381a081))).map Grid.toRows)
private def box17503_4_gram1146_run0 : Option (Grid 11) := box17503_4_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1146_run0_eq : (box17503_4_gram1145_left.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a28582a0a28582a0a285918382a0a28582a0a25151a84398918484a140a1a381a081)) = box17503_4_gram1146_run0 := by decide +kernel

private def box17503_4_gram1146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1146_run0.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a28582a0a28582a0a285918382a0a28582a0))).map Grid.toRows)
private def box17503_4_gram1146_run8 : Option (Grid 11) := box17503_4_gram1146_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1146_run8_eq : (box17503_4_gram1146_run0.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a28582a0a28582a0a285918382a0a28582a0)) = box17503_4_gram1146_run8 := by decide +kernel

private def box17503_4_gram1146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1146_run8.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a285))).map Grid.toRows)
private def box17503_4_gram1146_run16 : Option (Grid 11) := box17503_4_gram1146_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1146_run16_eq : (box17503_4_gram1146_run8.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a285)) = box17503_4_gram1146_run16 := by decide +kernel

private def box17503_4_gram1146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1146_run16.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a0))).map Grid.toRows)
private def box17503_4_gram1146_run24 : Option (Grid 11) := box17503_4_gram1146_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1146_run24_eq : (box17503_4_gram1146_run16.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a0)) = box17503_4_gram1146_run24 := by decide +kernel

private def box17503_4_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1146_run24.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285))).map Grid.toRows)
private def box17503_4_gram1146_run32 : Option (Grid 11) := box17503_4_gram1146_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1146_run32_eq : (box17503_4_gram1146_run24.bind (run row17503Orientation.signs 8 0x943242a1923143212130321021a442933240213093a8429892a8a285)) = box17503_4_gram1146_run32 := by decide +kernel

private def box17503_4_gram1146_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1146_run32.bind (run row17503Orientation.signs 6 0x943242a19231432121303210))).map Grid.toRows)
private def box17503_4_gram1146_run40 : Option (Grid 11) := box17503_4_gram1146_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1146_run40_eq : (box17503_4_gram1146_run32.bind (run row17503Orientation.signs 6 0x943242a19231432121303210)) = box17503_4_gram1146_run40 := by decide +kernel

private theorem box17503_4_gram1146_run : box17503_4_gram1145_left.bind (run row17503Orientation.signs 46 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a28582a0a28582a0a285918382a0a28582a0a25151a84398918484a140a1a381a081) = box17503_4_gram1146_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a28582a0a28582a0a285918382a0a28582a0a25151a84398918484a140a1a381a081 box17503_4_gram1146_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a28582a0a28582a0a285918382a0a28582a0 box17503_4_gram1146_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a285 box17503_4_gram1146_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a0 box17503_4_gram1146_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1923143212130321021a442933240213093a8429892a8a285 box17503_4_gram1146_run32_eq (box17503_4_gram1146_run40_eq)))))

def box17503_4_gram1146 : Tree 11 := .close 46 0x943242a1923143212130321021a442933240213093a8429892a8a285a94182a032404298a2859183923182a042a0213093a832a8a285a94182a0a28582a0a28582a0a285918382a0a28582a0a25151a84398918484a140a1a381a081
private theorem box17503_4_gram1146_checked : box17503_4_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1145_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1146_run (by decide +kernel)

private def box17503_4_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1145_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a054a1a25151a4918354a153a851a851a4a381a371a041))).map Grid.toRows)
private def box17503_4_gram1147_run0 : Option (Grid 11) := box17503_4_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1147_run0_eq : (box17503_4_gram1145_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a054a1a25151a4918354a153a851a851a4a381a371a041)) = box17503_4_gram1147_run0 := by decide +kernel

private def box17503_4_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1147_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a054a1a25151a4))).map Grid.toRows)
private def box17503_4_gram1147_run8 : Option (Grid 11) := box17503_4_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1147_run8_eq : (box17503_4_gram1147_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a054a1a25151a4)) = box17503_4_gram1147_run8 := by decide +kernel

private def box17503_4_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1147_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a28582a0))).map Grid.toRows)
private def box17503_4_gram1147_run16 : Option (Grid 11) := box17503_4_gram1147_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1147_run16_eq : (box17503_4_gram1147_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a28582a0)) = box17503_4_gram1147_run16 := by decide +kernel

private def box17503_4_gram1147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1147_run16.bind (run row17503Orientation.signs 2 0x93a8a285))).map Grid.toRows)
private def box17503_4_gram1147_run24 : Option (Grid 11) := box17503_4_gram1147_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1147_run24_eq : (box17503_4_gram1147_run16.bind (run row17503Orientation.signs 2 0x93a8a285)) = box17503_4_gram1147_run24 := by decide +kernel

private theorem box17503_4_gram1147_run : box17503_4_gram1145_right.bind (run row17503Orientation.signs 26 0x93a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a054a1a25151a4918354a153a851a851a4a381a371a041) = box17503_4_gram1147_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a054a1a25151a4918354a153a851a851a4a381a371a041 box17503_4_gram1147_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a054a1a25151a4 box17503_4_gram1147_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a285a94182a0a285918382a093a8a28582a0 box17503_4_gram1147_run16_eq (box17503_4_gram1147_run24_eq)))

private def box17503_4_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1147_run24 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1147_left : Option (Grid 11) := box17503_4_gram1147_leftRows.map Grid.ofRows
private theorem box17503_4_gram1147_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1147_run24 0 0 1 8 (159150930339178) false = box17503_4_gram1147_left := by decide +kernel

private def box17503_4_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1147_run24 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1147_right : Option (Grid 11) := box17503_4_gram1147_rightRows.map Grid.ofRows
private theorem box17503_4_gram1147_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1147_run24 0 0 1 8 (159150930339178) true = box17503_4_gram1147_right := by decide +kernel

private def box17503_4_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1147_left.bind (run row17503Orientation.signs 8 0x82a992a882a5a285a29382a0324093a832a8429892a3a94384a140a1a3814381a0814251803182a0))).map Grid.toRows)
private def box17503_4_gram1148_run0 : Option (Grid 11) := box17503_4_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1148_run0_eq : (box17503_4_gram1147_left.bind (run row17503Orientation.signs 8 0x82a992a882a5a285a29382a0324093a832a8429892a3a94384a140a1a3814381a0814251803182a0)) = box17503_4_gram1148_run0 := by decide +kernel

private def box17503_4_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1148_run0.bind (run row17503Orientation.signs 8 0x82a992a882a5a285a29382a0324093a832a8429892a3a943))).map Grid.toRows)
private def box17503_4_gram1148_run8 : Option (Grid 11) := box17503_4_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1148_run8_eq : (box17503_4_gram1148_run0.bind (run row17503Orientation.signs 8 0x82a992a882a5a285a29382a0324093a832a8429892a3a943)) = box17503_4_gram1148_run8 := by decide +kernel

private def box17503_4_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1148_run8.bind (run row17503Orientation.signs 4 0x82a992a882a5a285))).map Grid.toRows)
private def box17503_4_gram1148_run16 : Option (Grid 11) := box17503_4_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1148_run16_eq : (box17503_4_gram1148_run8.bind (run row17503Orientation.signs 4 0x82a992a882a5a285)) = box17503_4_gram1148_run16 := by decide +kernel

private theorem box17503_4_gram1148_run : box17503_4_gram1147_left.bind (run row17503Orientation.signs 20 0x82a992a882a5a285a29382a0324093a832a8429892a3a94384a140a1a3814381a0814251803182a0) = box17503_4_gram1148_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a992a882a5a285a29382a0324093a832a8429892a3a94384a140a1a3814381a0814251803182a0 box17503_4_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a992a882a5a285a29382a0324093a832a8429892a3a943 box17503_4_gram1148_run8_eq (box17503_4_gram1148_run16_eq))

def box17503_4_gram1148 : Tree 11 := .close 20 0x82a992a882a5a285a29382a0324093a832a8429892a3a94384a140a1a3814381a0814251803182a0
private theorem box17503_4_gram1148_checked : box17503_4_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1147_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1148_run (by decide +kernel)

private def box17503_4_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1147_right.bind (run row17503Orientation.signs 8 0x8094409390524381408193a892a850a8a2859285a943954384a1a3814381a08150819031803182a0))).map Grid.toRows)
private def box17503_4_gram1149_run0 : Option (Grid 11) := box17503_4_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1149_run0_eq : (box17503_4_gram1147_right.bind (run row17503Orientation.signs 8 0x8094409390524381408193a892a850a8a2859285a943954384a1a3814381a08150819031803182a0)) = box17503_4_gram1149_run0 := by decide +kernel

private def box17503_4_gram1149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1149_run0.bind (run row17503Orientation.signs 8 0x8094409390524381408193a892a850a8a2859285a9439543))).map Grid.toRows)
private def box17503_4_gram1149_run8 : Option (Grid 11) := box17503_4_gram1149_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1149_run8_eq : (box17503_4_gram1149_run0.bind (run row17503Orientation.signs 8 0x8094409390524381408193a892a850a8a2859285a9439543)) = box17503_4_gram1149_run8 := by decide +kernel

private def box17503_4_gram1149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1149_run8.bind (run row17503Orientation.signs 4 0x8094409390524381))).map Grid.toRows)
private def box17503_4_gram1149_run16 : Option (Grid 11) := box17503_4_gram1149_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1149_run16_eq : (box17503_4_gram1149_run8.bind (run row17503Orientation.signs 4 0x8094409390524381)) = box17503_4_gram1149_run16 := by decide +kernel

private theorem box17503_4_gram1149_run : box17503_4_gram1147_right.bind (run row17503Orientation.signs 20 0x8094409390524381408193a892a850a8a2859285a943954384a1a3814381a08150819031803182a0) = box17503_4_gram1149_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094409390524381408193a892a850a8a2859285a943954384a1a3814381a08150819031803182a0 box17503_4_gram1149_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094409390524381408193a892a850a8a2859285a9439543 box17503_4_gram1149_run8_eq (box17503_4_gram1149_run16_eq))

def box17503_4_gram1149 : Tree 11 := .close 20 0x8094409390524381408193a892a850a8a2859285a943954384a1a3814381a08150819031803182a0
private theorem box17503_4_gram1149_checked : box17503_4_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1147_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1149_run (by decide +kernel)

def box17503_4_gram1147 : Tree 11 := .split 26 0x93a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a054a1a25151a4918354a153a851a851a4a381a371a041 1 8 (159150930339178) box17503_4_gram1148 box17503_4_gram1149
private theorem box17503_4_gram1147_checked : box17503_4_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1145_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1147_run box17503_4_gram1147_left_eq box17503_4_gram1147_right_eq box17503_4_gram1148_checked box17503_4_gram1149_checked

def box17503_4_gram1145 : Tree 11 := .split 0 0x0 1 10 (157919275764189) box17503_4_gram1146 box17503_4_gram1147
private theorem box17503_4_gram1145_checked : box17503_4_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1144_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1145_run box17503_4_gram1145_left_eq box17503_4_gram1145_right_eq box17503_4_gram1146_checked box17503_4_gram1147_checked

private def box17503_4_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1144_right.bind (run row17503Orientation.signs 2 0xa285a081))).map Grid.toRows)
private def box17503_4_gram1150_run0 : Option (Grid 11) := box17503_4_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1150_run0_eq : (box17503_4_gram1144_right.bind (run row17503Orientation.signs 2 0xa285a081)) = box17503_4_gram1150_run0 := by decide +kernel

private theorem box17503_4_gram1150_run : box17503_4_gram1144_right.bind (run row17503Orientation.signs 2 0xa285a081) = box17503_4_gram1150_run0 :=
  box17503_4_gram1150_run0_eq

private def box17503_4_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1150_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1150_left : Option (Grid 11) := box17503_4_gram1150_leftRows.map Grid.ofRows
private theorem box17503_4_gram1150_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1150_run0 0 0 1 10 (157919275764189) false = box17503_4_gram1150_left := by decide +kernel

private def box17503_4_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1150_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1150_right : Option (Grid 11) := box17503_4_gram1150_rightRows.map Grid.ofRows
private theorem box17503_4_gram1150_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1150_run0 0 0 1 10 (157919275764189) true = box17503_4_gram1150_right := by decide +kernel

private def box17503_4_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1150_left.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a093a8a25121303285a94182a051a4918354a1a2519031a38053a851a851a4918484a1a381a081))).map Grid.toRows)
private def box17503_4_gram1151_run0 : Option (Grid 11) := box17503_4_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1151_run0_eq : (box17503_4_gram1150_left.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a093a8a25121303285a94182a051a4918354a1a2519031a38053a851a851a4918484a1a381a081)) = box17503_4_gram1151_run0 := by decide +kernel

private def box17503_4_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1151_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a093a8a25121303285a94182a051a4918354a1a2519031))).map Grid.toRows)
private def box17503_4_gram1151_run8 : Option (Grid 11) := box17503_4_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1151_run8_eq : (box17503_4_gram1151_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a093a8a25121303285a94182a051a4918354a1a2519031)) = box17503_4_gram1151_run8 := by decide +kernel

private def box17503_4_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1151_run8.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a093a8a2512130))).map Grid.toRows)
private def box17503_4_gram1151_run16 : Option (Grid 11) := box17503_4_gram1151_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1151_run16_eq : (box17503_4_gram1151_run8.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a093a8a2512130)) = box17503_4_gram1151_run16 := by decide +kernel

private def box17503_4_gram1151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1151_run16.bind (run row17503Orientation.signs 2 0x93a8a251))).map Grid.toRows)
private def box17503_4_gram1151_run24 : Option (Grid 11) := box17503_4_gram1151_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1151_run24_eq : (box17503_4_gram1151_run16.bind (run row17503Orientation.signs 2 0x93a8a251)) = box17503_4_gram1151_run24 := by decide +kernel

private theorem box17503_4_gram1151_run : box17503_4_gram1150_left.bind (run row17503Orientation.signs 26 0x93a8a251a94121303285918382a093a8a25121303285a94182a051a4918354a1a2519031a38053a851a851a4918484a1a381a081) = box17503_4_gram1151_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93a8a251a94121303285918382a093a8a25121303285a94182a051a4918354a1a2519031a38053a851a851a4918484a1a381a081 box17503_4_gram1151_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8a251a94121303285918382a093a8a25121303285a94182a051a4918354a1a2519031 box17503_4_gram1151_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a251a94121303285918382a093a8a2512130 box17503_4_gram1151_run16_eq (box17503_4_gram1151_run24_eq)))

private def box17503_4_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1151_run24 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1151_left : Option (Grid 11) := box17503_4_gram1151_leftRows.map Grid.ofRows
private theorem box17503_4_gram1151_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1151_run24 0 0 1 8 (159150930339178) false = box17503_4_gram1151_left := by decide +kernel

private def box17503_4_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1151_run24 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1151_right : Option (Grid 11) := box17503_4_gram1151_rightRows.map Grid.ofRows
private theorem box17503_4_gram1151_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1151_run24 0 0 1 8 (159150930339178) true = box17503_4_gram1151_right := by decide +kernel

private def box17503_4_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1151_left.bind (run row17503Orientation.signs 8 0x6073639260929062923132a0213090a870a8328591a487a3a943a981a3814381a081803182a0))).map Grid.toRows)
private def box17503_4_gram1152_run0 : Option (Grid 11) := box17503_4_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1152_run0_eq : (box17503_4_gram1151_left.bind (run row17503Orientation.signs 8 0x6073639260929062923132a0213090a870a8328591a487a3a943a981a3814381a081803182a0)) = box17503_4_gram1152_run0 := by decide +kernel

private def box17503_4_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1152_run0.bind (run row17503Orientation.signs 8 0x6073639260929062923132a0213090a870a8328591a4))).map Grid.toRows)
private def box17503_4_gram1152_run8 : Option (Grid 11) := box17503_4_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1152_run8_eq : (box17503_4_gram1152_run0.bind (run row17503Orientation.signs 8 0x6073639260929062923132a0213090a870a8328591a4)) = box17503_4_gram1152_run8 := by decide +kernel

private def box17503_4_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1152_run8.bind (run row17503Orientation.signs 3 0x607363926092))).map Grid.toRows)
private def box17503_4_gram1152_run16 : Option (Grid 11) := box17503_4_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1152_run16_eq : (box17503_4_gram1152_run8.bind (run row17503Orientation.signs 3 0x607363926092)) = box17503_4_gram1152_run16 := by decide +kernel

private theorem box17503_4_gram1152_run : box17503_4_gram1151_left.bind (run row17503Orientation.signs 19 0x6073639260929062923132a0213090a870a8328591a487a3a943a981a3814381a081803182a0) = box17503_4_gram1152_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x6073639260929062923132a0213090a870a8328591a487a3a943a981a3814381a081803182a0 box17503_4_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x6073639260929062923132a0213090a870a8328591a4 box17503_4_gram1152_run8_eq (box17503_4_gram1152_run16_eq))

def box17503_4_gram1152 : Tree 11 := .close 19 0x6073639260929062923132a0213090a870a8328591a487a3a943a981a3814381a081803182a0
private theorem box17503_4_gram1152_checked : box17503_4_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1151_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1152_run (by decide +kernel)

private def box17503_4_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1151_right.bind (run row17503Orientation.signs 8 0x409890766054659254a19541923140313240213097a895a851a870a850a8439842983285918487a3a983918384a1a3814381a081408142519231803182a0))).map Grid.toRows)
private def box17503_4_gram1153_run0 : Option (Grid 11) := box17503_4_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1153_run0_eq : (box17503_4_gram1151_right.bind (run row17503Orientation.signs 8 0x409890766054659254a19541923140313240213097a895a851a870a850a8439842983285918487a3a983918384a1a3814381a081408142519231803182a0)) = box17503_4_gram1153_run0 := by decide +kernel

private def box17503_4_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1153_run0.bind (run row17503Orientation.signs 8 0x409890766054659254a19541923140313240213097a895a851a870a850a8439842983285918487a3a983918384a1))).map Grid.toRows)
private def box17503_4_gram1153_run8 : Option (Grid 11) := box17503_4_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1153_run8_eq : (box17503_4_gram1153_run0.bind (run row17503Orientation.signs 8 0x409890766054659254a19541923140313240213097a895a851a870a850a8439842983285918487a3a983918384a1)) = box17503_4_gram1153_run8 := by decide +kernel

private def box17503_4_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1153_run8.bind (run row17503Orientation.signs 8 0x409890766054659254a19541923140313240213097a895a851a870a850a8))).map Grid.toRows)
private def box17503_4_gram1153_run16 : Option (Grid 11) := box17503_4_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1153_run16_eq : (box17503_4_gram1153_run8.bind (run row17503Orientation.signs 8 0x409890766054659254a19541923140313240213097a895a851a870a850a8)) = box17503_4_gram1153_run16 := by decide +kernel

private def box17503_4_gram1153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1153_run16.bind (run row17503Orientation.signs 7 0x409890766054659254a195419231))).map Grid.toRows)
private def box17503_4_gram1153_run24 : Option (Grid 11) := box17503_4_gram1153_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1153_run24_eq : (box17503_4_gram1153_run16.bind (run row17503Orientation.signs 7 0x409890766054659254a195419231)) = box17503_4_gram1153_run24 := by decide +kernel

private theorem box17503_4_gram1153_run : box17503_4_gram1151_right.bind (run row17503Orientation.signs 31 0x409890766054659254a19541923140313240213097a895a851a870a850a8439842983285918487a3a983918384a1a3814381a081408142519231803182a0) = box17503_4_gram1153_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x409890766054659254a19541923140313240213097a895a851a870a850a8439842983285918487a3a983918384a1a3814381a081408142519231803182a0 box17503_4_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x409890766054659254a19541923140313240213097a895a851a870a850a8439842983285918487a3a983918384a1 box17503_4_gram1153_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x409890766054659254a19541923140313240213097a895a851a870a850a8 box17503_4_gram1153_run16_eq (box17503_4_gram1153_run24_eq)))

def box17503_4_gram1153 : Tree 11 := .close 31 0x409890766054659254a19541923140313240213097a895a851a870a850a8439842983285918487a3a983918384a1a3814381a081408142519231803182a0
private theorem box17503_4_gram1153_checked : box17503_4_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1151_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1153_run (by decide +kernel)

def box17503_4_gram1151 : Tree 11 := .split 26 0x93a8a251a94121303285918382a093a8a25121303285a94182a051a4918354a1a2519031a38053a851a851a4918484a1a381a081 1 8 (159150930339178) box17503_4_gram1152 box17503_4_gram1153
private theorem box17503_4_gram1151_checked : box17503_4_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1150_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1151_run box17503_4_gram1151_left_eq box17503_4_gram1151_right_eq box17503_4_gram1152_checked box17503_4_gram1153_checked

private def box17503_4_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1150_right.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a182a051a454a1a25151a454a19031a38053a851a851a4918484a154a1a381a041))).map Grid.toRows)
private def box17503_4_gram1154_run0 : Option (Grid 11) := box17503_4_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1154_run0_eq : (box17503_4_gram1150_right.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a182a051a454a1a25151a454a19031a38053a851a851a4918484a154a1a381a041)) = box17503_4_gram1154_run0 := by decide +kernel

private def box17503_4_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1154_run0.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a182a051a454a1a25151a454a19031a380))).map Grid.toRows)
private def box17503_4_gram1154_run8 : Option (Grid 11) := box17503_4_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1154_run8_eq : (box17503_4_gram1154_run0.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a182a051a454a1a25151a454a19031a380)) = box17503_4_gram1154_run8 := by decide +kernel

private def box17503_4_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1154_run8.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a1))).map Grid.toRows)
private def box17503_4_gram1154_run16 : Option (Grid 11) := box17503_4_gram1154_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1154_run16_eq : (box17503_4_gram1154_run8.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a1)) = box17503_4_gram1154_run16 := by decide +kernel

private def box17503_4_gram1154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1154_run16.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a0))).map Grid.toRows)
private def box17503_4_gram1154_run24 : Option (Grid 11) := box17503_4_gram1154_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1154_run24_eq : (box17503_4_gram1154_run16.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a0)) = box17503_4_gram1154_run24 := by decide +kernel

private def box17503_4_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1154_run24.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8))).map Grid.toRows)
private def box17503_4_gram1154_run32 : Option (Grid 11) := box17503_4_gram1154_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1154_run32_eq : (box17503_4_gram1154_run24.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8)) = box17503_4_gram1154_run32 := by decide +kernel

private def box17503_4_gram1154_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1154_run32.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0))).map Grid.toRows)
private def box17503_4_gram1154_run40 : Option (Grid 11) := box17503_4_gram1154_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1154_run40_eq : (box17503_4_gram1154_run32.bind (run row17503Orientation.signs 8 0x93a83285a94182a09183a251213093a8328582a0)) = box17503_4_gram1154_run40 := by decide +kernel

private def box17503_4_gram1154_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1154_run40.bind (run row17503Orientation.signs 2 0x93a83285))).map Grid.toRows)
private def box17503_4_gram1154_run48 : Option (Grid 11) := box17503_4_gram1154_run48Rows.map Grid.ofRows
private theorem box17503_4_gram1154_run48_eq : (box17503_4_gram1154_run40.bind (run row17503Orientation.signs 2 0x93a83285)) = box17503_4_gram1154_run48 := by decide +kernel

private theorem box17503_4_gram1154_run : box17503_4_gram1150_right.bind (run row17503Orientation.signs 50 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a182a051a454a1a25151a454a19031a38053a851a851a4918484a154a1a381a041) = box17503_4_gram1154_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a182a051a454a1a25151a454a19031a38053a851a851a4918484a154a1a381a041 box17503_4_gram1154_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a182a051a454a1a25151a454a19031a380 box17503_4_gram1154_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a1 box17503_4_gram1154_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a0 box17503_4_gram1154_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8 box17503_4_gram1154_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x93a83285a94182a09183a251213093a8328582a0 box17503_4_gram1154_run40_eq (box17503_4_gram1154_run48_eq))))))

private def box17503_4_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1154_run48 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1154_left : Option (Grid 11) := box17503_4_gram1154_leftRows.map Grid.ofRows
private theorem box17503_4_gram1154_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1154_run48 0 0 1 8 (159150930339178) false = box17503_4_gram1154_left := by decide +kernel

private def box17503_4_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1154_run48 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1154_right : Option (Grid 11) := box17503_4_gram1154_rightRows.map Grid.ofRows
private theorem box17503_4_gram1154_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1154_run48 0 0 1 8 (159150930339178) true = box17503_4_gram1154_right := by decide +kernel

private def box17503_4_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1154_left.bind (run row17503Orientation.signs 8 0x409890766054659295819231403132a097a895a870a850a84398918487a3a94384a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram1155_run0 : Option (Grid 11) := box17503_4_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1155_run0_eq : (box17503_4_gram1154_left.bind (run row17503Orientation.signs 8 0x409890766054659295819231403132a097a895a870a850a84398918487a3a94384a1a981a3814381a0818031)) = box17503_4_gram1155_run0 := by decide +kernel

private def box17503_4_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1155_run0.bind (run row17503Orientation.signs 8 0x409890766054659295819231403132a097a895a870a850a843989184))).map Grid.toRows)
private def box17503_4_gram1155_run8 : Option (Grid 11) := box17503_4_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1155_run8_eq : (box17503_4_gram1155_run0.bind (run row17503Orientation.signs 8 0x409890766054659295819231403132a097a895a870a850a843989184)) = box17503_4_gram1155_run8 := by decide +kernel

private def box17503_4_gram1155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1155_run8.bind (run row17503Orientation.signs 6 0x409890766054659295819231))).map Grid.toRows)
private def box17503_4_gram1155_run16 : Option (Grid 11) := box17503_4_gram1155_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1155_run16_eq : (box17503_4_gram1155_run8.bind (run row17503Orientation.signs 6 0x409890766054659295819231)) = box17503_4_gram1155_run16 := by decide +kernel

private theorem box17503_4_gram1155_run : box17503_4_gram1154_left.bind (run row17503Orientation.signs 22 0x409890766054659295819231403132a097a895a870a850a84398918487a3a94384a1a981a3814381a0818031) = box17503_4_gram1155_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x409890766054659295819231403132a097a895a870a850a84398918487a3a94384a1a981a3814381a0818031 box17503_4_gram1155_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x409890766054659295819231403132a097a895a870a850a843989184 box17503_4_gram1155_run8_eq (box17503_4_gram1155_run16_eq))

def box17503_4_gram1155 : Tree 11 := .close 22 0x409890766054659295819231403132a097a895a870a850a84398918487a3a94384a1a981a3814381a0818031
private theorem box17503_4_gram1155_checked : box17503_4_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1154_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1155_run (by decide +kernel)

private def box17503_4_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1154_right.bind (run row17503Orientation.signs 8 0xa140a09840989052a9419541403195a892a891a851a843989285a9839183a943954384a1a3814381a0815081a25180312130))).map Grid.toRows)
private def box17503_4_gram1156_run0 : Option (Grid 11) := box17503_4_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1156_run0_eq : (box17503_4_gram1154_right.bind (run row17503Orientation.signs 8 0xa140a09840989052a9419541403195a892a891a851a843989285a9839183a943954384a1a3814381a0815081a25180312130)) = box17503_4_gram1156_run0 := by decide +kernel

private def box17503_4_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1156_run0.bind (run row17503Orientation.signs 8 0xa140a09840989052a9419541403195a892a891a851a843989285a9839183a9439543))).map Grid.toRows)
private def box17503_4_gram1156_run8 : Option (Grid 11) := box17503_4_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1156_run8_eq : (box17503_4_gram1156_run0.bind (run row17503Orientation.signs 8 0xa140a09840989052a9419541403195a892a891a851a843989285a9839183a9439543)) = box17503_4_gram1156_run8 := by decide +kernel

private def box17503_4_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1156_run8.bind (run row17503Orientation.signs 8 0xa140a09840989052a9419541403195a892a8))).map Grid.toRows)
private def box17503_4_gram1156_run16 : Option (Grid 11) := box17503_4_gram1156_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1156_run16_eq : (box17503_4_gram1156_run8.bind (run row17503Orientation.signs 8 0xa140a09840989052a9419541403195a892a8)) = box17503_4_gram1156_run16 := by decide +kernel

private def box17503_4_gram1156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1156_run16.bind (run row17503Orientation.signs 1 0xa140))).map Grid.toRows)
private def box17503_4_gram1156_run24 : Option (Grid 11) := box17503_4_gram1156_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1156_run24_eq : (box17503_4_gram1156_run16.bind (run row17503Orientation.signs 1 0xa140)) = box17503_4_gram1156_run24 := by decide +kernel

private theorem box17503_4_gram1156_run : box17503_4_gram1154_right.bind (run row17503Orientation.signs 25 0xa140a09840989052a9419541403195a892a891a851a843989285a9839183a943954384a1a3814381a0815081a25180312130) = box17503_4_gram1156_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa140a09840989052a9419541403195a892a891a851a843989285a9839183a943954384a1a3814381a0815081a25180312130 box17503_4_gram1156_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa140a09840989052a9419541403195a892a891a851a843989285a9839183a9439543 box17503_4_gram1156_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa140a09840989052a9419541403195a892a8 box17503_4_gram1156_run16_eq (box17503_4_gram1156_run24_eq)))

def box17503_4_gram1156 : Tree 11 := .close 25 0xa140a09840989052a9419541403195a892a891a851a843989285a9839183a943954384a1a3814381a0815081a25180312130
private theorem box17503_4_gram1156_checked : box17503_4_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1154_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1156_run (by decide +kernel)

def box17503_4_gram1154 : Tree 11 := .split 50 0x93a83285a94182a09183a251213093a8328582a0a251a94121303285918354a182a093a8a251a9412130328551a4918354a182a093a8a251a9412130328551a4918354a182a051a454a1a25151a454a19031a38053a851a851a4918484a154a1a381a041 1 8 (159150930339178) box17503_4_gram1155 box17503_4_gram1156
private theorem box17503_4_gram1154_checked : box17503_4_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1150_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1154_run box17503_4_gram1154_left_eq box17503_4_gram1154_right_eq box17503_4_gram1155_checked box17503_4_gram1156_checked

def box17503_4_gram1150 : Tree 11 := .split 2 0xa285a081 1 10 (157919275764189) box17503_4_gram1151 box17503_4_gram1154
private theorem box17503_4_gram1150_checked : box17503_4_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1144_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1150_run box17503_4_gram1150_left_eq box17503_4_gram1150_right_eq box17503_4_gram1151_checked box17503_4_gram1154_checked

def box17503_4_gram1144 : Tree 11 := .split 6 0x9381918484a14381a0818031 8 10 (-4128141779637) box17503_4_gram1145 box17503_4_gram1150
private theorem box17503_4_gram1144_checked : box17503_4_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1143_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1144_run box17503_4_gram1144_left_eq box17503_4_gram1144_right_eq box17503_4_gram1145_checked box17503_4_gram1150_checked

private def box17503_4_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1143_right.bind (run row17503Orientation.signs 5 0x9031938191a491838031))).map Grid.toRows)
private def box17503_4_gram1157_run0 : Option (Grid 11) := box17503_4_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1157_run0_eq : (box17503_4_gram1143_right.bind (run row17503Orientation.signs 5 0x9031938191a491838031)) = box17503_4_gram1157_run0 := by decide +kernel

private theorem box17503_4_gram1157_run : box17503_4_gram1143_right.bind (run row17503Orientation.signs 5 0x9031938191a491838031) = box17503_4_gram1157_run0 :=
  box17503_4_gram1157_run0_eq

private def box17503_4_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1157_run0 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram1157_left : Option (Grid 11) := box17503_4_gram1157_leftRows.map Grid.ofRows
private theorem box17503_4_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1157_run0 0 0 8 10 (-4128141779637) false = box17503_4_gram1157_left := by decide +kernel

private def box17503_4_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1157_run0 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram1157_right : Option (Grid 11) := box17503_4_gram1157_rightRows.map Grid.ofRows
private theorem box17503_4_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1157_run0 0 0 8 10 (-4128141779637) true = box17503_4_gram1157_right := by decide +kernel

private theorem box17503_4_gram1158_run : box17503_4_gram1157_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1157_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1157_left

private def box17503_4_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1157_left 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1158_left : Option (Grid 11) := box17503_4_gram1158_leftRows.map Grid.ofRows
private theorem box17503_4_gram1158_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1157_left 0 0 1 10 (157919275764189) false = box17503_4_gram1158_left := by decide +kernel

private def box17503_4_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1157_left 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1158_right : Option (Grid 11) := box17503_4_gram1158_rightRows.map Grid.ofRows
private theorem box17503_4_gram1158_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1157_left 0 0 1 10 (157919275764189) true = box17503_4_gram1158_right := by decide +kernel

private def box17503_4_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1158_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8a251a94151a4918354a193a851a454a1a94151a891a451a49183a381a371a941))).map Grid.toRows)
private def box17503_4_gram1159_run0 : Option (Grid 11) := box17503_4_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1159_run0_eq : (box17503_4_gram1158_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8a251a94151a4918354a193a851a454a1a94151a891a451a49183a381a371a941)) = box17503_4_gram1159_run0 := by decide +kernel

private def box17503_4_gram1159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1159_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8a251a94151a4918354a193a851a454a1))).map Grid.toRows)
private def box17503_4_gram1159_run8 : Option (Grid 11) := box17503_4_gram1159_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1159_run8_eq : (box17503_4_gram1159_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8a251a94151a4918354a193a851a454a1)) = box17503_4_gram1159_run8 := by decide +kernel

private def box17503_4_gram1159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1159_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8))).map Grid.toRows)
private def box17503_4_gram1159_run16 : Option (Grid 11) := box17503_4_gram1159_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1159_run16_eq : (box17503_4_gram1159_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8)) = box17503_4_gram1159_run16 := by decide +kernel

private def box17503_4_gram1159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1159_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a941))).map Grid.toRows)
private def box17503_4_gram1159_run24 : Option (Grid 11) := box17503_4_gram1159_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1159_run24_eq : (box17503_4_gram1159_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a941)) = box17503_4_gram1159_run24 := by decide +kernel

private def box17503_4_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1159_run24.bind (run row17503Orientation.signs 6 0x93a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_4_gram1159_run32 : Option (Grid 11) := box17503_4_gram1159_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1159_run32_eq : (box17503_4_gram1159_run24.bind (run row17503Orientation.signs 6 0x93a891a89183a94193a891a8)) = box17503_4_gram1159_run32 := by decide +kernel

private theorem box17503_4_gram1159_run : box17503_4_gram1158_left.bind (run row17503Orientation.signs 38 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8a251a94151a4918354a193a851a454a1a94151a891a451a49183a381a371a941) = box17503_4_gram1159_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8a251a94151a4918354a193a851a454a1a94151a891a451a49183a381a371a941 box17503_4_gram1159_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8a251a94151a4918354a193a851a454a1 box17503_4_gram1159_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8 box17503_4_gram1159_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a941 box17503_4_gram1159_run24_eq (box17503_4_gram1159_run32_eq))))

private def box17503_4_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1159_run32 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram1159_left : Option (Grid 11) := box17503_4_gram1159_leftRows.map Grid.ofRows
private theorem box17503_4_gram1159_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1159_run32 0 0 1 8 (183961682953278) false = box17503_4_gram1159_left := by decide +kernel

private def box17503_4_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1159_run32 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram1159_right : Option (Grid 11) := box17503_4_gram1159_rightRows.map Grid.ofRows
private theorem box17503_4_gram1159_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1159_run32 0 0 1 8 (183961682953278) true = box17503_4_gram1159_right := by decide +kernel

private def box17503_4_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1159_left.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a14381a941954182a093a891a851a850a84398918384a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_4_gram1160_run0 : Option (Grid 11) := box17503_4_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1160_run0_eq : (box17503_4_gram1159_left.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a14381a941954182a093a891a851a850a84398918384a1a381a0815081a9418031)) = box17503_4_gram1160_run0 := by decide +kernel

private def box17503_4_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1160_run0.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a14381a941954182a093a891a851a850a8))).map Grid.toRows)
private def box17503_4_gram1160_run8 : Option (Grid 11) := box17503_4_gram1160_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1160_run8_eq : (box17503_4_gram1160_run0.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a14381a941954182a093a891a851a850a8)) = box17503_4_gram1160_run8 := by decide +kernel

private def box17503_4_gram1160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1160_run8.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a1))).map Grid.toRows)
private def box17503_4_gram1160_run16 : Option (Grid 11) := box17503_4_gram1160_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1160_run16_eq : (box17503_4_gram1160_run8.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a1)) = box17503_4_gram1160_run16 := by decide +kernel

private def box17503_4_gram1160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1160_run16.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541))).map Grid.toRows)
private def box17503_4_gram1160_run24 : Option (Grid 11) := box17503_4_gram1160_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1160_run24_eq : (box17503_4_gram1160_run16.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541)) = box17503_4_gram1160_run24 := by decide +kernel

private def box17503_4_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1160_run24.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8))).map Grid.toRows)
private def box17503_4_gram1160_run32 : Option (Grid 11) := box17503_4_gram1160_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1160_run32_eq : (box17503_4_gram1160_run24.bind (run row17503Orientation.signs 8 0x952192a021a0a2909580a250a94091a890a850a8)) = box17503_4_gram1160_run32 := by decide +kernel

private def box17503_4_gram1160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1160_run32.bind (run row17503Orientation.signs 2 0x952192a0))).map Grid.toRows)
private def box17503_4_gram1160_run40 : Option (Grid 11) := box17503_4_gram1160_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1160_run40_eq : (box17503_4_gram1160_run32.bind (run row17503Orientation.signs 2 0x952192a0)) = box17503_4_gram1160_run40 := by decide +kernel

private theorem box17503_4_gram1160_run : box17503_4_gram1159_left.bind (run row17503Orientation.signs 42 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a14381a941954182a093a891a851a850a84398918384a1a381a0815081a9418031) = box17503_4_gram1160_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a14381a941954182a093a891a851a850a84398918384a1a381a0815081a9418031 box17503_4_gram1160_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a14381a941954182a093a891a851a850a8 box17503_4_gram1160_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a1 box17503_4_gram1160_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541 box17503_4_gram1160_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x952192a021a0a2909580a250a94091a890a850a8 box17503_4_gram1160_run32_eq (box17503_4_gram1160_run40_eq)))))

def box17503_4_gram1160 : Tree 11 := .close 42 0x952192a021a0a2909580a250a94091a890a850a8a09840988493509290524381a9419541403191a890a8928551a48493918354a14381a941954182a093a891a851a850a84398918384a1a381a0815081a9418031
private theorem box17503_4_gram1160_checked : box17503_4_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1159_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1160_run (by decide +kernel)

private def box17503_4_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1159_right.bind (run row17503Orientation.signs 8 0x84104098905292a1a9419541215051a850a8918384a140a1a08150818031))).map Grid.toRows)
private def box17503_4_gram1161_run0 : Option (Grid 11) := box17503_4_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1161_run0_eq : (box17503_4_gram1159_right.bind (run row17503Orientation.signs 8 0x84104098905292a1a9419541215051a850a8918384a140a1a08150818031)) = box17503_4_gram1161_run0 := by decide +kernel

private def box17503_4_gram1161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1161_run0.bind (run row17503Orientation.signs 7 0x84104098905292a1a94195412150))).map Grid.toRows)
private def box17503_4_gram1161_run8 : Option (Grid 11) := box17503_4_gram1161_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1161_run8_eq : (box17503_4_gram1161_run0.bind (run row17503Orientation.signs 7 0x84104098905292a1a94195412150)) = box17503_4_gram1161_run8 := by decide +kernel

private theorem box17503_4_gram1161_run : box17503_4_gram1159_right.bind (run row17503Orientation.signs 15 0x84104098905292a1a9419541215051a850a8918384a140a1a08150818031) = box17503_4_gram1161_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84104098905292a1a9419541215051a850a8918384a140a1a08150818031 box17503_4_gram1161_run0_eq (box17503_4_gram1161_run8_eq)

def box17503_4_gram1161 : Tree 11 := .close 15 0x84104098905292a1a9419541215051a850a8918384a140a1a08150818031
private theorem box17503_4_gram1161_checked : box17503_4_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1159_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1161_run (by decide +kernel)

def box17503_4_gram1159 : Tree 11 := .split 38 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a941918354a193a8a251a94151a4918354a193a851a454a1a94151a891a451a49183a381a371a941 1 8 (183961682953278) box17503_4_gram1160 box17503_4_gram1161
private theorem box17503_4_gram1159_checked : box17503_4_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1158_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1159_run box17503_4_gram1159_left_eq box17503_4_gram1159_right_eq box17503_4_gram1160_checked box17503_4_gram1161_checked

private def box17503_4_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1158_right.bind (run row17503Orientation.signs 8 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1a251a941503191a451a4918354a151a454a193a853a851a851a454a1a371a941))).map Grid.toRows)
private def box17503_4_gram1162_run0 : Option (Grid 11) := box17503_4_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1162_run0_eq : (box17503_4_gram1158_right.bind (run row17503Orientation.signs 8 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1a251a941503191a451a4918354a151a454a193a853a851a851a454a1a371a941)) = box17503_4_gram1162_run0 := by decide +kernel

private def box17503_4_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1162_run0.bind (run row17503Orientation.signs 8 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1a251a941503191a451a4918354a151a4))).map Grid.toRows)
private def box17503_4_gram1162_run8 : Option (Grid 11) := box17503_4_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1162_run8_eq : (box17503_4_gram1162_run0.bind (run row17503Orientation.signs 8 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1a251a941503191a451a4918354a151a4)) = box17503_4_gram1162_run8 := by decide +kernel

private def box17503_4_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1162_run8.bind (run row17503Orientation.signs 8 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1))).map Grid.toRows)
private def box17503_4_gram1162_run16 : Option (Grid 11) := box17503_4_gram1162_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1162_run16_eq : (box17503_4_gram1162_run8.bind (run row17503Orientation.signs 8 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1)) = box17503_4_gram1162_run16 := by decide +kernel

private def box17503_4_gram1162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1162_run16.bind (run row17503Orientation.signs 8 0x928591a49183a941954193a89183a94193a891a49183a941))).map Grid.toRows)
private def box17503_4_gram1162_run24 : Option (Grid 11) := box17503_4_gram1162_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1162_run24_eq : (box17503_4_gram1162_run16.bind (run row17503Orientation.signs 8 0x928591a49183a941954193a89183a94193a891a49183a941)) = box17503_4_gram1162_run24 := by decide +kernel

private def box17503_4_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1162_run24.bind (run row17503Orientation.signs 4 0x928591a49183a941))).map Grid.toRows)
private def box17503_4_gram1162_run32 : Option (Grid 11) := box17503_4_gram1162_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1162_run32_eq : (box17503_4_gram1162_run24.bind (run row17503Orientation.signs 4 0x928591a49183a941)) = box17503_4_gram1162_run32 := by decide +kernel

private theorem box17503_4_gram1162_run : box17503_4_gram1158_right.bind (run row17503Orientation.signs 36 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1a251a941503191a451a4918354a151a454a193a853a851a851a454a1a371a941) = box17503_4_gram1162_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1a251a941503191a451a4918354a151a454a193a853a851a851a454a1a371a941 box17503_4_gram1162_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1a251a941503191a451a4918354a151a4 box17503_4_gram1162_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1 box17503_4_gram1162_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x928591a49183a941954193a89183a94193a891a49183a941 box17503_4_gram1162_run24_eq (box17503_4_gram1162_run32_eq))))

private def box17503_4_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1162_run32 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram1162_left : Option (Grid 11) := box17503_4_gram1162_leftRows.map Grid.ofRows
private theorem box17503_4_gram1162_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1162_run32 0 0 1 8 (183961682953278) false = box17503_4_gram1162_left := by decide +kernel

private def box17503_4_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1162_run32 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram1162_right : Option (Grid 11) := box17503_4_gram1162_rightRows.map Grid.ofRows
private theorem box17503_4_gram1162_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1162_run32 0 0 1 8 (183961682953278) true = box17503_4_gram1162_right := by decide +kernel

private def box17503_4_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1162_left.bind (run row17503Orientation.signs 8 0x905250a19541a04192a0918091a851a890a850a8a09840989285a943905284a1a3814381a081508195418031))).map Grid.toRows)
private def box17503_4_gram1163_run0 : Option (Grid 11) := box17503_4_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1163_run0_eq : (box17503_4_gram1162_left.bind (run row17503Orientation.signs 8 0x905250a19541a04192a0918091a851a890a850a8a09840989285a943905284a1a3814381a081508195418031)) = box17503_4_gram1163_run0 := by decide +kernel

private def box17503_4_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1163_run0.bind (run row17503Orientation.signs 8 0x905250a19541a04192a0918091a851a890a850a8a09840989285a943))).map Grid.toRows)
private def box17503_4_gram1163_run8 : Option (Grid 11) := box17503_4_gram1163_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1163_run8_eq : (box17503_4_gram1163_run0.bind (run row17503Orientation.signs 8 0x905250a19541a04192a0918091a851a890a850a8a09840989285a943)) = box17503_4_gram1163_run8 := by decide +kernel

private def box17503_4_gram1163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1163_run8.bind (run row17503Orientation.signs 6 0x905250a19541a04192a09180))).map Grid.toRows)
private def box17503_4_gram1163_run16 : Option (Grid 11) := box17503_4_gram1163_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1163_run16_eq : (box17503_4_gram1163_run8.bind (run row17503Orientation.signs 6 0x905250a19541a04192a09180)) = box17503_4_gram1163_run16 := by decide +kernel

private theorem box17503_4_gram1163_run : box17503_4_gram1162_left.bind (run row17503Orientation.signs 22 0x905250a19541a04192a0918091a851a890a850a8a09840989285a943905284a1a3814381a081508195418031) = box17503_4_gram1163_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905250a19541a04192a0918091a851a890a850a8a09840989285a943905284a1a3814381a081508195418031 box17503_4_gram1163_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905250a19541a04192a0918091a851a890a850a8a09840989285a943 box17503_4_gram1163_run8_eq (box17503_4_gram1163_run16_eq))

def box17503_4_gram1163 : Tree 11 := .close 22 0x905250a19541a04192a0918091a851a890a850a8a09840989285a943905284a1a3814381a081508195418031
private theorem box17503_4_gram1163_checked : box17503_4_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1162_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1163_run (by decide +kernel)

private def box17503_4_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1162_right.bind (run row17503Orientation.signs 8 0x90525031952051a890a89285a94395439052a38153814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1164_run0 : Option (Grid 11) := box17503_4_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1164_run0_eq : (box17503_4_gram1162_right.bind (run row17503Orientation.signs 8 0x90525031952051a890a89285a94395439052a38153814381a08150818031)) = box17503_4_gram1164_run0 := by decide +kernel

private def box17503_4_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1164_run0.bind (run row17503Orientation.signs 7 0x90525031952051a890a89285a943))).map Grid.toRows)
private def box17503_4_gram1164_run8 : Option (Grid 11) := box17503_4_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1164_run8_eq : (box17503_4_gram1164_run0.bind (run row17503Orientation.signs 7 0x90525031952051a890a89285a943)) = box17503_4_gram1164_run8 := by decide +kernel

private theorem box17503_4_gram1164_run : box17503_4_gram1162_right.bind (run row17503Orientation.signs 15 0x90525031952051a890a89285a94395439052a38153814381a08150818031) = box17503_4_gram1164_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90525031952051a890a89285a94395439052a38153814381a08150818031 box17503_4_gram1164_run0_eq (box17503_4_gram1164_run8_eq)

def box17503_4_gram1164 : Tree 11 := .close 15 0x90525031952051a890a89285a94395439052a38153814381a08150818031
private theorem box17503_4_gram1164_checked : box17503_4_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1162_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1164_run (by decide +kernel)

def box17503_4_gram1162 : Tree 11 := .split 36 0x928591a49183a941954193a89183a94193a891a49183a94193a89183a94193a884a582a591a454a1a251a941503191a451a4918354a151a454a193a853a851a851a454a1a371a941 1 8 (183961682953278) box17503_4_gram1163 box17503_4_gram1164
private theorem box17503_4_gram1162_checked : box17503_4_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1158_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1162_run box17503_4_gram1162_left_eq box17503_4_gram1162_right_eq box17503_4_gram1163_checked box17503_4_gram1164_checked

def box17503_4_gram1158 : Tree 11 := .split 0 0x0 1 10 (157919275764189) box17503_4_gram1159 box17503_4_gram1162
private theorem box17503_4_gram1158_checked : box17503_4_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1157_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1158_run box17503_4_gram1158_left_eq box17503_4_gram1158_right_eq box17503_4_gram1159_checked box17503_4_gram1162_checked

private def box17503_4_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1157_right.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4918393a8a941918354a193a882a591a451a454a1a251a94195a853a851a891a49183a941))).map Grid.toRows)
private def box17503_4_gram1165_run0 : Option (Grid 11) := box17503_4_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1165_run0_eq : (box17503_4_gram1157_right.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4918393a8a941918354a193a882a591a451a454a1a251a94195a853a851a891a49183a941)) = box17503_4_gram1165_run0 := by decide +kernel

private def box17503_4_gram1165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1165_run0.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4918393a8a941918354a193a882a591a451a454a1))).map Grid.toRows)
private def box17503_4_gram1165_run8 : Option (Grid 11) := box17503_4_gram1165_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1165_run8_eq : (box17503_4_gram1165_run0.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4918393a8a941918354a193a882a591a451a454a1)) = box17503_4_gram1165_run8 := by decide +kernel

private def box17503_4_gram1165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1165_run8.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4918393a8))).map Grid.toRows)
private def box17503_4_gram1165_run16 : Option (Grid 11) := box17503_4_gram1165_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1165_run16_eq : (box17503_4_gram1165_run8.bind (run row17503Orientation.signs 8 0x918393a8a94191a4a94191a4918393a8)) = box17503_4_gram1165_run16 := by decide +kernel

private theorem box17503_4_gram1165_run : box17503_4_gram1157_right.bind (run row17503Orientation.signs 24 0x918393a8a94191a4a94191a4918393a8a941918354a193a882a591a451a454a1a251a94195a853a851a891a49183a941) = box17503_4_gram1165_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x918393a8a94191a4a94191a4918393a8a941918354a193a882a591a451a454a1a251a94195a853a851a891a49183a941 box17503_4_gram1165_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x918393a8a94191a4a94191a4918393a8a941918354a193a882a591a451a454a1 box17503_4_gram1165_run8_eq (box17503_4_gram1165_run16_eq))

private def box17503_4_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1165_run16 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1165_left : Option (Grid 11) := box17503_4_gram1165_leftRows.map Grid.ofRows
private theorem box17503_4_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1165_run16 0 0 1 10 (157919275764189) false = box17503_4_gram1165_left := by decide +kernel

private def box17503_4_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1165_run16 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1165_right : Option (Grid 11) := box17503_4_gram1165_rightRows.map Grid.ofRows
private theorem box17503_4_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1165_run16 0 0 1 10 (157919275764189) true = box17503_4_gram1165_right := by decide +kernel

private def box17503_4_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1165_left.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a4918354a1a251a941954193a853a891a851a882a551a454a1a381a081a371a251a941))).map Grid.toRows)
private def box17503_4_gram1166_run0 : Option (Grid 11) := box17503_4_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1166_run0_eq : (box17503_4_gram1165_left.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a4918354a1a251a941954193a853a891a851a882a551a454a1a381a081a371a251a941)) = box17503_4_gram1166_run0 := by decide +kernel

private def box17503_4_gram1166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1166_run0.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a4918354a1a251a941954193a853a891a851a8))).map Grid.toRows)
private def box17503_4_gram1166_run8 : Option (Grid 11) := box17503_4_gram1166_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1166_run8_eq : (box17503_4_gram1166_run0.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a4918354a1a251a941954193a853a891a851a8)) = box17503_4_gram1166_run8 := by decide +kernel

private def box17503_4_gram1166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1166_run8.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a49183))).map Grid.toRows)
private def box17503_4_gram1166_run16 : Option (Grid 11) := box17503_4_gram1166_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1166_run16_eq : (box17503_4_gram1166_run8.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a49183)) = box17503_4_gram1166_run16 := by decide +kernel

private def box17503_4_gram1166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1166_run16.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541))).map Grid.toRows)
private def box17503_4_gram1166_run24 : Option (Grid 11) := box17503_4_gram1166_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1166_run24_eq : (box17503_4_gram1166_run16.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541)) = box17503_4_gram1166_run24 := by decide +kernel

private def box17503_4_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1166_run24.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a09850989285))).map Grid.toRows)
private def box17503_4_gram1166_run32 : Option (Grid 11) := box17503_4_gram1166_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1166_run32_eq : (box17503_4_gram1166_run24.bind (run row17503Orientation.signs 8 0x905250a19541958091a890a8a09850989285)) = box17503_4_gram1166_run32 := by decide +kernel

private def box17503_4_gram1166_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1166_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_4_gram1166_run40 : Option (Grid 11) := box17503_4_gram1166_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1166_run40_eq : (box17503_4_gram1166_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_4_gram1166_run40 := by decide +kernel

private theorem box17503_4_gram1166_run : box17503_4_gram1165_left.bind (run row17503Orientation.signs 41 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a4918354a1a251a941954193a853a891a851a882a551a454a1a381a081a371a251a941) = box17503_4_gram1166_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a4918354a1a251a941954193a853a891a851a882a551a454a1a381a081a371a251a941 box17503_4_gram1166_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a4918354a1a251a941954193a853a891a851a8 box17503_4_gram1166_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a49183 box17503_4_gram1166_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541 box17503_4_gram1166_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905250a19541958091a890a8a09850989285 box17503_4_gram1166_run32_eq (box17503_4_gram1166_run40_eq)))))

def box17503_4_gram1166 : Tree 11 := .close 41 0x905250a19541958091a890a8a0985098928551a491835092905254a15081a9419541503193a891a890a882a5928551a4918354a1a251a941954193a853a891a851a882a551a454a1a381a081a371a251a941
private theorem box17503_4_gram1166_checked : box17503_4_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1165_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1166_run (by decide +kernel)

private def box17503_4_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1165_right.bind (run row17503Orientation.signs 8 0x90529541504190a8409884a5928551a4905254a15081a051a9419541503191a851a8928551a454a1a9419541))).map Grid.toRows)
private def box17503_4_gram1167_run0 : Option (Grid 11) := box17503_4_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1167_run0_eq : (box17503_4_gram1165_right.bind (run row17503Orientation.signs 8 0x90529541504190a8409884a5928551a4905254a15081a051a9419541503191a851a8928551a454a1a9419541)) = box17503_4_gram1167_run0 := by decide +kernel

private def box17503_4_gram1167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1167_run0.bind (run row17503Orientation.signs 8 0x90529541504190a8409884a5928551a4905254a15081a051a9419541))).map Grid.toRows)
private def box17503_4_gram1167_run8 : Option (Grid 11) := box17503_4_gram1167_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1167_run8_eq : (box17503_4_gram1167_run0.bind (run row17503Orientation.signs 8 0x90529541504190a8409884a5928551a4905254a15081a051a9419541)) = box17503_4_gram1167_run8 := by decide +kernel

private def box17503_4_gram1167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1167_run8.bind (run row17503Orientation.signs 6 0x90529541504190a8409884a5))).map Grid.toRows)
private def box17503_4_gram1167_run16 : Option (Grid 11) := box17503_4_gram1167_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1167_run16_eq : (box17503_4_gram1167_run8.bind (run row17503Orientation.signs 6 0x90529541504190a8409884a5)) = box17503_4_gram1167_run16 := by decide +kernel

private theorem box17503_4_gram1167_run : box17503_4_gram1165_right.bind (run row17503Orientation.signs 22 0x90529541504190a8409884a5928551a4905254a15081a051a9419541503191a851a8928551a454a1a9419541) = box17503_4_gram1167_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90529541504190a8409884a5928551a4905254a15081a051a9419541503191a851a8928551a454a1a9419541 box17503_4_gram1167_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90529541504190a8409884a5928551a4905254a15081a051a9419541 box17503_4_gram1167_run8_eq (box17503_4_gram1167_run16_eq))

def box17503_4_gram1167 : Tree 11 := .close 22 0x90529541504190a8409884a5928551a4905254a15081a051a9419541503191a851a8928551a454a1a9419541
private theorem box17503_4_gram1167_checked : box17503_4_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1165_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1167_run (by decide +kernel)

def box17503_4_gram1165 : Tree 11 := .split 24 0x918393a8a94191a4a94191a4918393a8a941918354a193a882a591a451a454a1a251a94195a853a851a891a49183a941 1 10 (157919275764189) box17503_4_gram1166 box17503_4_gram1167
private theorem box17503_4_gram1165_checked : box17503_4_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1157_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1165_run box17503_4_gram1165_left_eq box17503_4_gram1165_right_eq box17503_4_gram1166_checked box17503_4_gram1167_checked

def box17503_4_gram1157 : Tree 11 := .split 5 0x9031938191a491838031 8 10 (-4128141779637) box17503_4_gram1158 box17503_4_gram1165
private theorem box17503_4_gram1157_checked : box17503_4_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1143_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1157_run box17503_4_gram1157_left_eq box17503_4_gram1157_right_eq box17503_4_gram1158_checked box17503_4_gram1165_checked

def box17503_4_gram1143 : Tree 11 := .split 5 0x84a554a151a451a8a083 1 8 (171556306646228) box17503_4_gram1144 box17503_4_gram1157
theorem box17503_4_gram1143_checked : box17503_4_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1111_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1143_run box17503_4_gram1143_left_eq box17503_4_gram1143_right_eq box17503_4_gram1144_checked box17503_4_gram1157_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
