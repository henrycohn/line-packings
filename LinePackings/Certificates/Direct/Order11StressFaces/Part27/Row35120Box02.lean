module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35120 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35120_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35120Pattern row35120Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
private def box35120_2_start : Option (Grid 11) := box35120_2_startRows.map Grid.ofRows
private theorem box35120_2_start_eq : (some (angleStart row35120Pattern row35120Cuts (195077464062342, 195507329128337))) = box35120_2_start := by decide +kernel

private def box35120_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_start.bind (run row35120Orientation.signs 7 0x3210213063856185958391838031))).map Grid.toRows)
private def box35120_2_gram0_run0 : Option (Grid 11) := box35120_2_gram0_run0Rows.map Grid.ofRows
private theorem box35120_2_gram0_run0_eq : (box35120_2_start.bind (run row35120Orientation.signs 7 0x3210213063856185958391838031)) = box35120_2_gram0_run0 := by decide +kernel

private theorem box35120_2_gram0_run : box35120_2_start.bind (run row35120Orientation.signs 7 0x3210213063856185958391838031) = box35120_2_gram0_run0 :=
  box35120_2_gram0_run0_eq

private def box35120_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram0_run0 0 0 0 7 (92215466141150) false).map Grid.toRows)
private def box35120_2_gram0_left : Option (Grid 11) := box35120_2_gram0_leftRows.map Grid.ofRows
private theorem box35120_2_gram0_left_eq : splitChild? row35120Orientation.signs box35120_2_gram0_run0 0 0 0 7 (92215466141150) false = box35120_2_gram0_left := by decide +kernel

private def box35120_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram0_run0 0 0 0 7 (92215466141150) true).map Grid.toRows)
private def box35120_2_gram0_right : Option (Grid 11) := box35120_2_gram0_rightRows.map Grid.ofRows
private theorem box35120_2_gram0_right_eq : splitChild? row35120Orientation.signs box35120_2_gram0_run0 0 0 0 7 (92215466141150) true = box35120_2_gram0_right := by decide +kernel

private def box35120_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram0_left.bind (run row35120Orientation.signs 2 0x84909470))).map Grid.toRows)
private def box35120_2_gram1_run0 : Option (Grid 11) := box35120_2_gram1_run0Rows.map Grid.ofRows
private theorem box35120_2_gram1_run0_eq : (box35120_2_gram0_left.bind (run row35120Orientation.signs 2 0x84909470)) = box35120_2_gram1_run0 := by decide +kernel

private theorem box35120_2_gram1_run : box35120_2_gram0_left.bind (run row35120Orientation.signs 2 0x84909470) = box35120_2_gram1_run0 :=
  box35120_2_gram1_run0_eq

private def box35120_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram1_run0 0 0 3 7 (92674959982184) false).map Grid.toRows)
private def box35120_2_gram1_left : Option (Grid 11) := box35120_2_gram1_leftRows.map Grid.ofRows
private theorem box35120_2_gram1_left_eq : splitChild? row35120Orientation.signs box35120_2_gram1_run0 0 0 3 7 (92674959982184) false = box35120_2_gram1_left := by decide +kernel

private def box35120_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram1_run0 0 0 3 7 (92674959982184) true).map Grid.toRows)
private def box35120_2_gram1_right : Option (Grid 11) := box35120_2_gram1_rightRows.map Grid.ofRows
private theorem box35120_2_gram1_right_eq : splitChild? row35120Orientation.signs box35120_2_gram1_run0 0 0 3 7 (92674959982184) true = box35120_2_gram1_right := by decide +kernel

private theorem box35120_2_gram2_run : box35120_2_gram1_left.bind (run row35120Orientation.signs 0 0x0) = box35120_2_gram1_left :=
  run_from_zero row35120Orientation.signs 0 box35120_2_gram1_left

private def box35120_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram1_left 0 0 0 7 (40569534647557) false).map Grid.toRows)
private def box35120_2_gram2_left : Option (Grid 11) := box35120_2_gram2_leftRows.map Grid.ofRows
private theorem box35120_2_gram2_left_eq : splitChild? row35120Orientation.signs box35120_2_gram1_left 0 0 0 7 (40569534647557) false = box35120_2_gram2_left := by decide +kernel

private def box35120_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram1_left 0 0 0 7 (40569534647557) true).map Grid.toRows)
private def box35120_2_gram2_right : Option (Grid 11) := box35120_2_gram2_rightRows.map Grid.ofRows
private theorem box35120_2_gram2_right_eq : splitChild? row35120Orientation.signs box35120_2_gram1_left 0 0 0 7 (40569534647557) true = box35120_2_gram2_right := by decide +kernel

private def box35120_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram2_left.bind (run row35120Orientation.signs 8 0x96a496709470647064a976539670632060977653758132707130))).map Grid.toRows)
private def box35120_2_gram3_run0 : Option (Grid 11) := box35120_2_gram3_run0Rows.map Grid.ofRows
private theorem box35120_2_gram3_run0_eq : (box35120_2_gram2_left.bind (run row35120Orientation.signs 8 0x96a496709470647064a976539670632060977653758132707130)) = box35120_2_gram3_run0 := by decide +kernel

private def box35120_2_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram3_run0.bind (run row35120Orientation.signs 5 0x96a496709470647064a9))).map Grid.toRows)
private def box35120_2_gram3_run8 : Option (Grid 11) := box35120_2_gram3_run8Rows.map Grid.ofRows
private theorem box35120_2_gram3_run8_eq : (box35120_2_gram3_run0.bind (run row35120Orientation.signs 5 0x96a496709470647064a9)) = box35120_2_gram3_run8 := by decide +kernel

private theorem box35120_2_gram3_run : box35120_2_gram2_left.bind (run row35120Orientation.signs 13 0x96a496709470647064a976539670632060977653758132707130) = box35120_2_gram3_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x96a496709470647064a976539670632060977653758132707130 box35120_2_gram3_run0_eq (box35120_2_gram3_run8_eq)

def box35120_2_gram3 : Tree 11 := .close 13 0x96a496709470647064a976539670632060977653758132707130
private theorem box35120_2_gram3_checked : box35120_2_gram3.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram3_run (by decide +kernel)

private def box35120_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram2_right.bind (run row35120Orientation.signs 8 0x64a99670609776537581632071849283825332707130))).map Grid.toRows)
private def box35120_2_gram4_run0 : Option (Grid 11) := box35120_2_gram4_run0Rows.map Grid.ofRows
private theorem box35120_2_gram4_run0_eq : (box35120_2_gram2_right.bind (run row35120Orientation.signs 8 0x64a99670609776537581632071849283825332707130)) = box35120_2_gram4_run0 := by decide +kernel

private def box35120_2_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram4_run0.bind (run row35120Orientation.signs 3 0x64a996706097))).map Grid.toRows)
private def box35120_2_gram4_run8 : Option (Grid 11) := box35120_2_gram4_run8Rows.map Grid.ofRows
private theorem box35120_2_gram4_run8_eq : (box35120_2_gram4_run0.bind (run row35120Orientation.signs 3 0x64a996706097)) = box35120_2_gram4_run8 := by decide +kernel

private theorem box35120_2_gram4_run : box35120_2_gram2_right.bind (run row35120Orientation.signs 11 0x64a99670609776537581632071849283825332707130) = box35120_2_gram4_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x64a99670609776537581632071849283825332707130 box35120_2_gram4_run0_eq (box35120_2_gram4_run8_eq)

private def box35120_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram4_run8 0 0 3 7 (44187274999481) false).map Grid.toRows)
private def box35120_2_gram4_left : Option (Grid 11) := box35120_2_gram4_leftRows.map Grid.ofRows
private theorem box35120_2_gram4_left_eq : splitChild? row35120Orientation.signs box35120_2_gram4_run8 0 0 3 7 (44187274999481) false = box35120_2_gram4_left := by decide +kernel

private def box35120_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram4_run8 0 0 3 7 (44187274999481) true).map Grid.toRows)
private def box35120_2_gram4_right : Option (Grid 11) := box35120_2_gram4_rightRows.map Grid.ofRows
private theorem box35120_2_gram4_right_eq : splitChild? row35120Orientation.signs box35120_2_gram4_run8 0 0 3 7 (44187274999481) true = box35120_2_gram4_right := by decide +kernel

private def box35120_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram4_left.bind (run row35120Orientation.signs 8 0x92a6a296a276926596a452737653a7919670947064706370927076206097a19471847583957391739073765363727581847132707130))).map Grid.toRows)
private def box35120_2_gram5_run0 : Option (Grid 11) := box35120_2_gram5_run0Rows.map Grid.ofRows
private theorem box35120_2_gram5_run0_eq : (box35120_2_gram4_left.bind (run row35120Orientation.signs 8 0x92a6a296a276926596a452737653a7919670947064706370927076206097a19471847583957391739073765363727581847132707130)) = box35120_2_gram5_run0 := by decide +kernel

private def box35120_2_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram5_run0.bind (run row35120Orientation.signs 8 0x92a6a296a276926596a452737653a7919670947064706370927076206097a194718475839573))).map Grid.toRows)
private def box35120_2_gram5_run8 : Option (Grid 11) := box35120_2_gram5_run8Rows.map Grid.ofRows
private theorem box35120_2_gram5_run8_eq : (box35120_2_gram5_run0.bind (run row35120Orientation.signs 8 0x92a6a296a276926596a452737653a7919670947064706370927076206097a194718475839573)) = box35120_2_gram5_run8 := by decide +kernel

private def box35120_2_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram5_run8.bind (run row35120Orientation.signs 8 0x92a6a296a276926596a452737653a791967094706470))).map Grid.toRows)
private def box35120_2_gram5_run16 : Option (Grid 11) := box35120_2_gram5_run16Rows.map Grid.ofRows
private theorem box35120_2_gram5_run16_eq : (box35120_2_gram5_run8.bind (run row35120Orientation.signs 8 0x92a6a296a276926596a452737653a791967094706470)) = box35120_2_gram5_run16 := by decide +kernel

private def box35120_2_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram5_run16.bind (run row35120Orientation.signs 3 0x92a6a296a276))).map Grid.toRows)
private def box35120_2_gram5_run24 : Option (Grid 11) := box35120_2_gram5_run24Rows.map Grid.ofRows
private theorem box35120_2_gram5_run24_eq : (box35120_2_gram5_run16.bind (run row35120Orientation.signs 3 0x92a6a296a276)) = box35120_2_gram5_run24 := by decide +kernel

private theorem box35120_2_gram5_run : box35120_2_gram4_left.bind (run row35120Orientation.signs 27 0x92a6a296a276926596a452737653a7919670947064706370927076206097a19471847583957391739073765363727581847132707130) = box35120_2_gram5_run24 :=
  run_from_eq row35120Orientation.signs 8 19 0x92a6a296a276926596a452737653a7919670947064706370927076206097a19471847583957391739073765363727581847132707130 box35120_2_gram5_run0_eq (run_from_eq row35120Orientation.signs 8 11 0x92a6a296a276926596a452737653a7919670947064706370927076206097a194718475839573 box35120_2_gram5_run8_eq (run_from_eq row35120Orientation.signs 8 3 0x92a6a296a276926596a452737653a791967094706470 box35120_2_gram5_run16_eq (box35120_2_gram5_run24_eq)))

def box35120_2_gram5 : Tree 11 := .close 27 0x92a6a296a276926596a452737653a7919670947064706370927076206097a19471847583957391739073765363727581847132707130
private theorem box35120_2_gram5_checked : box35120_2_gram5.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram5_run (by decide +kernel)

private def box35120_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram4_right.bind (run row35120Orientation.signs 8 0x96a4967094706470762060974081847076206097978390738073))).map Grid.toRows)
private def box35120_2_gram6_run0 : Option (Grid 11) := box35120_2_gram6_run0Rows.map Grid.ofRows
private theorem box35120_2_gram6_run0_eq : (box35120_2_gram4_right.bind (run row35120Orientation.signs 8 0x96a4967094706470762060974081847076206097978390738073)) = box35120_2_gram6_run0 := by decide +kernel

private def box35120_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram6_run0.bind (run row35120Orientation.signs 5 0x96a49670947064707620))).map Grid.toRows)
private def box35120_2_gram6_run8 : Option (Grid 11) := box35120_2_gram6_run8Rows.map Grid.ofRows
private theorem box35120_2_gram6_run8_eq : (box35120_2_gram6_run0.bind (run row35120Orientation.signs 5 0x96a49670947064707620)) = box35120_2_gram6_run8 := by decide +kernel

private theorem box35120_2_gram6_run : box35120_2_gram4_right.bind (run row35120Orientation.signs 13 0x96a4967094706470762060974081847076206097978390738073) = box35120_2_gram6_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x96a4967094706470762060974081847076206097978390738073 box35120_2_gram6_run0_eq (box35120_2_gram6_run8_eq)

def box35120_2_gram6 : Tree 11 := .close 13 0x96a4967094706470762060974081847076206097978390738073
private theorem box35120_2_gram6_checked : box35120_2_gram6.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram6_run (by decide +kernel)

def box35120_2_gram4 : Tree 11 := .split 11 0x64a99670609776537581632071849283825332707130 3 7 (44187274999481) box35120_2_gram5 box35120_2_gram6
private theorem box35120_2_gram4_checked : box35120_2_gram4.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram4_run box35120_2_gram4_left_eq box35120_2_gram4_right_eq box35120_2_gram5_checked box35120_2_gram6_checked

def box35120_2_gram2 : Tree 11 := .split 0 0x0 0 7 (40569534647557) box35120_2_gram3 box35120_2_gram4
private theorem box35120_2_gram2_checked : box35120_2_gram2.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram2_run box35120_2_gram2_left_eq box35120_2_gram2_right_eq box35120_2_gram3_checked box35120_2_gram4_checked

private def box35120_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram1_right.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a194827380737032438140819180947084702130732032108073703221307320321021303270))).map Grid.toRows)
private def box35120_2_gram7_run0 : Option (Grid 11) := box35120_2_gram7_run0Rows.map Grid.ofRows
private theorem box35120_2_gram7_run0_eq : (box35120_2_gram1_right.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a194827380737032438140819180947084702130732032108073703221307320321021303270)) = box35120_2_gram7_run0 := by decide +kernel

private def box35120_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram7_run0.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a1948273807370324381408191809470847021307320))).map Grid.toRows)
private def box35120_2_gram7_run8 : Option (Grid 11) := box35120_2_gram7_run8Rows.map Grid.ofRows
private theorem box35120_2_gram7_run8_eq : (box35120_2_gram7_run0.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a1948273807370324381408191809470847021307320)) = box35120_2_gram7_run8 := by decide +kernel

private def box35120_2_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram7_run8.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a19482738073))).map Grid.toRows)
private def box35120_2_gram7_run16 : Option (Grid 11) := box35120_2_gram7_run16Rows.map Grid.ofRows
private theorem box35120_2_gram7_run16_eq : (box35120_2_gram7_run8.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a19482738073)) = box35120_2_gram7_run16 := by decide +kernel

private def box35120_2_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram7_run16.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a19492838273a28142816021918094708470))).map Grid.toRows)
private def box35120_2_gram7_run24 : Option (Grid 11) := box35120_2_gram7_run24Rows.map Grid.ofRows
private theorem box35120_2_gram7_run24_eq : (box35120_2_gram7_run16.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a19492838273a28142816021918094708470)) = box35120_2_gram7_run24 := by decide +kernel

private def box35120_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram7_run24.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a194))).map Grid.toRows)
private def box35120_2_gram7_run32 : Option (Grid 11) := box35120_2_gram7_run32Rows.map Grid.ofRows
private theorem box35120_2_gram7_run32_eq : (box35120_2_gram7_run24.bind (run row35120Orientation.signs 8 0x90a4a062a291a281a031213092a4a394a194)) = box35120_2_gram7_run32 := by decide +kernel

private def box35120_2_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram7_run32.bind (run row35120Orientation.signs 1 0x90a4))).map Grid.toRows)
private def box35120_2_gram7_run40 : Option (Grid 11) := box35120_2_gram7_run40Rows.map Grid.ofRows
private theorem box35120_2_gram7_run40_eq : (box35120_2_gram7_run32.bind (run row35120Orientation.signs 1 0x90a4)) = box35120_2_gram7_run40 := by decide +kernel

private theorem box35120_2_gram7_run : box35120_2_gram1_right.bind (run row35120Orientation.signs 41 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a194827380737032438140819180947084702130732032108073703221307320321021303270) = box35120_2_gram7_run40 :=
  run_from_eq row35120Orientation.signs 8 33 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a194827380737032438140819180947084702130732032108073703221307320321021303270 box35120_2_gram7_run0_eq (run_from_eq row35120Orientation.signs 8 25 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a1948273807370324381408191809470847021307320 box35120_2_gram7_run8_eq (run_from_eq row35120Orientation.signs 8 17 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a19482738073 box35120_2_gram7_run16_eq (run_from_eq row35120Orientation.signs 8 9 0x90a4a062a291a281a031213092a4a394a19492838273a28142816021918094708470 box35120_2_gram7_run24_eq (run_from_eq row35120Orientation.signs 8 1 0x90a4a062a291a281a031213092a4a394a194 box35120_2_gram7_run32_eq (box35120_2_gram7_run40_eq)))))

def box35120_2_gram7 : Tree 11 := .close 41 0x90a4a062a291a281a031213092a4a394a19492838273a2814281602191809470847043703270213073203210a194827380737032438140819180947084702130732032108073703221307320321021303270
private theorem box35120_2_gram7_checked : box35120_2_gram7.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram7_run (by decide +kernel)

def box35120_2_gram1 : Tree 11 := .split 2 0x84909470 3 7 (92674959982184) box35120_2_gram2 box35120_2_gram7
private theorem box35120_2_gram1_checked : box35120_2_gram1.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram1_run box35120_2_gram1_left_eq box35120_2_gram1_right_eq box35120_2_gram2_checked box35120_2_gram7_checked

private def box35120_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram0_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_2_gram8_run0 : Option (Grid 11) := box35120_2_gram8_run0Rows.map Grid.ofRows
private theorem box35120_2_gram8_run0_eq : (box35120_2_gram0_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_2_gram8_run0 := by decide +kernel

private theorem box35120_2_gram8_run : box35120_2_gram0_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_2_gram8_run0 :=
  box35120_2_gram8_run0_eq

private def box35120_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram8_run0 0 0 3 7 (95603459572557) false).map Grid.toRows)
private def box35120_2_gram8_left : Option (Grid 11) := box35120_2_gram8_leftRows.map Grid.ofRows
private theorem box35120_2_gram8_left_eq : splitChild? row35120Orientation.signs box35120_2_gram8_run0 0 0 3 7 (95603459572557) false = box35120_2_gram8_left := by decide +kernel

private def box35120_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram8_run0 0 0 3 7 (95603459572557) true).map Grid.toRows)
private def box35120_2_gram8_right : Option (Grid 11) := box35120_2_gram8_rightRows.map Grid.ofRows
private theorem box35120_2_gram8_right_eq : splitChild? row35120Orientation.signs box35120_2_gram8_run0 0 0 3 7 (95603459572557) true = box35120_2_gram8_right := by decide +kernel

private def box35120_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram8_left.bind (run row35120Orientation.signs 1 0x7583))).map Grid.toRows)
private def box35120_2_gram9_run0 : Option (Grid 11) := box35120_2_gram9_run0Rows.map Grid.ofRows
private theorem box35120_2_gram9_run0_eq : (box35120_2_gram8_left.bind (run row35120Orientation.signs 1 0x7583)) = box35120_2_gram9_run0 := by decide +kernel

private theorem box35120_2_gram9_run : box35120_2_gram8_left.bind (run row35120Orientation.signs 1 0x7583) = box35120_2_gram9_run0 :=
  box35120_2_gram9_run0_eq

private def box35120_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram9_run0 0 0 0 7 (143861397634743) false).map Grid.toRows)
private def box35120_2_gram9_left : Option (Grid 11) := box35120_2_gram9_leftRows.map Grid.ofRows
private theorem box35120_2_gram9_left_eq : splitChild? row35120Orientation.signs box35120_2_gram9_run0 0 0 0 7 (143861397634743) false = box35120_2_gram9_left := by decide +kernel

private def box35120_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram9_run0 0 0 0 7 (143861397634743) true).map Grid.toRows)
private def box35120_2_gram9_right : Option (Grid 11) := box35120_2_gram9_rightRows.map Grid.ofRows
private theorem box35120_2_gram9_right_eq : splitChild? row35120Orientation.signs box35120_2_gram9_run0 0 0 0 7 (143861397634743) true = box35120_2_gram9_right := by decide +kernel

private def box35120_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram9_left.bind (run row35120Orientation.signs 3 0x928382703270))).map Grid.toRows)
private def box35120_2_gram10_run0 : Option (Grid 11) := box35120_2_gram10_run0Rows.map Grid.ofRows
private theorem box35120_2_gram10_run0_eq : (box35120_2_gram9_left.bind (run row35120Orientation.signs 3 0x928382703270)) = box35120_2_gram10_run0 := by decide +kernel

private theorem box35120_2_gram10_run : box35120_2_gram9_left.bind (run row35120Orientation.signs 3 0x928382703270) = box35120_2_gram10_run0 :=
  box35120_2_gram10_run0_eq

private def box35120_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram10_run0 0 0 3 7 (45651524794667) false).map Grid.toRows)
private def box35120_2_gram10_left : Option (Grid 11) := box35120_2_gram10_leftRows.map Grid.ofRows
private theorem box35120_2_gram10_left_eq : splitChild? row35120Orientation.signs box35120_2_gram10_run0 0 0 3 7 (45651524794667) false = box35120_2_gram10_left := by decide +kernel

private def box35120_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram10_run0 0 0 3 7 (45651524794667) true).map Grid.toRows)
private def box35120_2_gram10_right : Option (Grid 11) := box35120_2_gram10_rightRows.map Grid.ofRows
private theorem box35120_2_gram10_right_eq : splitChild? row35120Orientation.signs box35120_2_gram10_run0 0 0 3 7 (45651524794667) true = box35120_2_gram10_right := by decide +kernel

private def box35120_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a253a5969670927076206097528776857583908395738073865363723270))).map Grid.toRows)
private def box35120_2_gram11_run0 : Option (Grid 11) := box35120_2_gram11_run0Rows.map Grid.ofRows
private theorem box35120_2_gram11_run0_eq : (box35120_2_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a253a5969670927076206097528776857583908395738073865363723270)) = box35120_2_gram11_run0 := by decide +kernel

private def box35120_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram11_run0.bind (run row35120Orientation.signs 8 0x92a6a253a59696709270762060975287))).map Grid.toRows)
private def box35120_2_gram11_run8 : Option (Grid 11) := box35120_2_gram11_run8Rows.map Grid.ofRows
private theorem box35120_2_gram11_run8_eq : (box35120_2_gram11_run0.bind (run row35120Orientation.signs 8 0x92a6a253a59696709270762060975287)) = box35120_2_gram11_run8 := by decide +kernel

private theorem box35120_2_gram11_run : box35120_2_gram10_left.bind (run row35120Orientation.signs 16 0x92a6a253a5969670927076206097528776857583908395738073865363723270) = box35120_2_gram11_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x92a6a253a5969670927076206097528776857583908395738073865363723270 box35120_2_gram11_run0_eq (box35120_2_gram11_run8_eq)

def box35120_2_gram11 : Tree 11 := .close 16 0x92a6a253a5969670927076206097528776857583908395738073865363723270
private theorem box35120_2_gram11_checked : box35120_2_gram11.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram11_run (by decide +kernel)

private def box35120_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram10_right.bind (run row35120Orientation.signs 6 0x978376536372758132707130))).map Grid.toRows)
private def box35120_2_gram12_run0 : Option (Grid 11) := box35120_2_gram12_run0Rows.map Grid.ofRows
private theorem box35120_2_gram12_run0_eq : (box35120_2_gram10_right.bind (run row35120Orientation.signs 6 0x978376536372758132707130)) = box35120_2_gram12_run0 := by decide +kernel

private theorem box35120_2_gram12_run : box35120_2_gram10_right.bind (run row35120Orientation.signs 6 0x978376536372758132707130) = box35120_2_gram12_run0 :=
  box35120_2_gram12_run0_eq

private def box35120_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram12_run0 0 0 0 7 (118038431887946) false).map Grid.toRows)
private def box35120_2_gram12_left : Option (Grid 11) := box35120_2_gram12_leftRows.map Grid.ofRows
private theorem box35120_2_gram12_left_eq : splitChild? row35120Orientation.signs box35120_2_gram12_run0 0 0 0 7 (118038431887946) false = box35120_2_gram12_left := by decide +kernel

private def box35120_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram12_run0 0 0 0 7 (118038431887946) true).map Grid.toRows)
private def box35120_2_gram12_right : Option (Grid 11) := box35120_2_gram12_rightRows.map Grid.ofRows
private theorem box35120_2_gram12_right_eq : splitChild? row35120Orientation.signs box35120_2_gram12_run0 0 0 0 7 (118038431887946) true = box35120_2_gram12_right := by decide +kernel

private def box35120_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram12_left.bind (run row35120Orientation.signs 8 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a194865396706470637092708270762064a96097907380737653637275819670947032707130))).map Grid.toRows)
private def box35120_2_gram13_run0 : Option (Grid 11) := box35120_2_gram13_run0Rows.map Grid.ofRows
private theorem box35120_2_gram13_run0_eq : (box35120_2_gram12_left.bind (run row35120Orientation.signs 8 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a194865396706470637092708270762064a96097907380737653637275819670947032707130)) = box35120_2_gram13_run0 := by decide +kernel

private def box35120_2_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram13_run0.bind (run row35120Orientation.signs 8 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a194865396706470637092708270762064a960979073))).map Grid.toRows)
private def box35120_2_gram13_run8 : Option (Grid 11) := box35120_2_gram13_run8Rows.map Grid.ofRows
private theorem box35120_2_gram13_run8_eq : (box35120_2_gram13_run0.bind (run row35120Orientation.signs 8 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a194865396706470637092708270762064a960979073)) = box35120_2_gram13_run8 := by decide +kernel

private def box35120_2_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram13_run8.bind (run row35120Orientation.signs 8 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a19486539670))).map Grid.toRows)
private def box35120_2_gram13_run16 : Option (Grid 11) := box35120_2_gram13_run16Rows.map Grid.ofRows
private theorem box35120_2_gram13_run16_eq : (box35120_2_gram13_run8.bind (run row35120Orientation.signs 8 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a19486539670)) = box35120_2_gram13_run16 := by decide +kernel

private def box35120_2_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram13_run16.bind (run row35120Orientation.signs 8 0xa074a764a064a793a362a062a2812130762064a9a39863973297))).map Grid.toRows)
private def box35120_2_gram13_run24 : Option (Grid 11) := box35120_2_gram13_run24Rows.map Grid.ofRows
private theorem box35120_2_gram13_run24_eq : (box35120_2_gram13_run16.bind (run row35120Orientation.signs 8 0xa074a764a064a793a362a062a2812130762064a9a39863973297)) = box35120_2_gram13_run24 := by decide +kernel

private def box35120_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram13_run24.bind (run row35120Orientation.signs 5 0xa074a764a064a793a362))).map Grid.toRows)
private def box35120_2_gram13_run32 : Option (Grid 11) := box35120_2_gram13_run32Rows.map Grid.ofRows
private theorem box35120_2_gram13_run32_eq : (box35120_2_gram13_run24.bind (run row35120Orientation.signs 5 0xa074a764a064a793a362)) = box35120_2_gram13_run32 := by decide +kernel

private theorem box35120_2_gram13_run : box35120_2_gram12_left.bind (run row35120Orientation.signs 37 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a194865396706470637092708270762064a96097907380737653637275819670947032707130) = box35120_2_gram13_run32 :=
  run_from_eq row35120Orientation.signs 8 29 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a194865396706470637092708270762064a96097907380737653637275819670947032707130 box35120_2_gram13_run0_eq (run_from_eq row35120Orientation.signs 8 21 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a194865396706470637092708270762064a960979073 box35120_2_gram13_run8_eq (run_from_eq row35120Orientation.signs 8 13 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a19486539670 box35120_2_gram13_run16_eq (run_from_eq row35120Orientation.signs 8 5 0xa074a764a064a793a362a062a2812130762064a9a39863973297 box35120_2_gram13_run24_eq (box35120_2_gram13_run32_eq))))

def box35120_2_gram13 : Tree 11 := .close 37 0xa074a764a064a793a362a062a2812130762064a9a39863973297609794a692a6a896a276a194865396706470637092708270762064a96097907380737653637275819670947032707130
private theorem box35120_2_gram13_checked : box35120_2_gram13.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram13_run (by decide +kernel)

private def box35120_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram12_right.bind (run row35120Orientation.signs 8 0x92a6a27676909670927076206097765363726072758132707130))).map Grid.toRows)
private def box35120_2_gram14_run0 : Option (Grid 11) := box35120_2_gram14_run0Rows.map Grid.ofRows
private theorem box35120_2_gram14_run0_eq : (box35120_2_gram12_right.bind (run row35120Orientation.signs 8 0x92a6a27676909670927076206097765363726072758132707130)) = box35120_2_gram14_run0 := by decide +kernel

private def box35120_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram14_run0.bind (run row35120Orientation.signs 5 0x92a6a276769096709270))).map Grid.toRows)
private def box35120_2_gram14_run8 : Option (Grid 11) := box35120_2_gram14_run8Rows.map Grid.ofRows
private theorem box35120_2_gram14_run8_eq : (box35120_2_gram14_run0.bind (run row35120Orientation.signs 5 0x92a6a276769096709270)) = box35120_2_gram14_run8 := by decide +kernel

private theorem box35120_2_gram14_run : box35120_2_gram12_right.bind (run row35120Orientation.signs 13 0x92a6a27676909670927076206097765363726072758132707130) = box35120_2_gram14_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6a27676909670927076206097765363726072758132707130 box35120_2_gram14_run0_eq (box35120_2_gram14_run8_eq)

def box35120_2_gram14 : Tree 11 := .close 13 0x92a6a27676909670927076206097765363726072758132707130
private theorem box35120_2_gram14_checked : box35120_2_gram14.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram14_run (by decide +kernel)

def box35120_2_gram12 : Tree 11 := .split 6 0x978376536372758132707130 0 7 (118038431887946) box35120_2_gram13 box35120_2_gram14
private theorem box35120_2_gram12_checked : box35120_2_gram12.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram12_run box35120_2_gram12_left_eq box35120_2_gram12_right_eq box35120_2_gram13_checked box35120_2_gram14_checked

def box35120_2_gram10 : Tree 11 := .split 3 0x928382703270 3 7 (45651524794667) box35120_2_gram11 box35120_2_gram12
private theorem box35120_2_gram10_checked : box35120_2_gram10.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram10_run box35120_2_gram10_left_eq box35120_2_gram10_right_eq box35120_2_gram11_checked box35120_2_gram12_checked

private def box35120_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram9_right.bind (run row35120Orientation.signs 8 0x6072765332706320607273817190327091737190))).map Grid.toRows)
private def box35120_2_gram15_run0 : Option (Grid 11) := box35120_2_gram15_run0Rows.map Grid.ofRows
private theorem box35120_2_gram15_run0_eq : (box35120_2_gram9_right.bind (run row35120Orientation.signs 8 0x6072765332706320607273817190327091737190)) = box35120_2_gram15_run0 := by decide +kernel

private def box35120_2_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram15_run0.bind (run row35120Orientation.signs 2 0x60727653))).map Grid.toRows)
private def box35120_2_gram15_run8 : Option (Grid 11) := box35120_2_gram15_run8Rows.map Grid.ofRows
private theorem box35120_2_gram15_run8_eq : (box35120_2_gram15_run0.bind (run row35120Orientation.signs 2 0x60727653)) = box35120_2_gram15_run8 := by decide +kernel

private theorem box35120_2_gram15_run : box35120_2_gram9_right.bind (run row35120Orientation.signs 10 0x6072765332706320607273817190327091737190) = box35120_2_gram15_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x6072765332706320607273817190327091737190 box35120_2_gram15_run0_eq (box35120_2_gram15_run8_eq)

private def box35120_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram15_run8 0 0 3 7 (50884318902935) false).map Grid.toRows)
private def box35120_2_gram15_left : Option (Grid 11) := box35120_2_gram15_leftRows.map Grid.ofRows
private theorem box35120_2_gram15_left_eq : splitChild? row35120Orientation.signs box35120_2_gram15_run8 0 0 3 7 (50884318902935) false = box35120_2_gram15_left := by decide +kernel

private def box35120_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram15_run8 0 0 3 7 (50884318902935) true).map Grid.toRows)
private def box35120_2_gram15_right : Option (Grid 11) := box35120_2_gram15_rightRows.map Grid.ofRows
private theorem box35120_2_gram15_right_eq : splitChild? row35120Orientation.signs box35120_2_gram15_run8 0 0 3 7 (50884318902935) true = box35120_2_gram15_right := by decide +kernel

private def box35120_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram15_left.bind (run row35120Orientation.signs 8 0xa762a7917690719097606097a1949173765360727032978194818471739071903270768575837183908391738073865370326320))).map Grid.toRows)
private def box35120_2_gram16_run0 : Option (Grid 11) := box35120_2_gram16_run0Rows.map Grid.ofRows
private theorem box35120_2_gram16_run0_eq : (box35120_2_gram15_left.bind (run row35120Orientation.signs 8 0xa762a7917690719097606097a1949173765360727032978194818471739071903270768575837183908391738073865370326320)) = box35120_2_gram16_run0 := by decide +kernel

private def box35120_2_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram16_run0.bind (run row35120Orientation.signs 8 0xa762a7917690719097606097a19491737653607270329781948184717390719032707685))).map Grid.toRows)
private def box35120_2_gram16_run8 : Option (Grid 11) := box35120_2_gram16_run8Rows.map Grid.ofRows
private theorem box35120_2_gram16_run8_eq : (box35120_2_gram16_run0.bind (run row35120Orientation.signs 8 0xa762a7917690719097606097a19491737653607270329781948184717390719032707685)) = box35120_2_gram16_run8 := by decide +kernel

private def box35120_2_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram16_run8.bind (run row35120Orientation.signs 8 0xa762a7917690719097606097a194917376536072))).map Grid.toRows)
private def box35120_2_gram16_run16 : Option (Grid 11) := box35120_2_gram16_run16Rows.map Grid.ofRows
private theorem box35120_2_gram16_run16_eq : (box35120_2_gram16_run8.bind (run row35120Orientation.signs 8 0xa762a7917690719097606097a194917376536072)) = box35120_2_gram16_run16 := by decide +kernel

private def box35120_2_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram16_run16.bind (run row35120Orientation.signs 2 0xa762a791))).map Grid.toRows)
private def box35120_2_gram16_run24 : Option (Grid 11) := box35120_2_gram16_run24Rows.map Grid.ofRows
private theorem box35120_2_gram16_run24_eq : (box35120_2_gram16_run16.bind (run row35120Orientation.signs 2 0xa762a791)) = box35120_2_gram16_run24 := by decide +kernel

private theorem box35120_2_gram16_run : box35120_2_gram15_left.bind (run row35120Orientation.signs 26 0xa762a7917690719097606097a1949173765360727032978194818471739071903270768575837183908391738073865370326320) = box35120_2_gram16_run24 :=
  run_from_eq row35120Orientation.signs 8 18 0xa762a7917690719097606097a1949173765360727032978194818471739071903270768575837183908391738073865370326320 box35120_2_gram16_run0_eq (run_from_eq row35120Orientation.signs 8 10 0xa762a7917690719097606097a19491737653607270329781948184717390719032707685 box35120_2_gram16_run8_eq (run_from_eq row35120Orientation.signs 8 2 0xa762a7917690719097606097a194917376536072 box35120_2_gram16_run16_eq (box35120_2_gram16_run24_eq)))

def box35120_2_gram16 : Tree 11 := .close 26 0xa762a7917690719097606097a1949173765360727032978194818471739071903270768575837183908391738073865370326320
private theorem box35120_2_gram16_checked : box35120_2_gram16.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram16_run (by decide +kernel)

private def box35120_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram15_right.bind (run row35120Orientation.signs 1 0x9783))).map Grid.toRows)
private def box35120_2_gram17_run0 : Option (Grid 11) := box35120_2_gram17_run0Rows.map Grid.ofRows
private theorem box35120_2_gram17_run0_eq : (box35120_2_gram15_right.bind (run row35120Orientation.signs 1 0x9783)) = box35120_2_gram17_run0 := by decide +kernel

private theorem box35120_2_gram17_run : box35120_2_gram15_right.bind (run row35120Orientation.signs 1 0x9783) = box35120_2_gram17_run0 :=
  box35120_2_gram17_run0_eq

private def box35120_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram17_run0 0 0 0 7 (169684363381540) false).map Grid.toRows)
private def box35120_2_gram17_left : Option (Grid 11) := box35120_2_gram17_leftRows.map Grid.ofRows
private theorem box35120_2_gram17_left_eq : splitChild? row35120Orientation.signs box35120_2_gram17_run0 0 0 0 7 (169684363381540) false = box35120_2_gram17_left := by decide +kernel

private def box35120_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram17_run0 0 0 0 7 (169684363381540) true).map Grid.toRows)
private def box35120_2_gram17_right : Option (Grid 11) := box35120_2_gram17_rightRows.map Grid.ofRows
private theorem box35120_2_gram17_right_eq : splitChild? row35120Orientation.signs box35120_2_gram17_run0 0 0 0 7 (169684363381540) true = box35120_2_gram17_right := by decide +kernel

private def box35120_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram17_left.bind (run row35120Orientation.signs 8 0x765363206398865360729670765363206072765363203270))).map Grid.toRows)
private def box35120_2_gram18_run0 : Option (Grid 11) := box35120_2_gram18_run0Rows.map Grid.ofRows
private theorem box35120_2_gram18_run0_eq : (box35120_2_gram17_left.bind (run row35120Orientation.signs 8 0x765363206398865360729670765363206072765363203270)) = box35120_2_gram18_run0 := by decide +kernel

private def box35120_2_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram18_run0.bind (run row35120Orientation.signs 4 0x7653632063988653))).map Grid.toRows)
private def box35120_2_gram18_run8 : Option (Grid 11) := box35120_2_gram18_run8Rows.map Grid.ofRows
private theorem box35120_2_gram18_run8_eq : (box35120_2_gram18_run0.bind (run row35120Orientation.signs 4 0x7653632063988653)) = box35120_2_gram18_run8 := by decide +kernel

private theorem box35120_2_gram18_run : box35120_2_gram17_left.bind (run row35120Orientation.signs 12 0x765363206398865360729670765363206072765363203270) = box35120_2_gram18_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x765363206398865360729670765363206072765363203270 box35120_2_gram18_run0_eq (box35120_2_gram18_run8_eq)

private def box35120_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram18_run8 0 0 3 7 (73243889237746) false).map Grid.toRows)
private def box35120_2_gram18_left : Option (Grid 11) := box35120_2_gram18_leftRows.map Grid.ofRows
private theorem box35120_2_gram18_left_eq : splitChild? row35120Orientation.signs box35120_2_gram18_run8 0 0 3 7 (73243889237746) false = box35120_2_gram18_left := by decide +kernel

private def box35120_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram18_run8 0 0 3 7 (73243889237746) true).map Grid.toRows)
private def box35120_2_gram18_right : Option (Grid 11) := box35120_2_gram18_rightRows.map Grid.ofRows
private theorem box35120_2_gram18_right_eq : splitChild? row35120Orientation.signs box35120_2_gram18_run8 0 0 3 7 (73243889237746) true = box35120_2_gram18_right := by decide +kernel

private def box35120_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram18_left.bind (run row35120Orientation.signs 7 0x9760609790838073607276323270))).map Grid.toRows)
private def box35120_2_gram19_run0 : Option (Grid 11) := box35120_2_gram19_run0Rows.map Grid.ofRows
private theorem box35120_2_gram19_run0_eq : (box35120_2_gram18_left.bind (run row35120Orientation.signs 7 0x9760609790838073607276323270)) = box35120_2_gram19_run0 := by decide +kernel

private theorem box35120_2_gram19_run : box35120_2_gram18_left.bind (run row35120Orientation.signs 7 0x9760609790838073607276323270) = box35120_2_gram19_run0 :=
  box35120_2_gram19_run0_eq

def box35120_2_gram19 : Tree 11 := .close 7 0x9760609790838073607276323270
private theorem box35120_2_gram19_checked : box35120_2_gram19.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram19_run (by decide +kernel)

private def box35120_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram18_right.bind (run row35120Orientation.signs 8 0x7693637276906097978390838073765363703270))).map Grid.toRows)
private def box35120_2_gram20_run0 : Option (Grid 11) := box35120_2_gram20_run0Rows.map Grid.ofRows
private theorem box35120_2_gram20_run0_eq : (box35120_2_gram18_right.bind (run row35120Orientation.signs 8 0x7693637276906097978390838073765363703270)) = box35120_2_gram20_run0 := by decide +kernel

private def box35120_2_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram20_run0.bind (run row35120Orientation.signs 2 0x76936372))).map Grid.toRows)
private def box35120_2_gram20_run8 : Option (Grid 11) := box35120_2_gram20_run8Rows.map Grid.ofRows
private theorem box35120_2_gram20_run8_eq : (box35120_2_gram20_run0.bind (run row35120Orientation.signs 2 0x76936372)) = box35120_2_gram20_run8 := by decide +kernel

private theorem box35120_2_gram20_run : box35120_2_gram18_right.bind (run row35120Orientation.signs 10 0x7693637276906097978390838073765363703270) = box35120_2_gram20_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x7693637276906097978390838073765363703270 box35120_2_gram20_run0_eq (box35120_2_gram20_run8_eq)

def box35120_2_gram20 : Tree 11 := .close 10 0x7693637276906097978390838073765363703270
private theorem box35120_2_gram20_checked : box35120_2_gram20.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram20_run (by decide +kernel)

def box35120_2_gram18 : Tree 11 := .split 12 0x765363206398865360729670765363206072765363203270 3 7 (73243889237746) box35120_2_gram19 box35120_2_gram20
private theorem box35120_2_gram18_checked : box35120_2_gram18.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram18_run box35120_2_gram18_left_eq box35120_2_gram18_right_eq box35120_2_gram19_checked box35120_2_gram20_checked

private def box35120_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram17_right.bind (run row35120Orientation.signs 8 0x76537581719063209173607271909173765371902130632090839173807332707130))).map Grid.toRows)
private def box35120_2_gram21_run0 : Option (Grid 11) := box35120_2_gram21_run0Rows.map Grid.ofRows
private theorem box35120_2_gram21_run0_eq : (box35120_2_gram17_right.bind (run row35120Orientation.signs 8 0x76537581719063209173607271909173765371902130632090839173807332707130)) = box35120_2_gram21_run0 := by decide +kernel

private def box35120_2_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram21_run0.bind (run row35120Orientation.signs 8 0x765375817190632091736072719091737653))).map Grid.toRows)
private def box35120_2_gram21_run8 : Option (Grid 11) := box35120_2_gram21_run8Rows.map Grid.ofRows
private theorem box35120_2_gram21_run8_eq : (box35120_2_gram21_run0.bind (run row35120Orientation.signs 8 0x765375817190632091736072719091737653)) = box35120_2_gram21_run8 := by decide +kernel

private def box35120_2_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram21_run8.bind (run row35120Orientation.signs 1 0x7653))).map Grid.toRows)
private def box35120_2_gram21_run16 : Option (Grid 11) := box35120_2_gram21_run16Rows.map Grid.ofRows
private theorem box35120_2_gram21_run16_eq : (box35120_2_gram21_run8.bind (run row35120Orientation.signs 1 0x7653)) = box35120_2_gram21_run16 := by decide +kernel

private theorem box35120_2_gram21_run : box35120_2_gram17_right.bind (run row35120Orientation.signs 17 0x76537581719063209173607271909173765371902130632090839173807332707130) = box35120_2_gram21_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x76537581719063209173607271909173765371902130632090839173807332707130 box35120_2_gram21_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x765375817190632091736072719091737653 box35120_2_gram21_run8_eq (box35120_2_gram21_run16_eq))

private def box35120_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram21_run16 0 0 3 7 (73243889237746) false).map Grid.toRows)
private def box35120_2_gram21_left : Option (Grid 11) := box35120_2_gram21_leftRows.map Grid.ofRows
private theorem box35120_2_gram21_left_eq : splitChild? row35120Orientation.signs box35120_2_gram21_run16 0 0 3 7 (73243889237746) false = box35120_2_gram21_left := by decide +kernel

private def box35120_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram21_run16 0 0 3 7 (73243889237746) true).map Grid.toRows)
private def box35120_2_gram21_right : Option (Grid 11) := box35120_2_gram21_rightRows.map Grid.ofRows
private theorem box35120_2_gram21_right_eq : splitChild? row35120Orientation.signs box35120_2_gram21_run16 0 0 3 7 (73243889237746) true = box35120_2_gram21_right := by decide +kernel

private def box35120_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram21_left.bind (run row35120Orientation.signs 8 0x92a6a296926592839673957352735263637276327581827171902130632032106398869596859083957352739173217380738653637260723270))).map Grid.toRows)
private def box35120_2_gram22_run0 : Option (Grid 11) := box35120_2_gram22_run0Rows.map Grid.ofRows
private theorem box35120_2_gram22_run0_eq : (box35120_2_gram21_left.bind (run row35120Orientation.signs 8 0x92a6a296926592839673957352735263637276327581827171902130632032106398869596859083957352739173217380738653637260723270)) = box35120_2_gram22_run0 := by decide +kernel

private def box35120_2_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram22_run0.bind (run row35120Orientation.signs 8 0x92a6a2969265928396739573527352636372763275818271719021306320321063988695968590839573))).map Grid.toRows)
private def box35120_2_gram22_run8 : Option (Grid 11) := box35120_2_gram22_run8Rows.map Grid.ofRows
private theorem box35120_2_gram22_run8_eq : (box35120_2_gram22_run0.bind (run row35120Orientation.signs 8 0x92a6a2969265928396739573527352636372763275818271719021306320321063988695968590839573)) = box35120_2_gram22_run8 := by decide +kernel

private def box35120_2_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram22_run8.bind (run row35120Orientation.signs 8 0x92a6a29692659283967395735273526363727632758182717190))).map Grid.toRows)
private def box35120_2_gram22_run16 : Option (Grid 11) := box35120_2_gram22_run16Rows.map Grid.ofRows
private theorem box35120_2_gram22_run16_eq : (box35120_2_gram22_run8.bind (run row35120Orientation.signs 8 0x92a6a29692659283967395735273526363727632758182717190)) = box35120_2_gram22_run16 := by decide +kernel

private def box35120_2_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram22_run16.bind (run row35120Orientation.signs 5 0x92a6a296926592839673))).map Grid.toRows)
private def box35120_2_gram22_run24 : Option (Grid 11) := box35120_2_gram22_run24Rows.map Grid.ofRows
private theorem box35120_2_gram22_run24_eq : (box35120_2_gram22_run16.bind (run row35120Orientation.signs 5 0x92a6a296926592839673)) = box35120_2_gram22_run24 := by decide +kernel

private theorem box35120_2_gram22_run : box35120_2_gram21_left.bind (run row35120Orientation.signs 29 0x92a6a296926592839673957352735263637276327581827171902130632032106398869596859083957352739173217380738653637260723270) = box35120_2_gram22_run24 :=
  run_from_eq row35120Orientation.signs 8 21 0x92a6a296926592839673957352735263637276327581827171902130632032106398869596859083957352739173217380738653637260723270 box35120_2_gram22_run0_eq (run_from_eq row35120Orientation.signs 8 13 0x92a6a2969265928396739573527352636372763275818271719021306320321063988695968590839573 box35120_2_gram22_run8_eq (run_from_eq row35120Orientation.signs 8 5 0x92a6a29692659283967395735273526363727632758182717190 box35120_2_gram22_run16_eq (box35120_2_gram22_run24_eq)))

def box35120_2_gram22 : Tree 11 := .close 29 0x92a6a296926592839673957352735263637276327581827171902130632032106398869596859083957352739173217380738653637260723270
private theorem box35120_2_gram22_checked : box35120_2_gram22.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram22_run (by decide +kernel)

private def box35120_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram21_right.bind (run row35120Orientation.signs 8 0x706260977632639886537653964063206398607264819471719096406197917386537653648184717190632061979173865360727653637271909670978390838073765363723270))).map Grid.toRows)
private def box35120_2_gram23_run0 : Option (Grid 11) := box35120_2_gram23_run0Rows.map Grid.ofRows
private theorem box35120_2_gram23_run0_eq : (box35120_2_gram21_right.bind (run row35120Orientation.signs 8 0x706260977632639886537653964063206398607264819471719096406197917386537653648184717190632061979173865360727653637271909670978390838073765363723270)) = box35120_2_gram23_run0 := by decide +kernel

private def box35120_2_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram23_run0.bind (run row35120Orientation.signs 8 0x7062609776326398865376539640632063986072648194717190964061979173865376536481847171906320619791738653607276536372))).map Grid.toRows)
private def box35120_2_gram23_run8 : Option (Grid 11) := box35120_2_gram23_run8Rows.map Grid.ofRows
private theorem box35120_2_gram23_run8_eq : (box35120_2_gram23_run0.bind (run row35120Orientation.signs 8 0x7062609776326398865376539640632063986072648194717190964061979173865376536481847171906320619791738653607276536372)) = box35120_2_gram23_run8 := by decide +kernel

private def box35120_2_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram23_run8.bind (run row35120Orientation.signs 8 0x70626097763263988653765396406320639860726481947171909640619791738653765364818471))).map Grid.toRows)
private def box35120_2_gram23_run16 : Option (Grid 11) := box35120_2_gram23_run16Rows.map Grid.ofRows
private theorem box35120_2_gram23_run16_eq : (box35120_2_gram23_run8.bind (run row35120Orientation.signs 8 0x70626097763263988653765396406320639860726481947171909640619791738653765364818471)) = box35120_2_gram23_run16 := by decide +kernel

private def box35120_2_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram23_run16.bind (run row35120Orientation.signs 8 0x706260977632639886537653964063206398607264819471))).map Grid.toRows)
private def box35120_2_gram23_run24 : Option (Grid 11) := box35120_2_gram23_run24Rows.map Grid.ofRows
private theorem box35120_2_gram23_run24_eq : (box35120_2_gram23_run16.bind (run row35120Orientation.signs 8 0x706260977632639886537653964063206398607264819471)) = box35120_2_gram23_run24 := by decide +kernel

private def box35120_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram23_run24.bind (run row35120Orientation.signs 4 0x7062609776326398))).map Grid.toRows)
private def box35120_2_gram23_run32 : Option (Grid 11) := box35120_2_gram23_run32Rows.map Grid.ofRows
private theorem box35120_2_gram23_run32_eq : (box35120_2_gram23_run24.bind (run row35120Orientation.signs 4 0x7062609776326398)) = box35120_2_gram23_run32 := by decide +kernel

private theorem box35120_2_gram23_run : box35120_2_gram21_right.bind (run row35120Orientation.signs 36 0x706260977632639886537653964063206398607264819471719096406197917386537653648184717190632061979173865360727653637271909670978390838073765363723270) = box35120_2_gram23_run32 :=
  run_from_eq row35120Orientation.signs 8 28 0x706260977632639886537653964063206398607264819471719096406197917386537653648184717190632061979173865360727653637271909670978390838073765363723270 box35120_2_gram23_run0_eq (run_from_eq row35120Orientation.signs 8 20 0x7062609776326398865376539640632063986072648194717190964061979173865376536481847171906320619791738653607276536372 box35120_2_gram23_run8_eq (run_from_eq row35120Orientation.signs 8 12 0x70626097763263988653765396406320639860726481947171909640619791738653765364818471 box35120_2_gram23_run16_eq (run_from_eq row35120Orientation.signs 8 4 0x706260977632639886537653964063206398607264819471 box35120_2_gram23_run24_eq (box35120_2_gram23_run32_eq))))

def box35120_2_gram23 : Tree 11 := .close 36 0x706260977632639886537653964063206398607264819471719096406197917386537653648184717190632061979173865360727653637271909670978390838073765363723270
private theorem box35120_2_gram23_checked : box35120_2_gram23.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram23_run (by decide +kernel)

def box35120_2_gram21 : Tree 11 := .split 17 0x76537581719063209173607271909173765371902130632090839173807332707130 3 7 (73243889237746) box35120_2_gram22 box35120_2_gram23
private theorem box35120_2_gram21_checked : box35120_2_gram21.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram21_run box35120_2_gram21_left_eq box35120_2_gram21_right_eq box35120_2_gram22_checked box35120_2_gram23_checked

def box35120_2_gram17 : Tree 11 := .split 1 0x9783 0 7 (169684363381540) box35120_2_gram18 box35120_2_gram21
private theorem box35120_2_gram17_checked : box35120_2_gram17.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram17_run box35120_2_gram17_left_eq box35120_2_gram17_right_eq box35120_2_gram18_checked box35120_2_gram21_checked

def box35120_2_gram15 : Tree 11 := .split 10 0x6072765332706320607273817190327091737190 3 7 (50884318902935) box35120_2_gram16 box35120_2_gram17
private theorem box35120_2_gram15_checked : box35120_2_gram15.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram15_run box35120_2_gram15_left_eq box35120_2_gram15_right_eq box35120_2_gram16_checked box35120_2_gram17_checked

def box35120_2_gram9 : Tree 11 := .split 1 0x7583 0 7 (143861397634743) box35120_2_gram10 box35120_2_gram15
private theorem box35120_2_gram9_checked : box35120_2_gram9.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram9_run box35120_2_gram9_left_eq box35120_2_gram9_right_eq box35120_2_gram10_checked box35120_2_gram15_checked

private theorem box35120_2_gram24_run : box35120_2_gram8_right.bind (run row35120Orientation.signs 0 0x0) = box35120_2_gram8_right :=
  run_from_zero row35120Orientation.signs 0 box35120_2_gram8_right

private def box35120_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram8_right 0 0 0 7 (143861397634743) false).map Grid.toRows)
private def box35120_2_gram24_left : Option (Grid 11) := box35120_2_gram24_leftRows.map Grid.ofRows
private theorem box35120_2_gram24_left_eq : splitChild? row35120Orientation.signs box35120_2_gram8_right 0 0 0 7 (143861397634743) false = box35120_2_gram24_left := by decide +kernel

private def box35120_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram8_right 0 0 0 7 (143861397634743) true).map Grid.toRows)
private def box35120_2_gram24_right : Option (Grid 11) := box35120_2_gram24_rightRows.map Grid.ofRows
private theorem box35120_2_gram24_right_eq : splitChild? row35120Orientation.signs box35120_2_gram8_right 0 0 0 7 (143861397634743) true = box35120_2_gram24_right := by decide +kernel

private def box35120_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram24_left.bind (run row35120Orientation.signs 2 0x92838270))).map Grid.toRows)
private def box35120_2_gram25_run0 : Option (Grid 11) := box35120_2_gram25_run0Rows.map Grid.ofRows
private theorem box35120_2_gram25_run0_eq : (box35120_2_gram24_left.bind (run row35120Orientation.signs 2 0x92838270)) = box35120_2_gram25_run0 := by decide +kernel

private theorem box35120_2_gram25_run : box35120_2_gram24_left.bind (run row35120Orientation.signs 2 0x92838270) = box35120_2_gram25_run0 :=
  box35120_2_gram25_run0_eq

private def box35120_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram25_run0 0 0 3 7 (145555394350447) false).map Grid.toRows)
private def box35120_2_gram25_left : Option (Grid 11) := box35120_2_gram25_leftRows.map Grid.ofRows
private theorem box35120_2_gram25_left_eq : splitChild? row35120Orientation.signs box35120_2_gram25_run0 0 0 3 7 (145555394350447) false = box35120_2_gram25_left := by decide +kernel

private def box35120_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram25_run0 0 0 3 7 (145555394350447) true).map Grid.toRows)
private def box35120_2_gram25_right : Option (Grid 11) := box35120_2_gram25_rightRows.map Grid.ofRows
private theorem box35120_2_gram25_right_eq : splitChild? row35120Orientation.signs box35120_2_gram25_run0 0 0 3 7 (145555394350447) true = box35120_2_gram25_right := by decide +kernel

private def box35120_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram25_left.bind (run row35120Orientation.signs 4 0x9783807384717130))).map Grid.toRows)
private def box35120_2_gram26_run0 : Option (Grid 11) := box35120_2_gram26_run0Rows.map Grid.ofRows
private theorem box35120_2_gram26_run0_eq : (box35120_2_gram25_left.bind (run row35120Orientation.signs 4 0x9783807384717130)) = box35120_2_gram26_run0 := by decide +kernel

private theorem box35120_2_gram26_run : box35120_2_gram25_left.bind (run row35120Orientation.signs 4 0x9783807384717130) = box35120_2_gram26_run0 :=
  box35120_2_gram26_run0_eq

private def box35120_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram26_run0 0 0 0 7 (118038431887946) false).map Grid.toRows)
private def box35120_2_gram26_left : Option (Grid 11) := box35120_2_gram26_leftRows.map Grid.ofRows
private theorem box35120_2_gram26_left_eq : splitChild? row35120Orientation.signs box35120_2_gram26_run0 0 0 0 7 (118038431887946) false = box35120_2_gram26_left := by decide +kernel

private def box35120_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram26_run0 0 0 0 7 (118038431887946) true).map Grid.toRows)
private def box35120_2_gram26_right : Option (Grid 11) := box35120_2_gram26_rightRows.map Grid.ofRows
private theorem box35120_2_gram26_right_eq : splitChild? row35120Orientation.signs box35120_2_gram26_run0 0 0 0 7 (118038431887946) true = box35120_2_gram26_right := by decide +kernel

private def box35120_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram26_left.bind (run row35120Orientation.signs 8 0x1093907292a4a274a7914281827191802180947084708270a19480734072408142809470847082707130))).map Grid.toRows)
private def box35120_2_gram27_run0 : Option (Grid 11) := box35120_2_gram27_run0Rows.map Grid.ofRows
private theorem box35120_2_gram27_run0_eq : (box35120_2_gram26_left.bind (run row35120Orientation.signs 8 0x1093907292a4a274a7914281827191802180947084708270a19480734072408142809470847082707130)) = box35120_2_gram27_run0 := by decide +kernel

private def box35120_2_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram27_run0.bind (run row35120Orientation.signs 8 0x1093907292a4a274a7914281827191802180947084708270a194))).map Grid.toRows)
private def box35120_2_gram27_run8 : Option (Grid 11) := box35120_2_gram27_run8Rows.map Grid.ofRows
private theorem box35120_2_gram27_run8_eq : (box35120_2_gram27_run0.bind (run row35120Orientation.signs 8 0x1093907292a4a274a7914281827191802180947084708270a194)) = box35120_2_gram27_run8 := by decide +kernel

private def box35120_2_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram27_run8.bind (run row35120Orientation.signs 5 0x1093907292a4a274a791))).map Grid.toRows)
private def box35120_2_gram27_run16 : Option (Grid 11) := box35120_2_gram27_run16Rows.map Grid.ofRows
private theorem box35120_2_gram27_run16_eq : (box35120_2_gram27_run8.bind (run row35120Orientation.signs 5 0x1093907292a4a274a791)) = box35120_2_gram27_run16 := by decide +kernel

private theorem box35120_2_gram27_run : box35120_2_gram26_left.bind (run row35120Orientation.signs 21 0x1093907292a4a274a7914281827191802180947084708270a19480734072408142809470847082707130) = box35120_2_gram27_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x1093907292a4a274a7914281827191802180947084708270a19480734072408142809470847082707130 box35120_2_gram27_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x1093907292a4a274a7914281827191802180947084708270a194 box35120_2_gram27_run8_eq (box35120_2_gram27_run16_eq))

def box35120_2_gram27 : Tree 11 := .close 21 0x1093907292a4a274a7914281827191802180947084708270a19480734072408142809470847082707130
private theorem box35120_2_gram27_checked : box35120_2_gram27.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram27_run (by decide +kernel)

private def box35120_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram26_right.bind (run row35120Orientation.signs 2 0x63206072))).map Grid.toRows)
private def box35120_2_gram28_run0 : Option (Grid 11) := box35120_2_gram28_run0Rows.map Grid.ofRows
private theorem box35120_2_gram28_run0_eq : (box35120_2_gram26_right.bind (run row35120Orientation.signs 2 0x63206072)) = box35120_2_gram28_run0 := by decide +kernel

private theorem box35120_2_gram28_run : box35120_2_gram26_right.bind (run row35120Orientation.signs 2 0x63206072) = box35120_2_gram28_run0 :=
  box35120_2_gram28_run0_eq

private def box35120_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram28_run0 0 0 3 7 (120579426961502) false).map Grid.toRows)
private def box35120_2_gram28_left : Option (Grid 11) := box35120_2_gram28_leftRows.map Grid.ofRows
private theorem box35120_2_gram28_left_eq : splitChild? row35120Orientation.signs box35120_2_gram28_run0 0 0 3 7 (120579426961502) false = box35120_2_gram28_left := by decide +kernel

private def box35120_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram28_run0 0 0 3 7 (120579426961502) true).map Grid.toRows)
private def box35120_2_gram28_right : Option (Grid 11) := box35120_2_gram28_rightRows.map Grid.ofRows
private theorem box35120_2_gram28_right_eq : splitChild? row35120Orientation.signs box35120_2_gram28_run0 0 0 3 7 (120579426961502) true = box35120_2_gram28_right := by decide +kernel

private def box35120_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram28_left.bind (run row35120Orientation.signs 8 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130))).map Grid.toRows)
private def box35120_2_gram29_run0 : Option (Grid 11) := box35120_2_gram29_run0Rows.map Grid.ofRows
private theorem box35120_2_gram29_run0_eq : (box35120_2_gram28_left.bind (run row35120Orientation.signs 8 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130)) = box35120_2_gram29_run0 := by decide +kernel

private def box35120_2_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram29_run0.bind (run row35120Orientation.signs 8 0xa976a764647242817690218096707620609797838273))).map Grid.toRows)
private def box35120_2_gram29_run8 : Option (Grid 11) := box35120_2_gram29_run8Rows.map Grid.ofRows
private theorem box35120_2_gram29_run8_eq : (box35120_2_gram29_run0.bind (run row35120Orientation.signs 8 0xa976a764647242817690218096707620609797838273)) = box35120_2_gram29_run8 := by decide +kernel

private def box35120_2_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram29_run8.bind (run row35120Orientation.signs 3 0xa976a7646472))).map Grid.toRows)
private def box35120_2_gram29_run16 : Option (Grid 11) := box35120_2_gram29_run16Rows.map Grid.ofRows
private theorem box35120_2_gram29_run16_eq : (box35120_2_gram29_run8.bind (run row35120Orientation.signs 3 0xa976a7646472)) = box35120_2_gram29_run16 := by decide +kernel

private theorem box35120_2_gram29_run : box35120_2_gram28_left.bind (run row35120Orientation.signs 19 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130) = box35120_2_gram29_run16 :=
  run_from_eq row35120Orientation.signs 8 11 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130 box35120_2_gram29_run0_eq (run_from_eq row35120Orientation.signs 8 3 0xa976a764647242817690218096707620609797838273 box35120_2_gram29_run8_eq (box35120_2_gram29_run16_eq))

def box35120_2_gram29 : Tree 11 := .close 19 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130
private theorem box35120_2_gram29_checked : box35120_2_gram29.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram29_run (by decide +kernel)

private def box35120_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram28_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428182719180967021309783807376537581847132707130))).map Grid.toRows)
private def box35120_2_gram30_run0 : Option (Grid 11) := box35120_2_gram30_run0Rows.map Grid.ofRows
private theorem box35120_2_gram30_run0_eq : (box35120_2_gram28_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428182719180967021309783807376537581847132707130)) = box35120_2_gram30_run0 := by decide +kernel

private def box35120_2_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram30_run0.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827191809670))).map Grid.toRows)
private def box35120_2_gram30_run8 : Option (Grid 11) := box35120_2_gram30_run8Rows.map Grid.ofRows
private theorem box35120_2_gram30_run8_eq : (box35120_2_gram30_run0.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827191809670)) = box35120_2_gram30_run8 := by decide +kernel

private theorem box35120_2_gram30_run : box35120_2_gram28_right.bind (run row35120Orientation.signs 16 0x92a6a2749283a791428182719180967021309783807376537581847132707130) = box35120_2_gram30_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x92a6a2749283a791428182719180967021309783807376537581847132707130 box35120_2_gram30_run0_eq (box35120_2_gram30_run8_eq)

def box35120_2_gram30 : Tree 11 := .close 16 0x92a6a2749283a791428182719180967021309783807376537581847132707130
private theorem box35120_2_gram30_checked : box35120_2_gram30.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram30_run (by decide +kernel)

def box35120_2_gram28 : Tree 11 := .split 2 0x63206072 3 7 (120579426961502) box35120_2_gram29 box35120_2_gram30
private theorem box35120_2_gram28_checked : box35120_2_gram28.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram28_run box35120_2_gram28_left_eq box35120_2_gram28_right_eq box35120_2_gram29_checked box35120_2_gram30_checked

def box35120_2_gram26 : Tree 11 := .split 4 0x9783807384717130 0 7 (118038431887946) box35120_2_gram27 box35120_2_gram28
private theorem box35120_2_gram26_checked : box35120_2_gram26.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram26_run box35120_2_gram26_left_eq box35120_2_gram26_right_eq box35120_2_gram27_checked box35120_2_gram28_checked

private def box35120_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram25_right.bind (run row35120Orientation.signs 8 0x602121803210827121808270978371838073))).map Grid.toRows)
private def box35120_2_gram31_run0 : Option (Grid 11) := box35120_2_gram31_run0Rows.map Grid.ofRows
private theorem box35120_2_gram31_run0_eq : (box35120_2_gram25_right.bind (run row35120Orientation.signs 8 0x602121803210827121808270978371838073)) = box35120_2_gram31_run0 := by decide +kernel

private def box35120_2_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram31_run0.bind (run row35120Orientation.signs 1 0x6021))).map Grid.toRows)
private def box35120_2_gram31_run8 : Option (Grid 11) := box35120_2_gram31_run8Rows.map Grid.ofRows
private theorem box35120_2_gram31_run8_eq : (box35120_2_gram31_run0.bind (run row35120Orientation.signs 1 0x6021)) = box35120_2_gram31_run8 := by decide +kernel

private theorem box35120_2_gram31_run : box35120_2_gram25_right.bind (run row35120Orientation.signs 9 0x602121803210827121808270978371838073) = box35120_2_gram31_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x602121803210827121808270978371838073 box35120_2_gram31_run0_eq (box35120_2_gram31_run8_eq)

private def box35120_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram31_run8 0 0 0 7 (118038431887946) false).map Grid.toRows)
private def box35120_2_gram31_left : Option (Grid 11) := box35120_2_gram31_leftRows.map Grid.ofRows
private theorem box35120_2_gram31_left_eq : splitChild? row35120Orientation.signs box35120_2_gram31_run8 0 0 0 7 (118038431887946) false = box35120_2_gram31_left := by decide +kernel

private def box35120_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram31_run8 0 0 0 7 (118038431887946) true).map Grid.toRows)
private def box35120_2_gram31_right : Option (Grid 11) := box35120_2_gram31_rightRows.map Grid.ofRows
private theorem box35120_2_gram31_right_eq : splitChild? row35120Orientation.signs box35120_2_gram31_run8 0 0 0 7 (118038431887946) true = box35120_2_gram31_right := by decide +kernel

private def box35120_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram31_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428184718271718096703270917071307620))).map Grid.toRows)
private def box35120_2_gram32_run0 : Option (Grid 11) := box35120_2_gram32_run0Rows.map Grid.ofRows
private theorem box35120_2_gram32_run0_eq : (box35120_2_gram31_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428184718271718096703270917071307620)) = box35120_2_gram32_run0 := by decide +kernel

private def box35120_2_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram32_run0.bind (run row35120Orientation.signs 5 0x92a6a2749283a7914281))).map Grid.toRows)
private def box35120_2_gram32_run8 : Option (Grid 11) := box35120_2_gram32_run8Rows.map Grid.ofRows
private theorem box35120_2_gram32_run8_eq : (box35120_2_gram32_run0.bind (run row35120Orientation.signs 5 0x92a6a2749283a7914281)) = box35120_2_gram32_run8 := by decide +kernel

private theorem box35120_2_gram32_run : box35120_2_gram31_left.bind (run row35120Orientation.signs 13 0x92a6a2749283a791428184718271718096703270917071307620) = box35120_2_gram32_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6a2749283a791428184718271718096703270917071307620 box35120_2_gram32_run0_eq (box35120_2_gram32_run8_eq)

def box35120_2_gram32 : Tree 11 := .close 13 0x92a6a2749283a791428184718271718096703270917071307620
private theorem box35120_2_gram32_checked : box35120_2_gram32.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram32_run (by decide +kernel)

private def box35120_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram31_right.bind (run row35120Orientation.signs 8 0x90a4a062a2816097a896907682718621762196707620612060976072947071307620))).map Grid.toRows)
private def box35120_2_gram33_run0 : Option (Grid 11) := box35120_2_gram33_run0Rows.map Grid.ofRows
private theorem box35120_2_gram33_run0_eq : (box35120_2_gram31_right.bind (run row35120Orientation.signs 8 0x90a4a062a2816097a896907682718621762196707620612060976072947071307620)) = box35120_2_gram33_run0 := by decide +kernel

private def box35120_2_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram33_run0.bind (run row35120Orientation.signs 8 0x90a4a062a2816097a8969076827186217621))).map Grid.toRows)
private def box35120_2_gram33_run8 : Option (Grid 11) := box35120_2_gram33_run8Rows.map Grid.ofRows
private theorem box35120_2_gram33_run8_eq : (box35120_2_gram33_run0.bind (run row35120Orientation.signs 8 0x90a4a062a2816097a8969076827186217621)) = box35120_2_gram33_run8 := by decide +kernel

private def box35120_2_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram33_run8.bind (run row35120Orientation.signs 1 0x90a4))).map Grid.toRows)
private def box35120_2_gram33_run16 : Option (Grid 11) := box35120_2_gram33_run16Rows.map Grid.ofRows
private theorem box35120_2_gram33_run16_eq : (box35120_2_gram33_run8.bind (run row35120Orientation.signs 1 0x90a4)) = box35120_2_gram33_run16 := by decide +kernel

private theorem box35120_2_gram33_run : box35120_2_gram31_right.bind (run row35120Orientation.signs 17 0x90a4a062a2816097a896907682718621762196707620612060976072947071307620) = box35120_2_gram33_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x90a4a062a2816097a896907682718621762196707620612060976072947071307620 box35120_2_gram33_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x90a4a062a2816097a8969076827186217621 box35120_2_gram33_run8_eq (box35120_2_gram33_run16_eq))

def box35120_2_gram33 : Tree 11 := .close 17 0x90a4a062a2816097a896907682718621762196707620612060976072947071307620
private theorem box35120_2_gram33_checked : box35120_2_gram33.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram33_run (by decide +kernel)

def box35120_2_gram31 : Tree 11 := .split 9 0x602121803210827121808270978371838073 0 7 (118038431887946) box35120_2_gram32 box35120_2_gram33
private theorem box35120_2_gram31_checked : box35120_2_gram31.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram31_run box35120_2_gram31_left_eq box35120_2_gram31_right_eq box35120_2_gram32_checked box35120_2_gram33_checked

def box35120_2_gram25 : Tree 11 := .split 2 0x92838270 3 7 (145555394350447) box35120_2_gram26 box35120_2_gram31
private theorem box35120_2_gram25_checked : box35120_2_gram25.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram25_run box35120_2_gram25_left_eq box35120_2_gram25_right_eq box35120_2_gram26_checked box35120_2_gram31_checked

private theorem box35120_2_gram34_run : box35120_2_gram24_right.bind (run row35120Orientation.signs 0 0x0) = box35120_2_gram24_right :=
  run_from_zero row35120Orientation.signs 0 box35120_2_gram24_right

private def box35120_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram24_right 0 0 3 7 (145555394350447) false).map Grid.toRows)
private def box35120_2_gram34_left : Option (Grid 11) := box35120_2_gram34_leftRows.map Grid.ofRows
private theorem box35120_2_gram34_left_eq : splitChild? row35120Orientation.signs box35120_2_gram24_right 0 0 3 7 (145555394350447) false = box35120_2_gram34_left := by decide +kernel

private def box35120_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram24_right 0 0 3 7 (145555394350447) true).map Grid.toRows)
private def box35120_2_gram34_right : Option (Grid 11) := box35120_2_gram34_rightRows.map Grid.ofRows
private theorem box35120_2_gram34_right_eq : splitChild? row35120Orientation.signs box35120_2_gram24_right 0 0 3 7 (145555394350447) true = box35120_2_gram34_right := by decide +kernel

private theorem box35120_2_gram35_run : box35120_2_gram34_left.bind (run row35120Orientation.signs 0 0x0) = box35120_2_gram34_left :=
  run_from_zero row35120Orientation.signs 0 box35120_2_gram34_left

private def box35120_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram34_left 0 0 0 7 (169684363381540) false).map Grid.toRows)
private def box35120_2_gram35_left : Option (Grid 11) := box35120_2_gram35_leftRows.map Grid.ofRows
private theorem box35120_2_gram35_left_eq : splitChild? row35120Orientation.signs box35120_2_gram34_left 0 0 0 7 (169684363381540) false = box35120_2_gram35_left := by decide +kernel

private def box35120_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram34_left 0 0 0 7 (169684363381540) true).map Grid.toRows)
private def box35120_2_gram35_right : Option (Grid 11) := box35120_2_gram35_rightRows.map Grid.ofRows
private theorem box35120_2_gram35_right_eq : splitChild? row35120Orientation.signs box35120_2_gram34_left 0 0 0 7 (169684363381540) true = box35120_2_gram35_right := by decide +kernel

private def box35120_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram35_left.bind (run row35120Orientation.signs 8 0x60727653213063206072758132707130))).map Grid.toRows)
private def box35120_2_gram36_run0 : Option (Grid 11) := box35120_2_gram36_run0Rows.map Grid.ofRows
private theorem box35120_2_gram36_run0_eq : (box35120_2_gram35_left.bind (run row35120Orientation.signs 8 0x60727653213063206072758132707130)) = box35120_2_gram36_run0 := by decide +kernel

private theorem box35120_2_gram36_run : box35120_2_gram35_left.bind (run row35120Orientation.signs 8 0x60727653213063206072758132707130) = box35120_2_gram36_run0 :=
  box35120_2_gram36_run0_eq

private def box35120_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram36_run0 0 0 3 7 (120579426961502) false).map Grid.toRows)
private def box35120_2_gram36_left : Option (Grid 11) := box35120_2_gram36_leftRows.map Grid.ofRows
private theorem box35120_2_gram36_left_eq : splitChild? row35120Orientation.signs box35120_2_gram36_run0 0 0 3 7 (120579426961502) false = box35120_2_gram36_left := by decide +kernel

private def box35120_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram36_run0 0 0 3 7 (120579426961502) true).map Grid.toRows)
private def box35120_2_gram36_right : Option (Grid 11) := box35120_2_gram36_rightRows.map Grid.ofRows
private theorem box35120_2_gram36_right_eq : splitChild? row35120Orientation.signs box35120_2_gram36_run0 0 0 3 7 (120579426961502) true = box35120_2_gram36_right := by decide +kernel

private def box35120_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram36_left.bind (run row35120Orientation.signs 8 0x9076607276907620609776536370978390838073765375817130))).map Grid.toRows)
private def box35120_2_gram37_run0 : Option (Grid 11) := box35120_2_gram37_run0Rows.map Grid.ofRows
private theorem box35120_2_gram37_run0_eq : (box35120_2_gram36_left.bind (run row35120Orientation.signs 8 0x9076607276907620609776536370978390838073765375817130)) = box35120_2_gram37_run0 := by decide +kernel

private def box35120_2_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram37_run0.bind (run row35120Orientation.signs 5 0x90766072769076206097))).map Grid.toRows)
private def box35120_2_gram37_run8 : Option (Grid 11) := box35120_2_gram37_run8Rows.map Grid.ofRows
private theorem box35120_2_gram37_run8_eq : (box35120_2_gram37_run0.bind (run row35120Orientation.signs 5 0x90766072769076206097)) = box35120_2_gram37_run8 := by decide +kernel

private theorem box35120_2_gram37_run : box35120_2_gram36_left.bind (run row35120Orientation.signs 13 0x9076607276907620609776536370978390838073765375817130) = box35120_2_gram37_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x9076607276907620609776536370978390838073765375817130 box35120_2_gram37_run0_eq (box35120_2_gram37_run8_eq)

def box35120_2_gram37 : Tree 11 := .close 13 0x9076607276907620609776536370978390838073765375817130
private theorem box35120_2_gram37_checked : box35120_2_gram37.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram37_run (by decide +kernel)

private def box35120_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram36_right.bind (run row35120Orientation.signs 8 0x7093907660727621612060722180978380737653827171306320))).map Grid.toRows)
private def box35120_2_gram38_run0 : Option (Grid 11) := box35120_2_gram38_run0Rows.map Grid.ofRows
private theorem box35120_2_gram38_run0_eq : (box35120_2_gram36_right.bind (run row35120Orientation.signs 8 0x7093907660727621612060722180978380737653827171306320)) = box35120_2_gram38_run0 := by decide +kernel

private def box35120_2_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram38_run0.bind (run row35120Orientation.signs 5 0x70939076607276216120))).map Grid.toRows)
private def box35120_2_gram38_run8 : Option (Grid 11) := box35120_2_gram38_run8Rows.map Grid.ofRows
private theorem box35120_2_gram38_run8_eq : (box35120_2_gram38_run0.bind (run row35120Orientation.signs 5 0x70939076607276216120)) = box35120_2_gram38_run8 := by decide +kernel

private theorem box35120_2_gram38_run : box35120_2_gram36_right.bind (run row35120Orientation.signs 13 0x7093907660727621612060722180978380737653827171306320) = box35120_2_gram38_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x7093907660727621612060722180978380737653827171306320 box35120_2_gram38_run0_eq (box35120_2_gram38_run8_eq)

def box35120_2_gram38 : Tree 11 := .close 13 0x7093907660727621612060722180978380737653827171306320
private theorem box35120_2_gram38_checked : box35120_2_gram38.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram38_run (by decide +kernel)

def box35120_2_gram36 : Tree 11 := .split 8 0x60727653213063206072758132707130 3 7 (120579426961502) box35120_2_gram37 box35120_2_gram38
private theorem box35120_2_gram36_checked : box35120_2_gram36.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram36_run box35120_2_gram36_left_eq box35120_2_gram36_right_eq box35120_2_gram37_checked box35120_2_gram38_checked

private theorem box35120_2_gram39_run : box35120_2_gram35_right.bind (run row35120Orientation.signs 0 0x0) = box35120_2_gram35_right :=
  run_from_zero row35120Orientation.signs 0 box35120_2_gram35_right

private def box35120_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram35_right 0 0 3 7 (120579426961502) false).map Grid.toRows)
private def box35120_2_gram39_left : Option (Grid 11) := box35120_2_gram39_leftRows.map Grid.ofRows
private theorem box35120_2_gram39_left_eq : splitChild? row35120Orientation.signs box35120_2_gram35_right 0 0 3 7 (120579426961502) false = box35120_2_gram39_left := by decide +kernel

private def box35120_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram35_right 0 0 3 7 (120579426961502) true).map Grid.toRows)
private def box35120_2_gram39_right : Option (Grid 11) := box35120_2_gram39_rightRows.map Grid.ofRows
private theorem box35120_2_gram39_right_eq : splitChild? row35120Orientation.signs box35120_2_gram35_right 0 0 3 7 (120579426961502) true = box35120_2_gram39_right := by decide +kernel

private def box35120_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram39_left.bind (run row35120Orientation.signs 8 0x765363206072765363206072765363209783758132707130))).map Grid.toRows)
private def box35120_2_gram40_run0 : Option (Grid 11) := box35120_2_gram40_run0Rows.map Grid.ofRows
private theorem box35120_2_gram40_run0_eq : (box35120_2_gram39_left.bind (run row35120Orientation.signs 8 0x765363206072765363206072765363209783758132707130)) = box35120_2_gram40_run0 := by decide +kernel

private def box35120_2_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram40_run0.bind (run row35120Orientation.signs 4 0x7653632060727653))).map Grid.toRows)
private def box35120_2_gram40_run8 : Option (Grid 11) := box35120_2_gram40_run8Rows.map Grid.ofRows
private theorem box35120_2_gram40_run8_eq : (box35120_2_gram40_run0.bind (run row35120Orientation.signs 4 0x7653632060727653)) = box35120_2_gram40_run8 := by decide +kernel

private theorem box35120_2_gram40_run : box35120_2_gram39_left.bind (run row35120Orientation.signs 12 0x765363206072765363206072765363209783758132707130) = box35120_2_gram40_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x765363206072765363206072765363209783758132707130 box35120_2_gram40_run0_eq (box35120_2_gram40_run8_eq)

private def box35120_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram40_run8 0 0 0 7 (182595846254938) false).map Grid.toRows)
private def box35120_2_gram40_left : Option (Grid 11) := box35120_2_gram40_leftRows.map Grid.ofRows
private theorem box35120_2_gram40_left_eq : splitChild? row35120Orientation.signs box35120_2_gram40_run8 0 0 0 7 (182595846254938) false = box35120_2_gram40_left := by decide +kernel

private def box35120_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram40_run8 0 0 0 7 (182595846254938) true).map Grid.toRows)
private def box35120_2_gram40_right : Option (Grid 11) := box35120_2_gram40_rightRows.map Grid.ofRows
private theorem box35120_2_gram40_right_eq : splitChild? row35120Orientation.signs box35120_2_gram40_run8 0 0 0 7 (182595846254938) true = box35120_2_gram40_right := by decide +kernel

private def box35120_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram40_left.bind (run row35120Orientation.signs 8 0x92a6a253a59652639670639892838653765360729670632090839573827352738073765363726072758132707130))).map Grid.toRows)
private def box35120_2_gram41_run0 : Option (Grid 11) := box35120_2_gram41_run0Rows.map Grid.ofRows
private theorem box35120_2_gram41_run0_eq : (box35120_2_gram40_left.bind (run row35120Orientation.signs 8 0x92a6a253a59652639670639892838653765360729670632090839573827352738073765363726072758132707130)) = box35120_2_gram41_run0 := by decide +kernel

private def box35120_2_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram41_run0.bind (run row35120Orientation.signs 8 0x92a6a253a596526396706398928386537653607296706320908395738273))).map Grid.toRows)
private def box35120_2_gram41_run8 : Option (Grid 11) := box35120_2_gram41_run8Rows.map Grid.ofRows
private theorem box35120_2_gram41_run8_eq : (box35120_2_gram41_run0.bind (run row35120Orientation.signs 8 0x92a6a253a596526396706398928386537653607296706320908395738273)) = box35120_2_gram41_run8 := by decide +kernel

private def box35120_2_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram41_run8.bind (run row35120Orientation.signs 7 0x92a6a253a5965263967063989283))).map Grid.toRows)
private def box35120_2_gram41_run16 : Option (Grid 11) := box35120_2_gram41_run16Rows.map Grid.ofRows
private theorem box35120_2_gram41_run16_eq : (box35120_2_gram41_run8.bind (run row35120Orientation.signs 7 0x92a6a253a5965263967063989283)) = box35120_2_gram41_run16 := by decide +kernel

private theorem box35120_2_gram41_run : box35120_2_gram40_left.bind (run row35120Orientation.signs 23 0x92a6a253a59652639670639892838653765360729670632090839573827352738073765363726072758132707130) = box35120_2_gram41_run16 :=
  run_from_eq row35120Orientation.signs 8 15 0x92a6a253a59652639670639892838653765360729670632090839573827352738073765363726072758132707130 box35120_2_gram41_run0_eq (run_from_eq row35120Orientation.signs 8 7 0x92a6a253a596526396706398928386537653607296706320908395738273 box35120_2_gram41_run8_eq (box35120_2_gram41_run16_eq))

def box35120_2_gram41 : Tree 11 := .close 23 0x92a6a253a59652639670639892838653765360729670632090839573827352738073765363726072758132707130
private theorem box35120_2_gram41_checked : box35120_2_gram41.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram41_run (by decide +kernel)

private def box35120_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram40_right.bind (run row35120Orientation.signs 8 0x92a6a253a59652639640639860729640648592838653765360729471827121306320408752839083957391738073765363726072758154818471967032707130))).map Grid.toRows)
private def box35120_2_gram42_run0 : Option (Grid 11) := box35120_2_gram42_run0Rows.map Grid.ofRows
private theorem box35120_2_gram42_run0_eq : (box35120_2_gram40_right.bind (run row35120Orientation.signs 8 0x92a6a253a59652639640639860729640648592838653765360729471827121306320408752839083957391738073765363726072758154818471967032707130)) = box35120_2_gram42_run0 := by decide +kernel

private def box35120_2_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram42_run0.bind (run row35120Orientation.signs 8 0x92a6a253a596526396406398607296406485928386537653607294718271213063204087528390839573917380737653))).map Grid.toRows)
private def box35120_2_gram42_run8 : Option (Grid 11) := box35120_2_gram42_run8Rows.map Grid.ofRows
private theorem box35120_2_gram42_run8_eq : (box35120_2_gram42_run0.bind (run row35120Orientation.signs 8 0x92a6a253a596526396406398607296406485928386537653607294718271213063204087528390839573917380737653)) = box35120_2_gram42_run8 := by decide +kernel

private def box35120_2_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram42_run8.bind (run row35120Orientation.signs 8 0x92a6a253a5965263964063986072964064859283865376536072947182712130))).map Grid.toRows)
private def box35120_2_gram42_run16 : Option (Grid 11) := box35120_2_gram42_run16Rows.map Grid.ofRows
private theorem box35120_2_gram42_run16_eq : (box35120_2_gram42_run8.bind (run row35120Orientation.signs 8 0x92a6a253a5965263964063986072964064859283865376536072947182712130)) = box35120_2_gram42_run16 := by decide +kernel

private def box35120_2_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram42_run16.bind (run row35120Orientation.signs 8 0x92a6a253a59652639640639860729640))).map Grid.toRows)
private def box35120_2_gram42_run24 : Option (Grid 11) := box35120_2_gram42_run24Rows.map Grid.ofRows
private theorem box35120_2_gram42_run24_eq : (box35120_2_gram42_run16.bind (run row35120Orientation.signs 8 0x92a6a253a59652639640639860729640)) = box35120_2_gram42_run24 := by decide +kernel

private theorem box35120_2_gram42_run : box35120_2_gram40_right.bind (run row35120Orientation.signs 32 0x92a6a253a59652639640639860729640648592838653765360729471827121306320408752839083957391738073765363726072758154818471967032707130) = box35120_2_gram42_run24 :=
  run_from_eq row35120Orientation.signs 8 24 0x92a6a253a59652639640639860729640648592838653765360729471827121306320408752839083957391738073765363726072758154818471967032707130 box35120_2_gram42_run0_eq (run_from_eq row35120Orientation.signs 8 16 0x92a6a253a596526396406398607296406485928386537653607294718271213063204087528390839573917380737653 box35120_2_gram42_run8_eq (run_from_eq row35120Orientation.signs 8 8 0x92a6a253a5965263964063986072964064859283865376536072947182712130 box35120_2_gram42_run16_eq (box35120_2_gram42_run24_eq)))

def box35120_2_gram42 : Tree 11 := .close 32 0x92a6a253a59652639640639860729640648592838653765360729471827121306320408752839083957391738073765363726072758154818471967032707130
private theorem box35120_2_gram42_checked : box35120_2_gram42.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram42_run (by decide +kernel)

def box35120_2_gram40 : Tree 11 := .split 12 0x765363206072765363206072765363209783758132707130 0 7 (182595846254938) box35120_2_gram41 box35120_2_gram42
private theorem box35120_2_gram40_checked : box35120_2_gram40.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram40_run box35120_2_gram40_left_eq box35120_2_gram40_right_eq box35120_2_gram41_checked box35120_2_gram42_checked

private def box35120_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram39_right.bind (run row35120Orientation.signs 8 0x6072765321306320978380736072758132707130))).map Grid.toRows)
private def box35120_2_gram43_run0 : Option (Grid 11) := box35120_2_gram43_run0Rows.map Grid.ofRows
private theorem box35120_2_gram43_run0_eq : (box35120_2_gram39_right.bind (run row35120Orientation.signs 8 0x6072765321306320978380736072758132707130)) = box35120_2_gram43_run0 := by decide +kernel

private def box35120_2_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram43_run0.bind (run row35120Orientation.signs 2 0x60727653))).map Grid.toRows)
private def box35120_2_gram43_run8 : Option (Grid 11) := box35120_2_gram43_run8Rows.map Grid.ofRows
private theorem box35120_2_gram43_run8_eq : (box35120_2_gram43_run0.bind (run row35120Orientation.signs 2 0x60727653)) = box35120_2_gram43_run8 := by decide +kernel

private theorem box35120_2_gram43_run : box35120_2_gram39_right.bind (run row35120Orientation.signs 10 0x6072765321306320978380736072758132707130) = box35120_2_gram43_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x6072765321306320978380736072758132707130 box35120_2_gram43_run0_eq (box35120_2_gram43_run8_eq)

private def box35120_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram43_run8 0 0 0 7 (182595846254938) false).map Grid.toRows)
private def box35120_2_gram43_left : Option (Grid 11) := box35120_2_gram43_leftRows.map Grid.ofRows
private theorem box35120_2_gram43_left_eq : splitChild? row35120Orientation.signs box35120_2_gram43_run8 0 0 0 7 (182595846254938) false = box35120_2_gram43_left := by decide +kernel

private def box35120_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram43_run8 0 0 0 7 (182595846254938) true).map Grid.toRows)
private def box35120_2_gram43_right : Option (Grid 11) := box35120_2_gram43_rightRows.map Grid.ofRows
private theorem box35120_2_gram43_right_eq : splitChild? row35120Orientation.signs box35120_2_gram43_run8 0 0 0 7 (182595846254938) true = box35120_2_gram43_right := by decide +kernel

private def box35120_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram43_left.bind (run row35120Orientation.signs 8 0x9863867263727690967063106197609760727621612076826072827186216120765360728132827121806320908380737653607275818271327071306320))).map Grid.toRows)
private def box35120_2_gram44_run0 : Option (Grid 11) := box35120_2_gram44_run0Rows.map Grid.ofRows
private theorem box35120_2_gram44_run0_eq : (box35120_2_gram43_left.bind (run row35120Orientation.signs 8 0x9863867263727690967063106197609760727621612076826072827186216120765360728132827121806320908380737653607275818271327071306320)) = box35120_2_gram44_run0 := by decide +kernel

private def box35120_2_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram44_run0.bind (run row35120Orientation.signs 8 0x98638672637276909670631061976097607276216120768260728271862161207653607281328271218063209083))).map Grid.toRows)
private def box35120_2_gram44_run8 : Option (Grid 11) := box35120_2_gram44_run8Rows.map Grid.ofRows
private theorem box35120_2_gram44_run8_eq : (box35120_2_gram44_run0.bind (run row35120Orientation.signs 8 0x98638672637276909670631061976097607276216120768260728271862161207653607281328271218063209083)) = box35120_2_gram44_run8 := by decide +kernel

private def box35120_2_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram44_run8.bind (run row35120Orientation.signs 8 0x986386726372769096706310619760976072762161207682607282718621))).map Grid.toRows)
private def box35120_2_gram44_run16 : Option (Grid 11) := box35120_2_gram44_run16Rows.map Grid.ofRows
private theorem box35120_2_gram44_run16_eq : (box35120_2_gram44_run8.bind (run row35120Orientation.signs 8 0x986386726372769096706310619760976072762161207682607282718621)) = box35120_2_gram44_run16 := by decide +kernel

private def box35120_2_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram44_run16.bind (run row35120Orientation.signs 7 0x9863867263727690967063106197))).map Grid.toRows)
private def box35120_2_gram44_run24 : Option (Grid 11) := box35120_2_gram44_run24Rows.map Grid.ofRows
private theorem box35120_2_gram44_run24_eq : (box35120_2_gram44_run16.bind (run row35120Orientation.signs 7 0x9863867263727690967063106197)) = box35120_2_gram44_run24 := by decide +kernel

private theorem box35120_2_gram44_run : box35120_2_gram43_left.bind (run row35120Orientation.signs 31 0x9863867263727690967063106197609760727621612076826072827186216120765360728132827121806320908380737653607275818271327071306320) = box35120_2_gram44_run24 :=
  run_from_eq row35120Orientation.signs 8 23 0x9863867263727690967063106197609760727621612076826072827186216120765360728132827121806320908380737653607275818271327071306320 box35120_2_gram44_run0_eq (run_from_eq row35120Orientation.signs 8 15 0x98638672637276909670631061976097607276216120768260728271862161207653607281328271218063209083 box35120_2_gram44_run8_eq (run_from_eq row35120Orientation.signs 8 7 0x986386726372769096706310619760976072762161207682607282718621 box35120_2_gram44_run16_eq (box35120_2_gram44_run24_eq)))

def box35120_2_gram44 : Tree 11 := .close 31 0x9863867263727690967063106197609760727621612076826072827186216120765360728132827121806320908380737653607275818271327071306320
private theorem box35120_2_gram44_checked : box35120_2_gram44.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram44_run (by decide +kernel)

private def box35120_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram43_right.bind (run row35120Orientation.signs 6 0x967090837653807132706320))).map Grid.toRows)
private def box35120_2_gram45_run0 : Option (Grid 11) := box35120_2_gram45_run0Rows.map Grid.ofRows
private theorem box35120_2_gram45_run0_eq : (box35120_2_gram43_right.bind (run row35120Orientation.signs 6 0x967090837653807132706320)) = box35120_2_gram45_run0 := by decide +kernel

private theorem box35120_2_gram45_run : box35120_2_gram43_right.bind (run row35120Orientation.signs 6 0x967090837653807132706320) = box35120_2_gram45_run0 :=
  box35120_2_gram45_run0_eq

private def box35120_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram45_run0 0 0 3 7 (133067410655974) false).map Grid.toRows)
private def box35120_2_gram45_left : Option (Grid 11) := box35120_2_gram45_leftRows.map Grid.ofRows
private theorem box35120_2_gram45_left_eq : splitChild? row35120Orientation.signs box35120_2_gram45_run0 0 0 3 7 (133067410655974) false = box35120_2_gram45_left := by decide +kernel

private def box35120_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram45_run0 0 0 3 7 (133067410655974) true).map Grid.toRows)
private def box35120_2_gram45_right : Option (Grid 11) := box35120_2_gram45_rightRows.map Grid.ofRows
private theorem box35120_2_gram45_right_eq : splitChild? row35120Orientation.signs box35120_2_gram45_run0 0 0 3 7 (133067410655974) true = box35120_2_gram45_right := by decide +kernel

private def box35120_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram45_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428184718271918021809173807332707130))).map Grid.toRows)
private def box35120_2_gram46_run0 : Option (Grid 11) := box35120_2_gram46_run0Rows.map Grid.ofRows
private theorem box35120_2_gram46_run0_eq : (box35120_2_gram45_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428184718271918021809173807332707130)) = box35120_2_gram46_run0 := by decide +kernel

private def box35120_2_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram46_run0.bind (run row35120Orientation.signs 5 0x92a6a2749283a7914281))).map Grid.toRows)
private def box35120_2_gram46_run8 : Option (Grid 11) := box35120_2_gram46_run8Rows.map Grid.ofRows
private theorem box35120_2_gram46_run8_eq : (box35120_2_gram46_run0.bind (run row35120Orientation.signs 5 0x92a6a2749283a7914281)) = box35120_2_gram46_run8 := by decide +kernel

private theorem box35120_2_gram46_run : box35120_2_gram45_left.bind (run row35120Orientation.signs 13 0x92a6a2749283a791428184718271918021809173807332707130) = box35120_2_gram46_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6a2749283a791428184718271918021809173807332707130 box35120_2_gram46_run0_eq (box35120_2_gram46_run8_eq)

def box35120_2_gram46 : Tree 11 := .close 13 0x92a6a2749283a791428184718271918021809173807332707130
private theorem box35120_2_gram46_checked : box35120_2_gram46.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram46_run (by decide +kernel)

private def box35120_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram45_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a79142818471827121809173807382717130))).map Grid.toRows)
private def box35120_2_gram47_run0 : Option (Grid 11) := box35120_2_gram47_run0Rows.map Grid.ofRows
private theorem box35120_2_gram47_run0_eq : (box35120_2_gram45_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a79142818471827121809173807382717130)) = box35120_2_gram47_run0 := by decide +kernel

private def box35120_2_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram47_run0.bind (run row35120Orientation.signs 4 0x92a6a2749283a791))).map Grid.toRows)
private def box35120_2_gram47_run8 : Option (Grid 11) := box35120_2_gram47_run8Rows.map Grid.ofRows
private theorem box35120_2_gram47_run8_eq : (box35120_2_gram47_run0.bind (run row35120Orientation.signs 4 0x92a6a2749283a791)) = box35120_2_gram47_run8 := by decide +kernel

private theorem box35120_2_gram47_run : box35120_2_gram45_right.bind (run row35120Orientation.signs 12 0x92a6a2749283a79142818471827121809173807382717130) = box35120_2_gram47_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x92a6a2749283a79142818471827121809173807382717130 box35120_2_gram47_run0_eq (box35120_2_gram47_run8_eq)

def box35120_2_gram47 : Tree 11 := .close 12 0x92a6a2749283a79142818471827121809173807382717130
private theorem box35120_2_gram47_checked : box35120_2_gram47.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram47_run (by decide +kernel)

def box35120_2_gram45 : Tree 11 := .split 6 0x967090837653807132706320 3 7 (133067410655974) box35120_2_gram46 box35120_2_gram47
private theorem box35120_2_gram45_checked : box35120_2_gram45.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram45_run box35120_2_gram45_left_eq box35120_2_gram45_right_eq box35120_2_gram46_checked box35120_2_gram47_checked

def box35120_2_gram43 : Tree 11 := .split 10 0x6072765321306320978380736072758132707130 0 7 (182595846254938) box35120_2_gram44 box35120_2_gram45
private theorem box35120_2_gram43_checked : box35120_2_gram43.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram43_run box35120_2_gram43_left_eq box35120_2_gram43_right_eq box35120_2_gram44_checked box35120_2_gram45_checked

def box35120_2_gram39 : Tree 11 := .split 0 0x0 3 7 (120579426961502) box35120_2_gram40 box35120_2_gram43
private theorem box35120_2_gram39_checked : box35120_2_gram39.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram39_run box35120_2_gram39_left_eq box35120_2_gram39_right_eq box35120_2_gram40_checked box35120_2_gram43_checked

def box35120_2_gram35 : Tree 11 := .split 0 0x0 0 7 (169684363381540) box35120_2_gram36 box35120_2_gram39
private theorem box35120_2_gram35_checked : box35120_2_gram35.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram35_run box35120_2_gram35_left_eq box35120_2_gram35_right_eq box35120_2_gram36_checked box35120_2_gram39_checked

private def box35120_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram34_right.bind (run row35120Orientation.signs 1 0x3287))).map Grid.toRows)
private def box35120_2_gram48_run0 : Option (Grid 11) := box35120_2_gram48_run0Rows.map Grid.ofRows
private theorem box35120_2_gram48_run0_eq : (box35120_2_gram34_right.bind (run row35120Orientation.signs 1 0x3287)) = box35120_2_gram48_run0 := by decide +kernel

private theorem box35120_2_gram48_run : box35120_2_gram34_right.bind (run row35120Orientation.signs 1 0x3287) = box35120_2_gram48_run0 :=
  box35120_2_gram48_run0_eq

private def box35120_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram48_run0 0 0 0 7 (169684363381540) false).map Grid.toRows)
private def box35120_2_gram48_left : Option (Grid 11) := box35120_2_gram48_leftRows.map Grid.ofRows
private theorem box35120_2_gram48_left_eq : splitChild? row35120Orientation.signs box35120_2_gram48_run0 0 0 0 7 (169684363381540) false = box35120_2_gram48_left := by decide +kernel

private def box35120_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram48_run0 0 0 0 7 (169684363381540) true).map Grid.toRows)
private def box35120_2_gram48_right : Option (Grid 11) := box35120_2_gram48_rightRows.map Grid.ofRows
private theorem box35120_2_gram48_right_eq : splitChild? row35120Orientation.signs box35120_2_gram48_run0 0 0 0 7 (169684363381540) true = box35120_2_gram48_right := by decide +kernel

private def box35120_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram48_left.bind (run row35120Orientation.signs 8 0x60727681862160216120607276818621612060725281827121808271213080737130))).map Grid.toRows)
private def box35120_2_gram49_run0 : Option (Grid 11) := box35120_2_gram49_run0Rows.map Grid.ofRows
private theorem box35120_2_gram49_run0_eq : (box35120_2_gram48_left.bind (run row35120Orientation.signs 8 0x60727681862160216120607276818621612060725281827121808271213080737130)) = box35120_2_gram49_run0 := by decide +kernel

private def box35120_2_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram49_run0.bind (run row35120Orientation.signs 8 0x607276818621602161206072768186216120))).map Grid.toRows)
private def box35120_2_gram49_run8 : Option (Grid 11) := box35120_2_gram49_run8Rows.map Grid.ofRows
private theorem box35120_2_gram49_run8_eq : (box35120_2_gram49_run0.bind (run row35120Orientation.signs 8 0x607276818621602161206072768186216120)) = box35120_2_gram49_run8 := by decide +kernel

private def box35120_2_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram49_run8.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_2_gram49_run16 : Option (Grid 11) := box35120_2_gram49_run16Rows.map Grid.ofRows
private theorem box35120_2_gram49_run16_eq : (box35120_2_gram49_run8.bind (run row35120Orientation.signs 1 0x6072)) = box35120_2_gram49_run16 := by decide +kernel

private theorem box35120_2_gram49_run : box35120_2_gram48_left.bind (run row35120Orientation.signs 17 0x60727681862160216120607276818621612060725281827121808271213080737130) = box35120_2_gram49_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x60727681862160216120607276818621612060725281827121808271213080737130 box35120_2_gram49_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x607276818621602161206072768186216120 box35120_2_gram49_run8_eq (box35120_2_gram49_run16_eq))

private def box35120_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram49_run16 0 0 3 7 (170531361739392) false).map Grid.toRows)
private def box35120_2_gram49_left : Option (Grid 11) := box35120_2_gram49_leftRows.map Grid.ofRows
private theorem box35120_2_gram49_left_eq : splitChild? row35120Orientation.signs box35120_2_gram49_run16 0 0 3 7 (170531361739392) false = box35120_2_gram49_left := by decide +kernel

private def box35120_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram49_run16 0 0 3 7 (170531361739392) true).map Grid.toRows)
private def box35120_2_gram49_right : Option (Grid 11) := box35120_2_gram49_rightRows.map Grid.ofRows
private theorem box35120_2_gram49_right_eq : splitChild? row35120Orientation.signs box35120_2_gram49_run16 0 0 3 7 (170531361739392) true = box35120_2_gram49_right := by decide +kernel

private def box35120_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram49_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a79142819180218096709783807384713270))).map Grid.toRows)
private def box35120_2_gram50_run0 : Option (Grid 11) := box35120_2_gram50_run0Rows.map Grid.ofRows
private theorem box35120_2_gram50_run0_eq : (box35120_2_gram49_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a79142819180218096709783807384713270)) = box35120_2_gram50_run0 := by decide +kernel

private def box35120_2_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram50_run0.bind (run row35120Orientation.signs 4 0x92a6a2749283a791))).map Grid.toRows)
private def box35120_2_gram50_run8 : Option (Grid 11) := box35120_2_gram50_run8Rows.map Grid.ofRows
private theorem box35120_2_gram50_run8_eq : (box35120_2_gram50_run0.bind (run row35120Orientation.signs 4 0x92a6a2749283a791)) = box35120_2_gram50_run8 := by decide +kernel

private theorem box35120_2_gram50_run : box35120_2_gram49_left.bind (run row35120Orientation.signs 12 0x92a6a2749283a79142819180218096709783807384713270) = box35120_2_gram50_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x92a6a2749283a79142819180218096709783807384713270 box35120_2_gram50_run0_eq (box35120_2_gram50_run8_eq)

def box35120_2_gram50 : Tree 11 := .close 12 0x92a6a2749283a79142819180218096709783807384713270
private theorem box35120_2_gram50_checked : box35120_2_gram50.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram50_run (by decide +kernel)

private def box35120_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram49_right.bind (run row35120Orientation.signs 8 0x32103298219792a69283a253a5435481847143718271967032707130))).map Grid.toRows)
private def box35120_2_gram51_run0 : Option (Grid 11) := box35120_2_gram51_run0Rows.map Grid.ofRows
private theorem box35120_2_gram51_run0_eq : (box35120_2_gram49_right.bind (run row35120Orientation.signs 8 0x32103298219792a69283a253a5435481847143718271967032707130)) = box35120_2_gram51_run0 := by decide +kernel

private def box35120_2_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram51_run0.bind (run row35120Orientation.signs 6 0x32103298219792a69283a253))).map Grid.toRows)
private def box35120_2_gram51_run8 : Option (Grid 11) := box35120_2_gram51_run8Rows.map Grid.ofRows
private theorem box35120_2_gram51_run8_eq : (box35120_2_gram51_run0.bind (run row35120Orientation.signs 6 0x32103298219792a69283a253)) = box35120_2_gram51_run8 := by decide +kernel

private theorem box35120_2_gram51_run : box35120_2_gram49_right.bind (run row35120Orientation.signs 14 0x32103298219792a69283a253a5435481847143718271967032707130) = box35120_2_gram51_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x32103298219792a69283a253a5435481847143718271967032707130 box35120_2_gram51_run0_eq (box35120_2_gram51_run8_eq)

def box35120_2_gram51 : Tree 11 := .close 14 0x32103298219792a69283a253a5435481847143718271967032707130
private theorem box35120_2_gram51_checked : box35120_2_gram51.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram51_run (by decide +kernel)

def box35120_2_gram49 : Tree 11 := .split 17 0x60727681862160216120607276818621612060725281827121808271213080737130 3 7 (170531361739392) box35120_2_gram50 box35120_2_gram51
private theorem box35120_2_gram49_checked : box35120_2_gram49.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box35120_2_gram49_run box35120_2_gram49_left_eq box35120_2_gram49_right_eq box35120_2_gram50_checked box35120_2_gram51_checked

private def box35120_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram48_right.bind (run row35120Orientation.signs 8 0x6097607276216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612080726072827176512130758132707130))).map Grid.toRows)
private def box35120_2_gram52_run0 : Option (Grid 11) := box35120_2_gram52_run0Rows.map Grid.ofRows
private theorem box35120_2_gram52_run0_eq : (box35120_2_gram48_right.bind (run row35120Orientation.signs 8 0x6097607276216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612080726072827176512130758132707130)) = box35120_2_gram52_run0 := by decide +kernel

private def box35120_2_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram52_run0.bind (run row35120Orientation.signs 8 0x60976072762161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072765186216120))).map Grid.toRows)
private def box35120_2_gram52_run8 : Option (Grid 11) := box35120_2_gram52_run8Rows.map Grid.ofRows
private theorem box35120_2_gram52_run8_eq : (box35120_2_gram52_run0.bind (run row35120Orientation.signs 8 0x60976072762161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072765186216120)) = box35120_2_gram52_run8 := by decide +kernel

private def box35120_2_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram52_run8.bind (run row35120Orientation.signs 8 0x609760727621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682))).map Grid.toRows)
private def box35120_2_gram52_run16 : Option (Grid 11) := box35120_2_gram52_run16Rows.map Grid.ofRows
private theorem box35120_2_gram52_run16_eq : (box35120_2_gram52_run8.bind (run row35120Orientation.signs 8 0x609760727621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682)) = box35120_2_gram52_run16 := by decide +kernel

private def box35120_2_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram52_run16.bind (run row35120Orientation.signs 8 0x6097607276216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682))).map Grid.toRows)
private def box35120_2_gram52_run24 : Option (Grid 11) := box35120_2_gram52_run24Rows.map Grid.ofRows
private theorem box35120_2_gram52_run24_eq : (box35120_2_gram52_run16.bind (run row35120Orientation.signs 8 0x6097607276216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682)) = box35120_2_gram52_run24 := by decide +kernel

private def box35120_2_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram52_run24.bind (run row35120Orientation.signs 8 0x60976072762161207682607286216120768260728621612076826072862161207682))).map Grid.toRows)
private def box35120_2_gram52_run32 : Option (Grid 11) := box35120_2_gram52_run32Rows.map Grid.ofRows
private theorem box35120_2_gram52_run32_eq : (box35120_2_gram52_run24.bind (run row35120Orientation.signs 8 0x60976072762161207682607286216120768260728621612076826072862161207682)) = box35120_2_gram52_run32 := by decide +kernel

private def box35120_2_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram52_run32.bind (run row35120Orientation.signs 8 0x609760727621612076826072862161207682))).map Grid.toRows)
private def box35120_2_gram52_run40 : Option (Grid 11) := box35120_2_gram52_run40Rows.map Grid.ofRows
private theorem box35120_2_gram52_run40_eq : (box35120_2_gram52_run32.bind (run row35120Orientation.signs 8 0x609760727621612076826072862161207682)) = box35120_2_gram52_run40 := by decide +kernel

private def box35120_2_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram52_run40.bind (run row35120Orientation.signs 1 0x6097))).map Grid.toRows)
private def box35120_2_gram52_run48 : Option (Grid 11) := box35120_2_gram52_run48Rows.map Grid.ofRows
private theorem box35120_2_gram52_run48_eq : (box35120_2_gram52_run40.bind (run row35120Orientation.signs 1 0x6097)) = box35120_2_gram52_run48 := by decide +kernel

private theorem box35120_2_gram52_run : box35120_2_gram48_right.bind (run row35120Orientation.signs 49 0x6097607276216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612080726072827176512130758132707130) = box35120_2_gram52_run48 :=
  run_from_eq row35120Orientation.signs 8 41 0x6097607276216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612080726072827176512130758132707130 box35120_2_gram52_run0_eq (run_from_eq row35120Orientation.signs 8 33 0x60976072762161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072765186216120 box35120_2_gram52_run8_eq (run_from_eq row35120Orientation.signs 8 25 0x609760727621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682 box35120_2_gram52_run16_eq (run_from_eq row35120Orientation.signs 8 17 0x6097607276216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682 box35120_2_gram52_run24_eq (run_from_eq row35120Orientation.signs 8 9 0x60976072762161207682607286216120768260728621612076826072862161207682 box35120_2_gram52_run32_eq (run_from_eq row35120Orientation.signs 8 1 0x609760727621612076826072862161207682 box35120_2_gram52_run40_eq (box35120_2_gram52_run48_eq))))))

private def box35120_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram52_run48 0 0 3 7 (170531361739392) false).map Grid.toRows)
private def box35120_2_gram52_left : Option (Grid 11) := box35120_2_gram52_leftRows.map Grid.ofRows
private theorem box35120_2_gram52_left_eq : splitChild? row35120Orientation.signs box35120_2_gram52_run48 0 0 3 7 (170531361739392) false = box35120_2_gram52_left := by decide +kernel

private def box35120_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_2_gram52_run48 0 0 3 7 (170531361739392) true).map Grid.toRows)
private def box35120_2_gram52_right : Option (Grid 11) := box35120_2_gram52_rightRows.map Grid.ofRows
private theorem box35120_2_gram52_right_eq : splitChild? row35120Orientation.signs box35120_2_gram52_run48 0 0 3 7 (170531361739392) true = box35120_2_gram52_right := by decide +kernel

private def box35120_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram52_left.bind (run row35120Orientation.signs 7 0x9076978390838073607276907620))).map Grid.toRows)
private def box35120_2_gram53_run0 : Option (Grid 11) := box35120_2_gram53_run0Rows.map Grid.ofRows
private theorem box35120_2_gram53_run0_eq : (box35120_2_gram52_left.bind (run row35120Orientation.signs 7 0x9076978390838073607276907620)) = box35120_2_gram53_run0 := by decide +kernel

private theorem box35120_2_gram53_run : box35120_2_gram52_left.bind (run row35120Orientation.signs 7 0x9076978390838073607276907620) = box35120_2_gram53_run0 :=
  box35120_2_gram53_run0_eq

def box35120_2_gram53 : Tree 11 := .close 7 0x9076978390838073607276907620
private theorem box35120_2_gram53_checked : box35120_2_gram53.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box35120_2_gram53_run (by decide +kernel)

private def box35120_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_2_gram52_right.bind (run row35120Orientation.signs 6 0x907697839083807360727620))).map Grid.toRows)
private def box35120_2_gram54_run0 : Option (Grid 11) := box35120_2_gram54_run0Rows.map Grid.ofRows
private theorem box35120_2_gram54_run0_eq : (box35120_2_gram52_right.bind (run row35120Orientation.signs 6 0x907697839083807360727620)) = box35120_2_gram54_run0 := by decide +kernel

private theorem box35120_2_gram54_run : box35120_2_gram52_right.bind (run row35120Orientation.signs 6 0x907697839083807360727620) = box35120_2_gram54_run0 :=
  box35120_2_gram54_run0_eq

def box35120_2_gram54 : Tree 11 := .close 6 0x907697839083807360727620
private theorem box35120_2_gram54_checked : box35120_2_gram54.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram52_right = true :=
  Tree.checkToFrom_close_eq box35120_2_gram54_run (by decide +kernel)

def box35120_2_gram52 : Tree 11 := .split 49 0x6097607276216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612080726072827176512130758132707130 3 7 (170531361739392) box35120_2_gram53 box35120_2_gram54
private theorem box35120_2_gram52_checked : box35120_2_gram52.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram48_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram52_run box35120_2_gram52_left_eq box35120_2_gram52_right_eq box35120_2_gram53_checked box35120_2_gram54_checked

def box35120_2_gram48 : Tree 11 := .split 1 0x3287 0 7 (169684363381540) box35120_2_gram49 box35120_2_gram52
private theorem box35120_2_gram48_checked : box35120_2_gram48.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram48_run box35120_2_gram48_left_eq box35120_2_gram48_right_eq box35120_2_gram49_checked box35120_2_gram52_checked

def box35120_2_gram34 : Tree 11 := .split 0 0x0 3 7 (145555394350447) box35120_2_gram35 box35120_2_gram48
private theorem box35120_2_gram34_checked : box35120_2_gram34.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram34_run box35120_2_gram34_left_eq box35120_2_gram34_right_eq box35120_2_gram35_checked box35120_2_gram48_checked

def box35120_2_gram24 : Tree 11 := .split 0 0x0 0 7 (143861397634743) box35120_2_gram25 box35120_2_gram34
private theorem box35120_2_gram24_checked : box35120_2_gram24.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram24_run box35120_2_gram24_left_eq box35120_2_gram24_right_eq box35120_2_gram25_checked box35120_2_gram34_checked

def box35120_2_gram8 : Tree 11 := .split 1 0x6072 3 7 (95603459572557) box35120_2_gram9 box35120_2_gram24
private theorem box35120_2_gram8_checked : box35120_2_gram8.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box35120_2_gram8_run box35120_2_gram8_left_eq box35120_2_gram8_right_eq box35120_2_gram9_checked box35120_2_gram24_checked

def box35120_2_gram0 : Tree 11 := .split 7 0x3210213063856185958391838031 0 7 (92215466141150) box35120_2_gram1 box35120_2_gram8
private theorem box35120_2_gram0_checked : box35120_2_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_2_start = true :=
  Tree.checkToFrom_split_eq box35120_2_gram0_run box35120_2_gram0_left_eq box35120_2_gram0_right_eq box35120_2_gram1_checked box35120_2_gram8_checked

def box35120_2 : CoherenceTree 11 := .box box35120_2_gram0

theorem box35120_2_checked : box35120_2.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35120Pattern) (s := row35120Orientation.signs) (cuts := row35120Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box35120_2_gram0)
    box35120_2_start_eq box35120_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
