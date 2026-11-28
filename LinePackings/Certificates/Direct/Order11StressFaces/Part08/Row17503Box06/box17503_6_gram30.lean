module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram29_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a1))).map Grid.toRows)
private def box17503_6_gram30_run0 : Option (Grid 11) := box17503_6_gram30_run0Rows.map Grid.ofRows
private theorem box17503_6_gram30_run0_eq : (box17503_6_gram29_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a1)) = box17503_6_gram30_run0 := by decide +kernel

private def box17503_6_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram30_run0.bind (run row17503Orientation.signs 3 0x82a5a28582a5))).map Grid.toRows)
private def box17503_6_gram30_run8 : Option (Grid 11) := box17503_6_gram30_run8Rows.map Grid.ofRows
private theorem box17503_6_gram30_run8_eq : (box17503_6_gram30_run0.bind (run row17503Orientation.signs 3 0x82a5a28582a5)) = box17503_6_gram30_run8 := by decide +kernel

private theorem box17503_6_gram30_run : box17503_6_gram29_left.bind (run row17503Orientation.signs 11 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a1) = box17503_6_gram30_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a1 box17503_6_gram30_run0_eq (box17503_6_gram30_run8_eq)

private def box17503_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram30_run8 0 0 1 8 (147939440568982) false).map Grid.toRows)
private def box17503_6_gram30_left : Option (Grid 11) := box17503_6_gram30_leftRows.map Grid.ofRows
private theorem box17503_6_gram30_left_eq : splitChild? row17503Orientation.signs box17503_6_gram30_run8 0 0 1 8 (147939440568982) false = box17503_6_gram30_left := by decide +kernel

private def box17503_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram30_run8 0 0 1 8 (147939440568982) true).map Grid.toRows)
private def box17503_6_gram30_right : Option (Grid 11) := box17503_6_gram30_rightRows.map Grid.ofRows
private theorem box17503_6_gram30_right_eq : splitChild? row17503Orientation.signs box17503_6_gram30_run8 0 0 1 8 (147939440568982) true = box17503_6_gram30_right := by decide +kernel

private def box17503_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram30_left.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_6_gram31_run0 : Option (Grid 11) := box17503_6_gram31_run0Rows.map Grid.ofRows
private theorem box17503_6_gram31_run0_eq : (box17503_6_gram30_left.bind (run row17503Orientation.signs 1 0x4081)) = box17503_6_gram31_run0 := by decide +kernel

private theorem box17503_6_gram31_run : box17503_6_gram30_left.bind (run row17503Orientation.signs 1 0x4081) = box17503_6_gram31_run0 :=
  box17503_6_gram31_run0_eq

private def box17503_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram31_run0 0 0 1 10 (19150761106380) false).map Grid.toRows)
private def box17503_6_gram31_left : Option (Grid 11) := box17503_6_gram31_leftRows.map Grid.ofRows
private theorem box17503_6_gram31_left_eq : splitChild? row17503Orientation.signs box17503_6_gram31_run0 0 0 1 10 (19150761106380) false = box17503_6_gram31_left := by decide +kernel

private def box17503_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram31_run0 0 0 1 10 (19150761106380) true).map Grid.toRows)
private def box17503_6_gram31_right : Option (Grid 11) := box17503_6_gram31_rightRows.map Grid.ofRows
private theorem box17503_6_gram31_right_eq : splitChild? row17503Orientation.signs box17503_6_gram31_run0 0 0 1 10 (19150761106380) true = box17503_6_gram31_right := by decide +kernel

private def box17503_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram31_left.bind (run row17503Orientation.signs 2 0x72a1a041))).map Grid.toRows)
private def box17503_6_gram32_run0 : Option (Grid 11) := box17503_6_gram32_run0Rows.map Grid.ofRows
private theorem box17503_6_gram32_run0_eq : (box17503_6_gram31_left.bind (run row17503Orientation.signs 2 0x72a1a041)) = box17503_6_gram32_run0 := by decide +kernel

private theorem box17503_6_gram32_run : box17503_6_gram31_left.bind (run row17503Orientation.signs 2 0x72a1a041) = box17503_6_gram32_run0 :=
  box17503_6_gram32_run0_eq

private def box17503_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram32_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram32_left : Option (Grid 11) := box17503_6_gram32_leftRows.map Grid.ofRows
private theorem box17503_6_gram32_left_eq : splitChild? row17503Orientation.signs box17503_6_gram32_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram32_left := by decide +kernel

private def box17503_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram32_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram32_right : Option (Grid 11) := box17503_6_gram32_rightRows.map Grid.ofRows
private theorem box17503_6_gram32_right_eq : splitChild? row17503Orientation.signs box17503_6_gram32_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram32_right := by decide +kernel

private def box17503_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram32_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927672a12130321021a9927697a1a98484a1))).map Grid.toRows)
private def box17503_6_gram33_run0 : Option (Grid 11) := box17503_6_gram33_run0Rows.map Grid.ofRows
private theorem box17503_6_gram33_run0_eq : (box17503_6_gram32_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927672a12130321021a9927697a1a98484a1)) = box17503_6_gram33_run0 := by decide +kernel

private def box17503_6_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram33_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a99276))).map Grid.toRows)
private def box17503_6_gram33_run8 : Option (Grid 11) := box17503_6_gram33_run8Rows.map Grid.ofRows
private theorem box17503_6_gram33_run8_eq : (box17503_6_gram33_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a99276)) = box17503_6_gram33_run8 := by decide +kernel

private def box17503_6_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram33_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_6_gram33_run16 : Option (Grid 11) := box17503_6_gram33_run16Rows.map Grid.ofRows
private theorem box17503_6_gram33_run16_eq : (box17503_6_gram33_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_6_gram33_run16 := by decide +kernel

private theorem box17503_6_gram33_run : box17503_6_gram32_left.bind (run row17503Orientation.signs 17 0x21a77296a28592a182312130321021a9927672a12130321021a9927697a1a98484a1) = box17503_6_gram33_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a182312130321021a9927672a12130321021a9927697a1a98484a1 box17503_6_gram33_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182312130321021a99276 box17503_6_gram33_run8_eq (box17503_6_gram33_run16_eq))

def box17503_6_gram33 : Tree 11 := .close 17 0x21a77296a28592a182312130321021a9927672a12130321021a9927697a1a98484a1
private theorem box17503_6_gram33_checked : box17503_6_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram33_run (by decide +kernel)

private def box17503_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram32_right.bind (run row17503Orientation.signs 8 0xa073a08282a18031a02121802130321032a821a8a38782a5a2857083817387a182a1a081))).map Grid.toRows)
private def box17503_6_gram34_run0 : Option (Grid 11) := box17503_6_gram34_run0Rows.map Grid.ofRows
private theorem box17503_6_gram34_run0_eq : (box17503_6_gram32_right.bind (run row17503Orientation.signs 8 0xa073a08282a18031a02121802130321032a821a8a38782a5a2857083817387a182a1a081)) = box17503_6_gram34_run0 := by decide +kernel

private def box17503_6_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram34_run0.bind (run row17503Orientation.signs 8 0xa073a08282a18031a02121802130321032a821a8))).map Grid.toRows)
private def box17503_6_gram34_run8 : Option (Grid 11) := box17503_6_gram34_run8Rows.map Grid.ofRows
private theorem box17503_6_gram34_run8_eq : (box17503_6_gram34_run0.bind (run row17503Orientation.signs 8 0xa073a08282a18031a02121802130321032a821a8)) = box17503_6_gram34_run8 := by decide +kernel

private def box17503_6_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram34_run8.bind (run row17503Orientation.signs 2 0xa073a082))).map Grid.toRows)
private def box17503_6_gram34_run16 : Option (Grid 11) := box17503_6_gram34_run16Rows.map Grid.ofRows
private theorem box17503_6_gram34_run16_eq : (box17503_6_gram34_run8.bind (run row17503Orientation.signs 2 0xa073a082)) = box17503_6_gram34_run16 := by decide +kernel

private theorem box17503_6_gram34_run : box17503_6_gram32_right.bind (run row17503Orientation.signs 18 0xa073a08282a18031a02121802130321032a821a8a38782a5a2857083817387a182a1a081) = box17503_6_gram34_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa073a08282a18031a02121802130321032a821a8a38782a5a2857083817387a182a1a081 box17503_6_gram34_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa073a08282a18031a02121802130321032a821a8 box17503_6_gram34_run8_eq (box17503_6_gram34_run16_eq))

def box17503_6_gram34 : Tree 11 := .close 18 0xa073a08282a18031a02121802130321032a821a8a38782a5a2857083817387a182a1a081
private theorem box17503_6_gram34_checked : box17503_6_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram34_run (by decide +kernel)

def box17503_6_gram32 : Tree 11 := .split 2 0x72a1a041 8 10 (-171787356780043) box17503_6_gram33 box17503_6_gram34
private theorem box17503_6_gram32_checked : box17503_6_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram32_run box17503_6_gram32_left_eq box17503_6_gram32_right_eq box17503_6_gram33_checked box17503_6_gram34_checked

private def box17503_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram31_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_6_gram35_run0 : Option (Grid 11) := box17503_6_gram35_run0Rows.map Grid.ofRows
private theorem box17503_6_gram35_run0_eq : (box17503_6_gram31_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_6_gram35_run0 := by decide +kernel

private theorem box17503_6_gram35_run : box17503_6_gram31_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_6_gram35_run0 :=
  box17503_6_gram35_run0_eq

private def box17503_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram35_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram35_left : Option (Grid 11) := box17503_6_gram35_leftRows.map Grid.ofRows
private theorem box17503_6_gram35_left_eq : splitChild? row17503Orientation.signs box17503_6_gram35_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram35_left := by decide +kernel

private def box17503_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram35_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram35_right : Option (Grid 11) := box17503_6_gram35_rightRows.map Grid.ofRows
private theorem box17503_6_gram35_right_eq : splitChild? row17503Orientation.signs box17503_6_gram35_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram35_right := by decide +kernel

private def box17503_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram35_left.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_6_gram36_run0 : Option (Grid 11) := box17503_6_gram36_run0Rows.map Grid.ofRows
private theorem box17503_6_gram36_run0_eq : (box17503_6_gram35_left.bind (run row17503Orientation.signs 1 0x9041)) = box17503_6_gram36_run0 := by decide +kernel

private theorem box17503_6_gram36_run : box17503_6_gram35_left.bind (run row17503Orientation.signs 1 0x9041) = box17503_6_gram36_run0 :=
  box17503_6_gram36_run0_eq

private def box17503_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram36_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram36_left : Option (Grid 11) := box17503_6_gram36_leftRows.map Grid.ofRows
private theorem box17503_6_gram36_left_eq : splitChild? row17503Orientation.signs box17503_6_gram36_run0 0 0 1 8 (123295766157314) false = box17503_6_gram36_left := by decide +kernel

private def box17503_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram36_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram36_right : Option (Grid 11) := box17503_6_gram36_rightRows.map Grid.ofRows
private theorem box17503_6_gram36_right_eq : splitChild? row17503Orientation.signs box17503_6_gram36_run0 0 0 1 8 (123295766157314) true = box17503_6_gram36_right := by decide +kernel

private def box17503_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram36_left.bind (run row17503Orientation.signs 8 0x9276976297a192a1728187312180a9849184718387a184a18031))).map Grid.toRows)
private def box17503_6_gram37_run0 : Option (Grid 11) := box17503_6_gram37_run0Rows.map Grid.ofRows
private theorem box17503_6_gram37_run0_eq : (box17503_6_gram36_left.bind (run row17503Orientation.signs 8 0x9276976297a192a1728187312180a9849184718387a184a18031)) = box17503_6_gram37_run0 := by decide +kernel

private def box17503_6_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram37_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a17281))).map Grid.toRows)
private def box17503_6_gram37_run8 : Option (Grid 11) := box17503_6_gram37_run8Rows.map Grid.ofRows
private theorem box17503_6_gram37_run8_eq : (box17503_6_gram37_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a17281)) = box17503_6_gram37_run8 := by decide +kernel

private theorem box17503_6_gram37_run : box17503_6_gram36_left.bind (run row17503Orientation.signs 13 0x9276976297a192a1728187312180a9849184718387a184a18031) = box17503_6_gram37_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a1728187312180a9849184718387a184a18031 box17503_6_gram37_run0_eq (box17503_6_gram37_run8_eq)

def box17503_6_gram37 : Tree 11 := .close 13 0x9276976297a192a1728187312180a9849184718387a184a18031
private theorem box17503_6_gram37_checked : box17503_6_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram37_run (by decide +kernel)

private def box17503_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram36_right.bind (run row17503Orientation.signs 8 0xa98090a1a98090a1a98090a1a980a081a0414031918484a143818031))).map Grid.toRows)
private def box17503_6_gram38_run0 : Option (Grid 11) := box17503_6_gram38_run0Rows.map Grid.ofRows
private theorem box17503_6_gram38_run0_eq : (box17503_6_gram36_right.bind (run row17503Orientation.signs 8 0xa98090a1a98090a1a98090a1a980a081a0414031918484a143818031)) = box17503_6_gram38_run0 := by decide +kernel

private def box17503_6_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram38_run0.bind (run row17503Orientation.signs 6 0xa98090a1a98090a1a98090a1))).map Grid.toRows)
private def box17503_6_gram38_run8 : Option (Grid 11) := box17503_6_gram38_run8Rows.map Grid.ofRows
private theorem box17503_6_gram38_run8_eq : (box17503_6_gram38_run0.bind (run row17503Orientation.signs 6 0xa98090a1a98090a1a98090a1)) = box17503_6_gram38_run8 := by decide +kernel

private theorem box17503_6_gram38_run : box17503_6_gram36_right.bind (run row17503Orientation.signs 14 0xa98090a1a98090a1a98090a1a980a081a0414031918484a143818031) = box17503_6_gram38_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa98090a1a98090a1a98090a1a980a081a0414031918484a143818031 box17503_6_gram38_run0_eq (box17503_6_gram38_run8_eq)

private def box17503_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram38_run8 0 0 1 10 (31870477412518) false).map Grid.toRows)
private def box17503_6_gram38_left : Option (Grid 11) := box17503_6_gram38_leftRows.map Grid.ofRows
private theorem box17503_6_gram38_left_eq : splitChild? row17503Orientation.signs box17503_6_gram38_run8 0 0 1 10 (31870477412518) false = box17503_6_gram38_left := by decide +kernel

private def box17503_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram38_run8 0 0 1 10 (31870477412518) true).map Grid.toRows)
private def box17503_6_gram38_right : Option (Grid 11) := box17503_6_gram38_rightRows.map Grid.ofRows
private theorem box17503_6_gram38_right_eq : splitChild? row17503Orientation.signs box17503_6_gram38_run8 0 0 1 10 (31870477412518) true = box17503_6_gram38_right := by decide +kernel

private def box17503_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram38_left.bind (run row17503Orientation.signs 8 0xa852a2918231a98021802130321021a992769184908497a184a172a190a1))).map Grid.toRows)
private def box17503_6_gram39_run0 : Option (Grid 11) := box17503_6_gram39_run0Rows.map Grid.ofRows
private theorem box17503_6_gram39_run0_eq : (box17503_6_gram38_left.bind (run row17503Orientation.signs 8 0xa852a2918231a98021802130321021a992769184908497a184a172a190a1)) = box17503_6_gram39_run0 := by decide +kernel

private def box17503_6_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram39_run0.bind (run row17503Orientation.signs 7 0xa852a2918231a980218021303210))).map Grid.toRows)
private def box17503_6_gram39_run8 : Option (Grid 11) := box17503_6_gram39_run8Rows.map Grid.ofRows
private theorem box17503_6_gram39_run8_eq : (box17503_6_gram39_run0.bind (run row17503Orientation.signs 7 0xa852a2918231a980218021303210)) = box17503_6_gram39_run8 := by decide +kernel

private theorem box17503_6_gram39_run : box17503_6_gram38_left.bind (run row17503Orientation.signs 15 0xa852a2918231a98021802130321021a992769184908497a184a172a190a1) = box17503_6_gram39_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa852a2918231a98021802130321021a992769184908497a184a172a190a1 box17503_6_gram39_run0_eq (box17503_6_gram39_run8_eq)

def box17503_6_gram39 : Tree 11 := .close 15 0xa852a2918231a98021802130321021a992769184908497a184a172a190a1
private theorem box17503_6_gram39_checked : box17503_6_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram39_run (by decide +kernel)

private def box17503_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram38_right.bind (run row17503Orientation.signs 8 0xa852a291a2518231a9802180823021305120321021a99276905297a192a172a190a1a98021a951a850a892769184908497a184a172a190a140a1a081))).map Grid.toRows)
private def box17503_6_gram40_run0 : Option (Grid 11) := box17503_6_gram40_run0Rows.map Grid.ofRows
private theorem box17503_6_gram40_run0_eq : (box17503_6_gram38_right.bind (run row17503Orientation.signs 8 0xa852a291a2518231a9802180823021305120321021a99276905297a192a172a190a1a98021a951a850a892769184908497a184a172a190a140a1a081)) = box17503_6_gram40_run0 := by decide +kernel

private def box17503_6_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram40_run0.bind (run row17503Orientation.signs 8 0xa852a291a2518231a9802180823021305120321021a99276905297a192a172a190a1a98021a951a850a89276))).map Grid.toRows)
private def box17503_6_gram40_run8 : Option (Grid 11) := box17503_6_gram40_run8Rows.map Grid.ofRows
private theorem box17503_6_gram40_run8_eq : (box17503_6_gram40_run0.bind (run row17503Orientation.signs 8 0xa852a291a2518231a9802180823021305120321021a99276905297a192a172a190a1a98021a951a850a89276)) = box17503_6_gram40_run8 := by decide +kernel

private def box17503_6_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram40_run8.bind (run row17503Orientation.signs 8 0xa852a291a2518231a9802180823021305120321021a99276905297a1))).map Grid.toRows)
private def box17503_6_gram40_run16 : Option (Grid 11) := box17503_6_gram40_run16Rows.map Grid.ofRows
private theorem box17503_6_gram40_run16_eq : (box17503_6_gram40_run8.bind (run row17503Orientation.signs 8 0xa852a291a2518231a9802180823021305120321021a99276905297a1)) = box17503_6_gram40_run16 := by decide +kernel

private def box17503_6_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram40_run16.bind (run row17503Orientation.signs 6 0xa852a291a2518231a9802180))).map Grid.toRows)
private def box17503_6_gram40_run24 : Option (Grid 11) := box17503_6_gram40_run24Rows.map Grid.ofRows
private theorem box17503_6_gram40_run24_eq : (box17503_6_gram40_run16.bind (run row17503Orientation.signs 6 0xa852a291a2518231a9802180)) = box17503_6_gram40_run24 := by decide +kernel

private theorem box17503_6_gram40_run : box17503_6_gram38_right.bind (run row17503Orientation.signs 30 0xa852a291a2518231a9802180823021305120321021a99276905297a192a172a190a1a98021a951a850a892769184908497a184a172a190a140a1a081) = box17503_6_gram40_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa852a291a2518231a9802180823021305120321021a99276905297a192a172a190a1a98021a951a850a892769184908497a184a172a190a140a1a081 box17503_6_gram40_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa852a291a2518231a9802180823021305120321021a99276905297a192a172a190a1a98021a951a850a89276 box17503_6_gram40_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a291a2518231a9802180823021305120321021a99276905297a1 box17503_6_gram40_run16_eq (box17503_6_gram40_run24_eq)))

def box17503_6_gram40 : Tree 11 := .close 30 0xa852a291a2518231a9802180823021305120321021a99276905297a192a172a190a1a98021a951a850a892769184908497a184a172a190a140a1a081
private theorem box17503_6_gram40_checked : box17503_6_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram40_run (by decide +kernel)

def box17503_6_gram38 : Tree 11 := .split 14 0xa98090a1a98090a1a98090a1a980a081a0414031918484a143818031 1 10 (31870477412518) box17503_6_gram39 box17503_6_gram40
private theorem box17503_6_gram38_checked : box17503_6_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram38_run box17503_6_gram38_left_eq box17503_6_gram38_right_eq box17503_6_gram39_checked box17503_6_gram40_checked

def box17503_6_gram36 : Tree 11 := .split 1 0x9041 1 8 (123295766157314) box17503_6_gram37 box17503_6_gram38
private theorem box17503_6_gram36_checked : box17503_6_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram36_run box17503_6_gram36_left_eq box17503_6_gram36_right_eq box17503_6_gram37_checked box17503_6_gram38_checked

private def box17503_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram35_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_6_gram41_run0 : Option (Grid 11) := box17503_6_gram41_run0Rows.map Grid.ofRows
private theorem box17503_6_gram41_run0_eq : (box17503_6_gram35_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_6_gram41_run0 := by decide +kernel

private theorem box17503_6_gram41_run : box17503_6_gram35_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_6_gram41_run0 :=
  box17503_6_gram41_run0_eq

private def box17503_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram41_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram41_left : Option (Grid 11) := box17503_6_gram41_leftRows.map Grid.ofRows
private theorem box17503_6_gram41_left_eq : splitChild? row17503Orientation.signs box17503_6_gram41_run0 0 0 1 8 (123295766157314) false = box17503_6_gram41_left := by decide +kernel

private def box17503_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram41_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram41_right : Option (Grid 11) := box17503_6_gram41_rightRows.map Grid.ofRows
private theorem box17503_6_gram41_right_eq : splitChild? row17503Orientation.signs box17503_6_gram41_run0 0 0 1 8 (123295766157314) true = box17503_6_gram41_right := by decide +kernel

private def box17503_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram41_left.bind (run row17503Orientation.signs 8 0xa820821021a8a08782a5a285a085708350a287a182a1a08187318031))).map Grid.toRows)
private def box17503_6_gram42_run0 : Option (Grid 11) := box17503_6_gram42_run0Rows.map Grid.ofRows
private theorem box17503_6_gram42_run0_eq : (box17503_6_gram41_left.bind (run row17503Orientation.signs 8 0xa820821021a8a08782a5a285a085708350a287a182a1a08187318031)) = box17503_6_gram42_run0 := by decide +kernel

private def box17503_6_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram42_run0.bind (run row17503Orientation.signs 6 0xa820821021a8a08782a5a285))).map Grid.toRows)
private def box17503_6_gram42_run8 : Option (Grid 11) := box17503_6_gram42_run8Rows.map Grid.ofRows
private theorem box17503_6_gram42_run8_eq : (box17503_6_gram42_run0.bind (run row17503Orientation.signs 6 0xa820821021a8a08782a5a285)) = box17503_6_gram42_run8 := by decide +kernel

private theorem box17503_6_gram42_run : box17503_6_gram41_left.bind (run row17503Orientation.signs 14 0xa820821021a8a08782a5a285a085708350a287a182a1a08187318031) = box17503_6_gram42_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa820821021a8a08782a5a285a085708350a287a182a1a08187318031 box17503_6_gram42_run0_eq (box17503_6_gram42_run8_eq)

def box17503_6_gram42 : Tree 11 := .close 14 0xa820821021a8a08782a5a285a085708350a287a182a1a08187318031
private theorem box17503_6_gram42_checked : box17503_6_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram42_run (by decide +kernel)

private def box17503_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram41_right.bind (run row17503Orientation.signs 8 0xa2919281a251823121802130321021a9927682a5a28597a182a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031))).map Grid.toRows)
private def box17503_6_gram43_run0 : Option (Grid 11) := box17503_6_gram43_run0Rows.map Grid.ofRows
private theorem box17503_6_gram43_run0_eq : (box17503_6_gram41_right.bind (run row17503Orientation.signs 8 0xa2919281a251823121802130321021a9927682a5a28597a182a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031)) = box17503_6_gram43_run0 := by decide +kernel

private def box17503_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram43_run0.bind (run row17503Orientation.signs 8 0xa2919281a251823121802130321021a9927682a5a28597a182a172a19781a2515187718387a175a175a8))).map Grid.toRows)
private def box17503_6_gram43_run8 : Option (Grid 11) := box17503_6_gram43_run8Rows.map Grid.ofRows
private theorem box17503_6_gram43_run8_eq : (box17503_6_gram43_run0.bind (run row17503Orientation.signs 8 0xa2919281a251823121802130321021a9927682a5a28597a182a172a19781a2515187718387a175a175a8)) = box17503_6_gram43_run8 := by decide +kernel

private def box17503_6_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram43_run8.bind (run row17503Orientation.signs 8 0xa2919281a251823121802130321021a9927682a5a28597a182a1))).map Grid.toRows)
private def box17503_6_gram43_run16 : Option (Grid 11) := box17503_6_gram43_run16Rows.map Grid.ofRows
private theorem box17503_6_gram43_run16_eq : (box17503_6_gram43_run8.bind (run row17503Orientation.signs 8 0xa2919281a251823121802130321021a9927682a5a28597a182a1)) = box17503_6_gram43_run16 := by decide +kernel

private def box17503_6_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram43_run16.bind (run row17503Orientation.signs 5 0xa2919281a25182312180))).map Grid.toRows)
private def box17503_6_gram43_run24 : Option (Grid 11) := box17503_6_gram43_run24Rows.map Grid.ofRows
private theorem box17503_6_gram43_run24_eq : (box17503_6_gram43_run16.bind (run row17503Orientation.signs 5 0xa2919281a25182312180)) = box17503_6_gram43_run24 := by decide +kernel

private theorem box17503_6_gram43_run : box17503_6_gram41_right.bind (run row17503Orientation.signs 29 0xa2919281a251823121802130321021a9927682a5a28597a182a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031) = box17503_6_gram43_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa2919281a251823121802130321021a9927682a5a28597a182a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031 box17503_6_gram43_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa2919281a251823121802130321021a9927682a5a28597a182a172a19781a2515187718387a175a175a8 box17503_6_gram43_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa2919281a251823121802130321021a9927682a5a28597a182a1 box17503_6_gram43_run16_eq (box17503_6_gram43_run24_eq)))

def box17503_6_gram43 : Tree 11 := .close 29 0xa2919281a251823121802130321021a9927682a5a28597a182a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031
private theorem box17503_6_gram43_checked : box17503_6_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram43_run (by decide +kernel)

def box17503_6_gram41 : Tree 11 := .split 1 0x53a8 1 8 (123295766157314) box17503_6_gram42 box17503_6_gram43
private theorem box17503_6_gram41_checked : box17503_6_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram41_run box17503_6_gram41_left_eq box17503_6_gram41_right_eq box17503_6_gram42_checked box17503_6_gram43_checked

def box17503_6_gram35 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-171787356780043) box17503_6_gram36 box17503_6_gram41
private theorem box17503_6_gram35_checked : box17503_6_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram35_run box17503_6_gram35_left_eq box17503_6_gram35_right_eq box17503_6_gram36_checked box17503_6_gram41_checked

def box17503_6_gram31 : Tree 11 := .split 1 0x4081 1 10 (19150761106380) box17503_6_gram32 box17503_6_gram35
private theorem box17503_6_gram31_checked : box17503_6_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram31_run box17503_6_gram31_left_eq box17503_6_gram31_right_eq box17503_6_gram32_checked box17503_6_gram35_checked

private def box17503_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram30_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_6_gram44_run0 : Option (Grid 11) := box17503_6_gram44_run0Rows.map Grid.ofRows
private theorem box17503_6_gram44_run0_eq : (box17503_6_gram30_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram44_run0 := by decide +kernel

private theorem box17503_6_gram44_run : box17503_6_gram30_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram44_run0 :=
  box17503_6_gram44_run0_eq

private def box17503_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram44_run0 0 0 1 10 (19150761106380) false).map Grid.toRows)
private def box17503_6_gram44_left : Option (Grid 11) := box17503_6_gram44_leftRows.map Grid.ofRows
private theorem box17503_6_gram44_left_eq : splitChild? row17503Orientation.signs box17503_6_gram44_run0 0 0 1 10 (19150761106380) false = box17503_6_gram44_left := by decide +kernel

private def box17503_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram44_run0 0 0 1 10 (19150761106380) true).map Grid.toRows)
private def box17503_6_gram44_right : Option (Grid 11) := box17503_6_gram44_rightRows.map Grid.ofRows
private theorem box17503_6_gram44_right_eq : splitChild? row17503Orientation.signs box17503_6_gram44_run0 0 0 1 10 (19150761106380) true = box17503_6_gram44_right := by decide +kernel

private def box17503_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram44_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_6_gram45_run0 : Option (Grid 11) := box17503_6_gram45_run0Rows.map Grid.ofRows
private theorem box17503_6_gram45_run0_eq : (box17503_6_gram44_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_6_gram45_run0 := by decide +kernel

private theorem box17503_6_gram45_run : box17503_6_gram44_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_6_gram45_run0 :=
  box17503_6_gram45_run0_eq

private def box17503_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram45_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram45_left : Option (Grid 11) := box17503_6_gram45_leftRows.map Grid.ofRows
private theorem box17503_6_gram45_left_eq : splitChild? row17503Orientation.signs box17503_6_gram45_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram45_left := by decide +kernel

private def box17503_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram45_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram45_right : Option (Grid 11) := box17503_6_gram45_rightRows.map Grid.ofRows
private theorem box17503_6_gram45_right_eq : splitChild? row17503Orientation.signs box17503_6_gram45_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram45_right := by decide +kernel

private def box17503_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram45_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1))).map Grid.toRows)
private def box17503_6_gram46_run0 : Option (Grid 11) := box17503_6_gram46_run0Rows.map Grid.ofRows
private theorem box17503_6_gram46_run0_eq : (box17503_6_gram45_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1)) = box17503_6_gram46_run0 := by decide +kernel

private theorem box17503_6_gram46_run : box17503_6_gram45_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1) = box17503_6_gram46_run0 :=
  box17503_6_gram46_run0_eq

private def box17503_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram46_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram46_left : Option (Grid 11) := box17503_6_gram46_leftRows.map Grid.ofRows
private theorem box17503_6_gram46_left_eq : splitChild? row17503Orientation.signs box17503_6_gram46_run0 0 0 1 8 (172583114980650) false = box17503_6_gram46_left := by decide +kernel

private def box17503_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram46_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram46_right : Option (Grid 11) := box17503_6_gram46_rightRows.map Grid.ofRows
private theorem box17503_6_gram46_right_eq : splitChild? row17503Orientation.signs box17503_6_gram46_run0 0 0 1 8 (172583114980650) true = box17503_6_gram46_right := by decide +kernel

private def box17503_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram46_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9a98484a1))).map Grid.toRows)
private def box17503_6_gram47_run0 : Option (Grid 11) := box17503_6_gram47_run0Rows.map Grid.ofRows
private theorem box17503_6_gram47_run0_eq : (box17503_6_gram46_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9a98484a1)) = box17503_6_gram47_run0 := by decide +kernel

private def box17503_6_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram47_run0.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_6_gram47_run8 : Option (Grid 11) := box17503_6_gram47_run8Rows.map Grid.ofRows
private theorem box17503_6_gram47_run8_eq : (box17503_6_gram47_run0.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_6_gram47_run8 := by decide +kernel

private theorem box17503_6_gram47_run : box17503_6_gram46_left.bind (run row17503Orientation.signs 10 0x21a77296a28592a182312130321021a9a98484a1) = box17503_6_gram47_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a182312130321021a9a98484a1 box17503_6_gram47_run0_eq (box17503_6_gram47_run8_eq)

def box17503_6_gram47 : Tree 11 := .close 10 0x21a77296a28592a182312130321021a9a98484a1
private theorem box17503_6_gram47_checked : box17503_6_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram47_run (by decide +kernel)

private def box17503_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram46_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_6_gram48_run0 : Option (Grid 11) := box17503_6_gram48_run0Rows.map Grid.ofRows
private theorem box17503_6_gram48_run0_eq : (box17503_6_gram46_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_6_gram48_run0 := by decide +kernel

private theorem box17503_6_gram48_run : box17503_6_gram46_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_6_gram48_run0 :=
  box17503_6_gram48_run0_eq

def box17503_6_gram48 : Tree 11 := .close 2 0xa0848431
private theorem box17503_6_gram48_checked : box17503_6_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram48_run (by decide +kernel)

def box17503_6_gram46 : Tree 11 := .split 4 0x927697a1a98484a1 1 8 (172583114980650) box17503_6_gram47 box17503_6_gram48
private theorem box17503_6_gram46_checked : box17503_6_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram46_run box17503_6_gram46_left_eq box17503_6_gram46_right_eq box17503_6_gram47_checked box17503_6_gram48_checked

private def box17503_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram45_right.bind (run row17503Orientation.signs 7 0x75a1a3415183438175a853a884a1))).map Grid.toRows)
private def box17503_6_gram49_run0 : Option (Grid 11) := box17503_6_gram49_run0Rows.map Grid.ofRows
private theorem box17503_6_gram49_run0_eq : (box17503_6_gram45_right.bind (run row17503Orientation.signs 7 0x75a1a3415183438175a853a884a1)) = box17503_6_gram49_run0 := by decide +kernel

private theorem box17503_6_gram49_run : box17503_6_gram45_right.bind (run row17503Orientation.signs 7 0x75a1a3415183438175a853a884a1) = box17503_6_gram49_run0 :=
  box17503_6_gram49_run0_eq

private def box17503_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram49_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram49_left : Option (Grid 11) := box17503_6_gram49_leftRows.map Grid.ofRows
private theorem box17503_6_gram49_left_eq : splitChild? row17503Orientation.signs box17503_6_gram49_run0 0 0 1 8 (172583114980650) false = box17503_6_gram49_left := by decide +kernel

private def box17503_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram49_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram49_right : Option (Grid 11) := box17503_6_gram49_rightRows.map Grid.ofRows
private theorem box17503_6_gram49_right_eq : splitChild? row17503Orientation.signs box17503_6_gram49_run0 0 0 1 8 (172583114980650) true = box17503_6_gram49_right := by decide +kernel

private def box17503_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram49_left.bind (run row17503Orientation.signs 8 0xa52121a0a21021a951879276a07397a175a172a19781a251a04140315187708387a175a15187a984918487a3518384a1a381))).map Grid.toRows)
private def box17503_6_gram50_run0 : Option (Grid 11) := box17503_6_gram50_run0Rows.map Grid.ofRows
private theorem box17503_6_gram50_run0_eq : (box17503_6_gram49_left.bind (run row17503Orientation.signs 8 0xa52121a0a21021a951879276a07397a175a172a19781a251a04140315187708387a175a15187a984918487a3518384a1a381)) = box17503_6_gram50_run0 := by decide +kernel

private def box17503_6_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram50_run0.bind (run row17503Orientation.signs 8 0xa52121a0a21021a951879276a07397a175a172a19781a251a04140315187708387a1))).map Grid.toRows)
private def box17503_6_gram50_run8 : Option (Grid 11) := box17503_6_gram50_run8Rows.map Grid.ofRows
private theorem box17503_6_gram50_run8_eq : (box17503_6_gram50_run0.bind (run row17503Orientation.signs 8 0xa52121a0a21021a951879276a07397a175a172a19781a251a04140315187708387a1)) = box17503_6_gram50_run8 := by decide +kernel

private def box17503_6_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram50_run8.bind (run row17503Orientation.signs 8 0xa52121a0a21021a951879276a07397a175a1))).map Grid.toRows)
private def box17503_6_gram50_run16 : Option (Grid 11) := box17503_6_gram50_run16Rows.map Grid.ofRows
private theorem box17503_6_gram50_run16_eq : (box17503_6_gram50_run8.bind (run row17503Orientation.signs 8 0xa52121a0a21021a951879276a07397a175a1)) = box17503_6_gram50_run16 := by decide +kernel

private def box17503_6_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram50_run16.bind (run row17503Orientation.signs 1 0xa521))).map Grid.toRows)
private def box17503_6_gram50_run24 : Option (Grid 11) := box17503_6_gram50_run24Rows.map Grid.ofRows
private theorem box17503_6_gram50_run24_eq : (box17503_6_gram50_run16.bind (run row17503Orientation.signs 1 0xa521)) = box17503_6_gram50_run24 := by decide +kernel

private theorem box17503_6_gram50_run : box17503_6_gram49_left.bind (run row17503Orientation.signs 25 0xa52121a0a21021a951879276a07397a175a172a19781a251a04140315187708387a175a15187a984918487a3518384a1a381) = box17503_6_gram50_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa52121a0a21021a951879276a07397a175a172a19781a251a04140315187708387a175a15187a984918487a3518384a1a381 box17503_6_gram50_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa52121a0a21021a951879276a07397a175a172a19781a251a04140315187708387a1 box17503_6_gram50_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa52121a0a21021a951879276a07397a175a1 box17503_6_gram50_run16_eq (box17503_6_gram50_run24_eq)))

def box17503_6_gram50 : Tree 11 := .close 25 0xa52121a0a21021a951879276a07397a175a172a19781a251a04140315187708387a175a15187a984918487a3518384a1a381
private theorem box17503_6_gram50_checked : box17503_6_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram50_run (by decide +kernel)

private def box17503_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram49_right.bind (run row17503Orientation.signs 8 0x50a8a0414031a9844381a08184318031))).map Grid.toRows)
private def box17503_6_gram51_run0 : Option (Grid 11) := box17503_6_gram51_run0Rows.map Grid.ofRows
private theorem box17503_6_gram51_run0_eq : (box17503_6_gram49_right.bind (run row17503Orientation.signs 8 0x50a8a0414031a9844381a08184318031)) = box17503_6_gram51_run0 := by decide +kernel

private theorem box17503_6_gram51_run : box17503_6_gram49_right.bind (run row17503Orientation.signs 8 0x50a8a0414031a9844381a08184318031) = box17503_6_gram51_run0 :=
  box17503_6_gram51_run0_eq

private def box17503_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram51_run0 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram51_left : Option (Grid 11) := box17503_6_gram51_leftRows.map Grid.ofRows
private theorem box17503_6_gram51_left_eq : splitChild? row17503Orientation.signs box17503_6_gram51_run0 0 0 8 10 (-159067640473905) false = box17503_6_gram51_left := by decide +kernel

private def box17503_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram51_run0 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram51_right : Option (Grid 11) := box17503_6_gram51_rightRows.map Grid.ofRows
private theorem box17503_6_gram51_right_eq : splitChild? row17503Orientation.signs box17503_6_gram51_run0 0 0 8 10 (-159067640473905) true = box17503_6_gram51_right := by decide +kernel

private def box17503_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram51_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a89276a98497a184a1))).map Grid.toRows)
private def box17503_6_gram52_run0 : Option (Grid 11) := box17503_6_gram52_run0Rows.map Grid.ofRows
private theorem box17503_6_gram52_run0_eq : (box17503_6_gram51_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a89276a98497a184a1)) = box17503_6_gram52_run0 := by decide +kernel

private def box17503_6_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram52_run0.bind (run row17503Orientation.signs 7 0x976297a192a172a1a25121305120))).map Grid.toRows)
private def box17503_6_gram52_run8 : Option (Grid 11) := box17503_6_gram52_run8Rows.map Grid.ofRows
private theorem box17503_6_gram52_run8_eq : (box17503_6_gram52_run0.bind (run row17503Orientation.signs 7 0x976297a192a172a1a25121305120)) = box17503_6_gram52_run8 := by decide +kernel

private theorem box17503_6_gram52_run : box17503_6_gram51_left.bind (run row17503Orientation.signs 15 0x976297a192a172a1a25121305120321021a951a850a89276a98497a184a1) = box17503_6_gram52_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x976297a192a172a1a25121305120321021a951a850a89276a98497a184a1 box17503_6_gram52_run0_eq (box17503_6_gram52_run8_eq)

def box17503_6_gram52 : Tree 11 := .close 15 0x976297a192a172a1a25121305120321021a951a850a89276a98497a184a1
private theorem box17503_6_gram52_checked : box17503_6_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram52_run (by decide +kernel)

private def box17503_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram51_right.bind (run row17503Orientation.signs 8 0x512021a95187927697a187a175a172a1a25151a850a887a3a3815120))).map Grid.toRows)
private def box17503_6_gram53_run0 : Option (Grid 11) := box17503_6_gram53_run0Rows.map Grid.ofRows
private theorem box17503_6_gram53_run0_eq : (box17503_6_gram51_right.bind (run row17503Orientation.signs 8 0x512021a95187927697a187a175a172a1a25151a850a887a3a3815120)) = box17503_6_gram53_run0 := by decide +kernel

private def box17503_6_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram53_run0.bind (run row17503Orientation.signs 6 0x512021a95187927697a187a1))).map Grid.toRows)
private def box17503_6_gram53_run8 : Option (Grid 11) := box17503_6_gram53_run8Rows.map Grid.ofRows
private theorem box17503_6_gram53_run8_eq : (box17503_6_gram53_run0.bind (run row17503Orientation.signs 6 0x512021a95187927697a187a1)) = box17503_6_gram53_run8 := by decide +kernel

private theorem box17503_6_gram53_run : box17503_6_gram51_right.bind (run row17503Orientation.signs 14 0x512021a95187927697a187a175a172a1a25151a850a887a3a3815120) = box17503_6_gram53_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a95187927697a187a175a172a1a25151a850a887a3a3815120 box17503_6_gram53_run0_eq (box17503_6_gram53_run8_eq)

def box17503_6_gram53 : Tree 11 := .close 14 0x512021a95187927697a187a175a172a1a25151a850a887a3a3815120
private theorem box17503_6_gram53_checked : box17503_6_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram53_run (by decide +kernel)

def box17503_6_gram51 : Tree 11 := .split 8 0x50a8a0414031a9844381a08184318031 8 10 (-159067640473905) box17503_6_gram52 box17503_6_gram53
private theorem box17503_6_gram51_checked : box17503_6_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram51_run box17503_6_gram51_left_eq box17503_6_gram51_right_eq box17503_6_gram52_checked box17503_6_gram53_checked

def box17503_6_gram49 : Tree 11 := .split 7 0x75a1a3415183438175a853a884a1 1 8 (172583114980650) box17503_6_gram50 box17503_6_gram51
private theorem box17503_6_gram49_checked : box17503_6_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram49_run box17503_6_gram49_left_eq box17503_6_gram49_right_eq box17503_6_gram50_checked box17503_6_gram51_checked

def box17503_6_gram45 : Tree 11 := .split 1 0x72a1 8 10 (-171787356780043) box17503_6_gram46 box17503_6_gram49
private theorem box17503_6_gram45_checked : box17503_6_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram45_run box17503_6_gram45_left_eq box17503_6_gram45_right_eq box17503_6_gram46_checked box17503_6_gram49_checked

private def box17503_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram44_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_6_gram54_run0 : Option (Grid 11) := box17503_6_gram54_run0Rows.map Grid.ofRows
private theorem box17503_6_gram54_run0_eq : (box17503_6_gram44_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_6_gram54_run0 := by decide +kernel

private theorem box17503_6_gram54_run : box17503_6_gram44_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_6_gram54_run0 :=
  box17503_6_gram54_run0_eq

private def box17503_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram54_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram54_left : Option (Grid 11) := box17503_6_gram54_leftRows.map Grid.ofRows
private theorem box17503_6_gram54_left_eq : splitChild? row17503Orientation.signs box17503_6_gram54_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram54_left := by decide +kernel

private def box17503_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram54_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram54_right : Option (Grid 11) := box17503_6_gram54_rightRows.map Grid.ofRows
private theorem box17503_6_gram54_right_eq : splitChild? row17503Orientation.signs box17503_6_gram54_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram54_right := by decide +kernel

private theorem box17503_6_gram55_run : box17503_6_gram54_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram54_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram54_left

private def box17503_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram54_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram55_left : Option (Grid 11) := box17503_6_gram55_leftRows.map Grid.ofRows
private theorem box17503_6_gram55_left_eq : splitChild? row17503Orientation.signs box17503_6_gram54_left 0 0 1 8 (172583114980650) false = box17503_6_gram55_left := by decide +kernel

private def box17503_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram54_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram55_right : Option (Grid 11) := box17503_6_gram55_rightRows.map Grid.ofRows
private theorem box17503_6_gram55_right_eq : splitChild? row17503Orientation.signs box17503_6_gram54_left 0 0 1 8 (172583114980650) true = box17503_6_gram55_right := by decide +kernel

private def box17503_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram55_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04190414031a984918484a14381a0818031))).map Grid.toRows)
private def box17503_6_gram56_run0 : Option (Grid 11) := box17503_6_gram56_run0Rows.map Grid.ofRows
private theorem box17503_6_gram56_run0_eq : (box17503_6_gram55_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04190414031a984918484a14381a0818031)) = box17503_6_gram56_run0 := by decide +kernel

private def box17503_6_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram56_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a041))).map Grid.toRows)
private def box17503_6_gram56_run8 : Option (Grid 11) := box17503_6_gram56_run8Rows.map Grid.ofRows
private theorem box17503_6_gram56_run8_eq : (box17503_6_gram56_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a041)) = box17503_6_gram56_run8 := by decide +kernel

private def box17503_6_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram56_run8.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231a9802130))).map Grid.toRows)
private def box17503_6_gram56_run16 : Option (Grid 11) := box17503_6_gram56_run16Rows.map Grid.ofRows
private theorem box17503_6_gram56_run16_eq : (box17503_6_gram56_run8.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231a9802130)) = box17503_6_gram56_run16 := by decide +kernel

private theorem box17503_6_gram56_run : box17503_6_gram55_left.bind (run row17503Orientation.signs 23 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04190414031a984918484a14381a0818031) = box17503_6_gram56_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04190414031a984918484a14381a0818031 box17503_6_gram56_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a041 box17503_6_gram56_run8_eq (box17503_6_gram56_run16_eq))

def box17503_6_gram56 : Tree 11 := .close 23 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04190414031a984918484a14381a0818031
private theorem box17503_6_gram56_checked : box17503_6_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram56_run (by decide +kernel)

private def box17503_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram55_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_6_gram57_run0 : Option (Grid 11) := box17503_6_gram57_run0Rows.map Grid.ofRows
private theorem box17503_6_gram57_run0_eq : (box17503_6_gram55_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_6_gram57_run0 := by decide +kernel

private theorem box17503_6_gram57_run : box17503_6_gram55_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_6_gram57_run0 :=
  box17503_6_gram57_run0_eq

def box17503_6_gram57 : Tree 11 := .close 2 0xa0848431
private theorem box17503_6_gram57_checked : box17503_6_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram57_run (by decide +kernel)

def box17503_6_gram55 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram56 box17503_6_gram57
private theorem box17503_6_gram55_checked : box17503_6_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram55_run box17503_6_gram55_left_eq box17503_6_gram55_right_eq box17503_6_gram56_checked box17503_6_gram57_checked

private def box17503_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram54_right.bind (run row17503Orientation.signs 5 0xa28582a5a28582a575a8))).map Grid.toRows)
private def box17503_6_gram58_run0 : Option (Grid 11) := box17503_6_gram58_run0Rows.map Grid.ofRows
private theorem box17503_6_gram58_run0_eq : (box17503_6_gram54_right.bind (run row17503Orientation.signs 5 0xa28582a5a28582a575a8)) = box17503_6_gram58_run0 := by decide +kernel

private theorem box17503_6_gram58_run : box17503_6_gram54_right.bind (run row17503Orientation.signs 5 0xa28582a5a28582a575a8) = box17503_6_gram58_run0 :=
  box17503_6_gram58_run0_eq

private def box17503_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram58_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram58_left : Option (Grid 11) := box17503_6_gram58_leftRows.map Grid.ofRows
private theorem box17503_6_gram58_left_eq : splitChild? row17503Orientation.signs box17503_6_gram58_run0 0 0 1 8 (172583114980650) false = box17503_6_gram58_left := by decide +kernel

private def box17503_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram58_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram58_right : Option (Grid 11) := box17503_6_gram58_rightRows.map Grid.ofRows
private theorem box17503_6_gram58_right_eq : splitChild? row17503Orientation.signs box17503_6_gram58_run0 0 0 1 8 (172583114980650) true = box17503_6_gram58_right := by decide +kernel

private def box17503_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram58_left.bind (run row17503Orientation.signs 7 0x40314381a081a34184a143818031))).map Grid.toRows)
private def box17503_6_gram59_run0 : Option (Grid 11) := box17503_6_gram59_run0Rows.map Grid.ofRows
private theorem box17503_6_gram59_run0_eq : (box17503_6_gram58_left.bind (run row17503Orientation.signs 7 0x40314381a081a34184a143818031)) = box17503_6_gram59_run0 := by decide +kernel

private theorem box17503_6_gram59_run : box17503_6_gram58_left.bind (run row17503Orientation.signs 7 0x40314381a081a34184a143818031) = box17503_6_gram59_run0 :=
  box17503_6_gram59_run0_eq

private def box17503_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram59_run0 0 0 1 10 (31870477412518) false).map Grid.toRows)
private def box17503_6_gram59_left : Option (Grid 11) := box17503_6_gram59_leftRows.map Grid.ofRows
private theorem box17503_6_gram59_left_eq : splitChild? row17503Orientation.signs box17503_6_gram59_run0 0 0 1 10 (31870477412518) false = box17503_6_gram59_left := by decide +kernel

private def box17503_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram59_run0 0 0 1 10 (31870477412518) true).map Grid.toRows)
private def box17503_6_gram59_right : Option (Grid 11) := box17503_6_gram59_rightRows.map Grid.ofRows
private theorem box17503_6_gram59_right_eq : splitChild? row17503Orientation.signs box17503_6_gram59_run0 0 0 1 10 (31870477412518) true = box17503_6_gram59_right := by decide +kernel

private def box17503_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram59_left.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5708397a187a175a1512051a850a8918487a3a07384a172a170a1a981a381a041))).map Grid.toRows)
private def box17503_6_gram60_run0 : Option (Grid 11) := box17503_6_gram60_run0Rows.map Grid.ofRows
private theorem box17503_6_gram60_run0_eq : (box17503_6_gram59_left.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5708397a187a175a1512051a850a8918487a3a07384a172a170a1a981a381a041)) = box17503_6_gram60_run0 := by decide +kernel

private def box17503_6_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram60_run0.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5708397a187a175a1512051a850a89184))).map Grid.toRows)
private def box17503_6_gram60_run8 : Option (Grid 11) := box17503_6_gram60_run8Rows.map Grid.ofRows
private theorem box17503_6_gram60_run8_eq : (box17503_6_gram60_run0.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5708397a187a175a1512051a850a89184)) = box17503_6_gram60_run8 := by decide +kernel

private def box17503_6_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram60_run8.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5))).map Grid.toRows)
private def box17503_6_gram60_run16 : Option (Grid 11) := box17503_6_gram60_run16Rows.map Grid.ofRows
private theorem box17503_6_gram60_run16_eq : (box17503_6_gram60_run8.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5)) = box17503_6_gram60_run16 := by decide +kernel

private def box17503_6_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram60_run16.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a9518750879276a073))).map Grid.toRows)
private def box17503_6_gram60_run24 : Option (Grid 11) := box17503_6_gram60_run24Rows.map Grid.ofRows
private theorem box17503_6_gram60_run24_eq : (box17503_6_gram60_run16.bind (run row17503Orientation.signs 8 0x92a1a251a921a98021305120321021a9518750879276a073)) = box17503_6_gram60_run24 := by decide +kernel

private def box17503_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram60_run24.bind (run row17503Orientation.signs 4 0x92a1a251a921a980))).map Grid.toRows)
private def box17503_6_gram60_run32 : Option (Grid 11) := box17503_6_gram60_run32Rows.map Grid.ofRows
private theorem box17503_6_gram60_run32_eq : (box17503_6_gram60_run24.bind (run row17503Orientation.signs 4 0x92a1a251a921a980)) = box17503_6_gram60_run32 := by decide +kernel

private theorem box17503_6_gram60_run : box17503_6_gram59_left.bind (run row17503Orientation.signs 36 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5708397a187a175a1512051a850a8918487a3a07384a172a170a1a981a381a041) = box17503_6_gram60_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5708397a187a175a1512051a850a8918487a3a07384a172a170a1a981a381a041 box17503_6_gram60_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5708397a187a175a1512051a850a89184 box17503_6_gram60_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5 box17503_6_gram60_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x92a1a251a921a98021305120321021a9518750879276a073 box17503_6_gram60_run24_eq (box17503_6_gram60_run32_eq))))

def box17503_6_gram60 : Tree 11 := .close 36 0x92a1a251a921a98021305120321021a9518750879276a073905275a172a1a25190415187927687a5708397a187a175a1512051a850a8918487a3a07384a172a170a1a981a381a041
private theorem box17503_6_gram60_checked : box17503_6_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram60_run (by decide +kernel)

private def box17503_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram59_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a0419083938151a8918484a1a081))).map Grid.toRows)
private def box17503_6_gram61_run0 : Option (Grid 11) := box17503_6_gram61_run0Rows.map Grid.ofRows
private theorem box17503_6_gram61_run0_eq : (box17503_6_gram59_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a0419083938151a8918484a1a081)) = box17503_6_gram61_run0 := by decide +kernel

private def box17503_6_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram61_run0.bind (run row17503Orientation.signs 2 0x75a15120))).map Grid.toRows)
private def box17503_6_gram61_run8 : Option (Grid 11) := box17503_6_gram61_run8Rows.map Grid.ofRows
private theorem box17503_6_gram61_run8_eq : (box17503_6_gram61_run0.bind (run row17503Orientation.signs 2 0x75a15120)) = box17503_6_gram61_run8 := by decide +kernel

private theorem box17503_6_gram61_run : box17503_6_gram59_right.bind (run row17503Orientation.signs 10 0x75a1512050a8a0419083938151a8918484a1a081) = box17503_6_gram61_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x75a1512050a8a0419083938151a8918484a1a081 box17503_6_gram61_run0_eq (box17503_6_gram61_run8_eq)

private def box17503_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram61_run8 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram61_left : Option (Grid 11) := box17503_6_gram61_leftRows.map Grid.ofRows
private theorem box17503_6_gram61_left_eq : splitChild? row17503Orientation.signs box17503_6_gram61_run8 0 0 8 10 (-159067640473905) false = box17503_6_gram61_left := by decide +kernel

private def box17503_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram61_run8 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram61_right : Option (Grid 11) := box17503_6_gram61_rightRows.map Grid.ofRows
private theorem box17503_6_gram61_right_eq : splitChild? row17503Orientation.signs box17503_6_gram61_run8 0 0 8 10 (-159067640473905) true = box17503_6_gram61_right := by decide +kernel

private def box17503_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram61_left.bind (run row17503Orientation.signs 8 0x312021a9927697a172a1a251a98051a890a1a980512050a8918484a190a1a081a980))).map Grid.toRows)
private def box17503_6_gram62_run0 : Option (Grid 11) := box17503_6_gram62_run0Rows.map Grid.ofRows
private theorem box17503_6_gram62_run0_eq : (box17503_6_gram61_left.bind (run row17503Orientation.signs 8 0x312021a9927697a172a1a251a98051a890a1a980512050a8918484a190a1a081a980)) = box17503_6_gram62_run0 := by decide +kernel

private def box17503_6_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram62_run0.bind (run row17503Orientation.signs 8 0x312021a9927697a172a1a251a98051a890a1))).map Grid.toRows)
private def box17503_6_gram62_run8 : Option (Grid 11) := box17503_6_gram62_run8Rows.map Grid.ofRows
private theorem box17503_6_gram62_run8_eq : (box17503_6_gram62_run0.bind (run row17503Orientation.signs 8 0x312021a9927697a172a1a251a98051a890a1)) = box17503_6_gram62_run8 := by decide +kernel

private def box17503_6_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram62_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_6_gram62_run16 : Option (Grid 11) := box17503_6_gram62_run16Rows.map Grid.ofRows
private theorem box17503_6_gram62_run16_eq : (box17503_6_gram62_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_6_gram62_run16 := by decide +kernel

private theorem box17503_6_gram62_run : box17503_6_gram61_left.bind (run row17503Orientation.signs 17 0x312021a9927697a172a1a251a98051a890a1a980512050a8918484a190a1a081a980) = box17503_6_gram62_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312021a9927697a172a1a251a98051a890a1a980512050a8918484a190a1a081a980 box17503_6_gram62_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a9927697a172a1a251a98051a890a1 box17503_6_gram62_run8_eq (box17503_6_gram62_run16_eq))

def box17503_6_gram62 : Tree 11 := .close 17 0x312021a9927697a172a1a251a98051a890a1a980512050a8918484a190a1a081a980
private theorem box17503_6_gram62_checked : box17503_6_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram62_run (by decide +kernel)

private def box17503_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram61_right.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25151a850a85187a98487a397a184a1a381a081a980))).map Grid.toRows)
private def box17503_6_gram63_run0 : Option (Grid 11) := box17503_6_gram63_run0Rows.map Grid.ofRows
private theorem box17503_6_gram63_run0_eq : (box17503_6_gram61_right.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25151a850a85187a98487a397a184a1a381a081a980)) = box17503_6_gram63_run0 := by decide +kernel

private def box17503_6_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram63_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25151a850a8))).map Grid.toRows)
private def box17503_6_gram63_run8 : Option (Grid 11) := box17503_6_gram63_run8Rows.map Grid.ofRows
private theorem box17503_6_gram63_run8_eq : (box17503_6_gram63_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25151a850a8)) = box17503_6_gram63_run8 := by decide +kernel

private theorem box17503_6_gram63_run : box17503_6_gram61_right.bind (run row17503Orientation.signs 16 0x8051512021a9927672a1a25151a850a85187a98487a397a184a1a381a081a980) = box17503_6_gram63_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8051512021a9927672a1a25151a850a85187a98487a397a184a1a381a081a980 box17503_6_gram63_run0_eq (box17503_6_gram63_run8_eq)

def box17503_6_gram63 : Tree 11 := .close 16 0x8051512021a9927672a1a25151a850a85187a98487a397a184a1a381a081a980
private theorem box17503_6_gram63_checked : box17503_6_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram63_run (by decide +kernel)

def box17503_6_gram61 : Tree 11 := .split 10 0x75a1512050a8a0419083938151a8918484a1a081 8 10 (-159067640473905) box17503_6_gram62 box17503_6_gram63
private theorem box17503_6_gram61_checked : box17503_6_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram61_run box17503_6_gram61_left_eq box17503_6_gram61_right_eq box17503_6_gram62_checked box17503_6_gram63_checked

def box17503_6_gram59 : Tree 11 := .split 7 0x40314381a081a34184a143818031 1 10 (31870477412518) box17503_6_gram60 box17503_6_gram61
private theorem box17503_6_gram59_checked : box17503_6_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram59_run box17503_6_gram59_left_eq box17503_6_gram59_right_eq box17503_6_gram60_checked box17503_6_gram61_checked

private def box17503_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram58_right.bind (run row17503Orientation.signs 8 0xa041403143819041a984918484a140a1a08184318031))).map Grid.toRows)
private def box17503_6_gram64_run0 : Option (Grid 11) := box17503_6_gram64_run0Rows.map Grid.ofRows
private theorem box17503_6_gram64_run0_eq : (box17503_6_gram58_right.bind (run row17503Orientation.signs 8 0xa041403143819041a984918484a140a1a08184318031)) = box17503_6_gram64_run0 := by decide +kernel

private def box17503_6_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram64_run0.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_6_gram64_run8 : Option (Grid 11) := box17503_6_gram64_run8Rows.map Grid.ofRows
private theorem box17503_6_gram64_run8_eq : (box17503_6_gram64_run0.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_6_gram64_run8 := by decide +kernel

private theorem box17503_6_gram64_run : box17503_6_gram58_right.bind (run row17503Orientation.signs 11 0xa041403143819041a984918484a140a1a08184318031) = box17503_6_gram64_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa041403143819041a984918484a140a1a08184318031 box17503_6_gram64_run0_eq (box17503_6_gram64_run8_eq)

private def box17503_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram64_run8 0 0 1 10 (31870477412518) false).map Grid.toRows)
private def box17503_6_gram64_left : Option (Grid 11) := box17503_6_gram64_leftRows.map Grid.ofRows
private theorem box17503_6_gram64_left_eq : splitChild? row17503Orientation.signs box17503_6_gram64_run8 0 0 1 10 (31870477412518) false = box17503_6_gram64_left := by decide +kernel

private def box17503_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram64_run8 0 0 1 10 (31870477412518) true).map Grid.toRows)
private def box17503_6_gram64_right : Option (Grid 11) := box17503_6_gram64_rightRows.map Grid.ofRows
private theorem box17503_6_gram64_right_eq : splitChild? row17503Orientation.signs box17503_6_gram64_run8 0 0 1 10 (31870477412518) true = box17503_6_gram64_right := by decide +kernel

private def box17503_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram64_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a04140312130321021a942989276938497a172a1438121a051a8a984918484a140a1a041))).map Grid.toRows)
private def box17503_6_gram65_run0 : Option (Grid 11) := box17503_6_gram65_run0Rows.map Grid.ofRows
private theorem box17503_6_gram65_run0_eq : (box17503_6_gram64_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a04140312130321021a942989276938497a172a1438121a051a8a984918484a140a1a041)) = box17503_6_gram65_run0 := by decide +kernel

private def box17503_6_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram65_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a04140312130321021a942989276938497a172a1))).map Grid.toRows)
private def box17503_6_gram65_run8 : Option (Grid 11) := box17503_6_gram65_run8Rows.map Grid.ofRows
private theorem box17503_6_gram65_run8_eq : (box17503_6_gram65_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a04140312130321021a942989276938497a172a1)) = box17503_6_gram65_run8 := by decide +kernel

private def box17503_6_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram65_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a0414031))).map Grid.toRows)
private def box17503_6_gram65_run16 : Option (Grid 11) := box17503_6_gram65_run16Rows.map Grid.ofRows
private theorem box17503_6_gram65_run16_eq : (box17503_6_gram65_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a0414031)) = box17503_6_gram65_run16 := by decide +kernel

private def box17503_6_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram65_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310))).map Grid.toRows)
private def box17503_6_gram65_run24 : Option (Grid 11) := box17503_6_gram65_run24Rows.map Grid.ofRows
private theorem box17503_6_gram65_run24_eq : (box17503_6_gram65_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310)) = box17503_6_gram65_run24 := by decide +kernel

private def box17503_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram65_run24.bind (run row17503Orientation.signs 7 0x312021a932a8927682a5a28572a1))).map Grid.toRows)
private def box17503_6_gram65_run32 : Option (Grid 11) := box17503_6_gram65_run32Rows.map Grid.ofRows
private theorem box17503_6_gram65_run32_eq : (box17503_6_gram65_run24.bind (run row17503Orientation.signs 7 0x312021a932a8927682a5a28572a1)) = box17503_6_gram65_run32 := by decide +kernel

private theorem box17503_6_gram65_run : box17503_6_gram64_left.bind (run row17503Orientation.signs 39 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a04140312130321021a942989276938497a172a1438121a051a8a984918484a140a1a041) = box17503_6_gram65_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a04140312130321021a942989276938497a172a1438121a051a8a984918484a140a1a041 box17503_6_gram65_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a04140312130321021a942989276938497a172a1 box17503_6_gram65_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a0414031 box17503_6_gram65_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310 box17503_6_gram65_run24_eq (box17503_6_gram65_run32_eq))))

def box17503_6_gram65 : Tree 11 := .close 39 0x312021a932a8927682a5a28572a1a251a241823142a0428021305120a310321021a950a89276429372a1a04140312130321021a942989276938497a172a1438121a051a8a984918484a140a1a041
private theorem box17503_6_gram65_checked : box17503_6_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram65_run (by decide +kernel)

private def box17503_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram64_right.bind (run row17503Orientation.signs 8 0xa092a0529052a271a25121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a1a081))).map Grid.toRows)
private def box17503_6_gram66_run0 : Option (Grid 11) := box17503_6_gram66_run0Rows.map Grid.ofRows
private theorem box17503_6_gram66_run0_eq : (box17503_6_gram64_right.bind (run row17503Orientation.signs 8 0xa092a0529052a271a25121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a1a081)) = box17503_6_gram66_run0 := by decide +kernel

private def box17503_6_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram66_run0.bind (run row17503Orientation.signs 8 0xa092a0529052a271a25121305120321021a97296927697a192a172a121a0))).map Grid.toRows)
private def box17503_6_gram66_run8 : Option (Grid 11) := box17503_6_gram66_run8Rows.map Grid.ofRows
private theorem box17503_6_gram66_run8_eq : (box17503_6_gram66_run0.bind (run row17503Orientation.signs 8 0xa092a0529052a271a25121305120321021a97296927697a192a172a121a0)) = box17503_6_gram66_run8 := by decide +kernel

private def box17503_6_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram66_run8.bind (run row17503Orientation.signs 7 0xa092a0529052a271a25121305120))).map Grid.toRows)
private def box17503_6_gram66_run16 : Option (Grid 11) := box17503_6_gram66_run16Rows.map Grid.ofRows
private theorem box17503_6_gram66_run16_eq : (box17503_6_gram66_run8.bind (run row17503Orientation.signs 7 0xa092a0529052a271a25121305120)) = box17503_6_gram66_run16 := by decide +kernel

private theorem box17503_6_gram66_run : box17503_6_gram64_right.bind (run row17503Orientation.signs 23 0xa092a0529052a271a25121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a1a081) = box17503_6_gram66_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa092a0529052a271a25121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a1a081 box17503_6_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa092a0529052a271a25121305120321021a97296927697a192a172a121a0 box17503_6_gram66_run8_eq (box17503_6_gram66_run16_eq))

def box17503_6_gram66 : Tree 11 := .close 23 0xa092a0529052a271a25121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a1a081
private theorem box17503_6_gram66_checked : box17503_6_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram66_run (by decide +kernel)

def box17503_6_gram64 : Tree 11 := .split 11 0xa041403143819041a984918484a140a1a08184318031 1 10 (31870477412518) box17503_6_gram65 box17503_6_gram66
private theorem box17503_6_gram64_checked : box17503_6_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram64_run box17503_6_gram64_left_eq box17503_6_gram64_right_eq box17503_6_gram65_checked box17503_6_gram66_checked

def box17503_6_gram58 : Tree 11 := .split 5 0xa28582a5a28582a575a8 1 8 (172583114980650) box17503_6_gram59 box17503_6_gram64
private theorem box17503_6_gram58_checked : box17503_6_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram58_run box17503_6_gram58_left_eq box17503_6_gram58_right_eq box17503_6_gram59_checked box17503_6_gram64_checked

def box17503_6_gram54 : Tree 11 := .split 1 0x72a1 8 10 (-171787356780043) box17503_6_gram55 box17503_6_gram58
private theorem box17503_6_gram54_checked : box17503_6_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram54_run box17503_6_gram54_left_eq box17503_6_gram54_right_eq box17503_6_gram55_checked box17503_6_gram58_checked

def box17503_6_gram44 : Tree 11 := .split 1 0x8431 1 10 (19150761106380) box17503_6_gram45 box17503_6_gram54
private theorem box17503_6_gram44_checked : box17503_6_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram44_run box17503_6_gram44_left_eq box17503_6_gram44_right_eq box17503_6_gram45_checked box17503_6_gram54_checked

def box17503_6_gram30 : Tree 11 := .split 11 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a1 1 8 (147939440568982) box17503_6_gram31 box17503_6_gram44
theorem box17503_6_gram30_checked : box17503_6_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram30_run box17503_6_gram30_left_eq box17503_6_gram30_right_eq box17503_6_gram31_checked box17503_6_gram44_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
