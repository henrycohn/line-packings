module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram152_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_3_gram153_run0 : Option (Grid 11) := box17503_3_gram153_run0Rows.map Grid.ofRows
private theorem box17503_3_gram153_run0_eq : (box17503_3_gram152_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_3_gram153_run0 := by decide +kernel

private theorem box17503_3_gram153_run : box17503_3_gram152_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_3_gram153_run0 :=
  box17503_3_gram153_run0_eq

private def box17503_3_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram153_run0 0 0 1 10 (67299320061414) false).map Grid.toRows)
private def box17503_3_gram153_left : Option (Grid 11) := box17503_3_gram153_leftRows.map Grid.ofRows
private theorem box17503_3_gram153_left_eq : splitChild? row17503Orientation.signs box17503_3_gram153_run0 0 0 1 10 (67299320061414) false = box17503_3_gram153_left := by decide +kernel

private def box17503_3_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram153_run0 0 0 1 10 (67299320061414) true).map Grid.toRows)
private def box17503_3_gram153_right : Option (Grid 11) := box17503_3_gram153_rightRows.map Grid.ofRows
private theorem box17503_3_gram153_right_eq : splitChild? row17503Orientation.signs box17503_3_gram153_run0 0 0 1 10 (67299320061414) true = box17503_3_gram153_right := by decide +kernel

private def box17503_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram153_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_3_gram154_run0 : Option (Grid 11) := box17503_3_gram154_run0Rows.map Grid.ofRows
private theorem box17503_3_gram154_run0_eq : (box17503_3_gram153_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_3_gram154_run0 := by decide +kernel

private theorem box17503_3_gram154_run : box17503_3_gram153_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_3_gram154_run0 :=
  box17503_3_gram154_run0_eq

private def box17503_3_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram154_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram154_left : Option (Grid 11) := box17503_3_gram154_leftRows.map Grid.ofRows
private theorem box17503_3_gram154_left_eq : splitChild? row17503Orientation.signs box17503_3_gram154_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram154_left := by decide +kernel

private def box17503_3_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram154_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram154_right : Option (Grid 11) := box17503_3_gram154_rightRows.map Grid.ofRows
private theorem box17503_3_gram154_right_eq : splitChild? row17503Orientation.signs box17503_3_gram154_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram154_right := by decide +kernel

private def box17503_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram154_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_3_gram155_run0 : Option (Grid 11) := box17503_3_gram155_run0Rows.map Grid.ofRows
private theorem box17503_3_gram155_run0_eq : (box17503_3_gram154_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_3_gram155_run0 := by decide +kernel

private theorem box17503_3_gram155_run : box17503_3_gram154_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_3_gram155_run0 :=
  box17503_3_gram155_run0_eq

private def box17503_3_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram155_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram155_left : Option (Grid 11) := box17503_3_gram155_leftRows.map Grid.ofRows
private theorem box17503_3_gram155_left_eq : splitChild? row17503Orientation.signs box17503_3_gram155_run0 0 0 1 8 (121256414159129) false = box17503_3_gram155_left := by decide +kernel

private def box17503_3_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram155_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram155_right : Option (Grid 11) := box17503_3_gram155_rightRows.map Grid.ofRows
private theorem box17503_3_gram155_right_eq : splitChild? row17503Orientation.signs box17503_3_gram155_run0 0 0 1 8 (121256414159129) true = box17503_3_gram155_right := by decide +kernel

private def box17503_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram155_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_3_gram156_run0 : Option (Grid 11) := box17503_3_gram156_run0Rows.map Grid.ofRows
private theorem box17503_3_gram156_run0_eq : (box17503_3_gram155_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_3_gram156_run0 := by decide +kernel

private theorem box17503_3_gram156_run : box17503_3_gram155_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_3_gram156_run0 :=
  box17503_3_gram156_run0_eq

def box17503_3_gram156 : Tree 11 := .close 2 0x817387a1
private theorem box17503_3_gram156_checked : box17503_3_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram155_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram156_run (by decide +kernel)

private def box17503_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram155_right.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a2857183708387a175a182a1a25175a851a887a35183a381a0818031))).map Grid.toRows)
private def box17503_3_gram157_run0 : Option (Grid 11) := box17503_3_gram157_run0Rows.map Grid.ofRows
private theorem box17503_3_gram157_run0_eq : (box17503_3_gram155_right.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a2857183708387a175a182a1a25175a851a887a35183a381a0818031)) = box17503_3_gram157_run0 := by decide +kernel

private def box17503_3_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram157_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a2857183708387a175a182a1))).map Grid.toRows)
private def box17503_3_gram157_run8 : Option (Grid 11) := box17503_3_gram157_run8Rows.map Grid.ofRows
private theorem box17503_3_gram157_run8_eq : (box17503_3_gram157_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a2857183708387a175a182a1)) = box17503_3_gram157_run8 := by decide +kernel

private def box17503_3_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram157_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a980))).map Grid.toRows)
private def box17503_3_gram157_run16 : Option (Grid 11) := box17503_3_gram157_run16Rows.map Grid.ofRows
private theorem box17503_3_gram157_run16_eq : (box17503_3_gram157_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a980)) = box17503_3_gram157_run16 := by decide +kernel

private def box17503_3_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram157_run16.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_3_gram157_run24 : Option (Grid 11) := box17503_3_gram157_run24Rows.map Grid.ofRows
private theorem box17503_3_gram157_run24_eq : (box17503_3_gram157_run16.bind (run row17503Orientation.signs 1 0x7296)) = box17503_3_gram157_run24 := by decide +kernel

private theorem box17503_3_gram157_run : box17503_3_gram155_right.bind (run row17503Orientation.signs 25 0x7296728575a192a19781a25182a021a0a9805187a087a2857183708387a175a182a1a25175a851a887a35183a381a0818031) = box17503_3_gram157_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x7296728575a192a19781a25182a021a0a9805187a087a2857183708387a175a182a1a25175a851a887a35183a381a0818031 box17503_3_gram157_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x7296728575a192a19781a25182a021a0a9805187a087a2857183708387a175a182a1 box17503_3_gram157_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x7296728575a192a19781a25182a021a0a980 box17503_3_gram157_run16_eq (box17503_3_gram157_run24_eq)))

def box17503_3_gram157 : Tree 11 := .close 25 0x7296728575a192a19781a25182a021a0a9805187a087a2857183708387a175a182a1a25175a851a887a35183a381a0818031
private theorem box17503_3_gram157_checked : box17503_3_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram155_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram157_run (by decide +kernel)

def box17503_3_gram155 : Tree 11 := .split 2 0x53a882a5 1 8 (121256414159129) box17503_3_gram156 box17503_3_gram157
private theorem box17503_3_gram155_checked : box17503_3_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram154_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram155_run box17503_3_gram155_left_eq box17503_3_gram155_right_eq box17503_3_gram156_checked box17503_3_gram157_checked

private def box17503_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram154_right.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731803171a851a881a787a5a28575a182a1a25151a8518375a853a871a887a3a381))).map Grid.toRows)
private def box17503_3_gram158_run0 : Option (Grid 11) := box17503_3_gram158_run0Rows.map Grid.ofRows
private theorem box17503_3_gram158_run0_eq : (box17503_3_gram154_right.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731803171a851a881a787a5a28575a182a1a25151a8518375a853a871a887a3a381)) = box17503_3_gram158_run0 := by decide +kernel

private def box17503_3_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram158_run0.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731803171a851a881a787a5a28575a182a1))).map Grid.toRows)
private def box17503_3_gram158_run8 : Option (Grid 11) := box17503_3_gram158_run8Rows.map Grid.ofRows
private theorem box17503_3_gram158_run8_eq : (box17503_3_gram158_run0.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731803171a851a881a787a5a28575a182a1)) = box17503_3_gram158_run8 := by decide +kernel

private def box17503_3_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram158_run8.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731))).map Grid.toRows)
private def box17503_3_gram158_run16 : Option (Grid 11) := box17503_3_gram158_run16Rows.map Grid.ofRows
private theorem box17503_3_gram158_run16_eq : (box17503_3_gram158_run8.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731)) = box17503_3_gram158_run16 := by decide +kernel

private def box17503_3_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram158_run16.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a97470838173))).map Grid.toRows)
private def box17503_3_gram158_run24 : Option (Grid 11) := box17503_3_gram158_run24Rows.map Grid.ofRows
private theorem box17503_3_gram158_run24_eq : (box17503_3_gram158_run16.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a97470838173)) = box17503_3_gram158_run24 := by decide +kernel

private def box17503_3_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram158_run24.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187))).map Grid.toRows)
private def box17503_3_gram158_run32 : Option (Grid 11) := box17503_3_gram158_run32Rows.map Grid.ofRows
private theorem box17503_3_gram158_run32_eq : (box17503_3_gram158_run24.bind (run row17503Orientation.signs 8 0x92a192818271a251a92121a0a980a280827021a9a1875187)) = box17503_3_gram158_run32 := by decide +kernel

private def box17503_3_gram158_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram158_run32.bind (run row17503Orientation.signs 4 0x92a192818271a251))).map Grid.toRows)
private def box17503_3_gram158_run40 : Option (Grid 11) := box17503_3_gram158_run40Rows.map Grid.ofRows
private theorem box17503_3_gram158_run40_eq : (box17503_3_gram158_run32.bind (run row17503Orientation.signs 4 0x92a192818271a251)) = box17503_3_gram158_run40 := by decide +kernel

private theorem box17503_3_gram158_run : box17503_3_gram154_right.bind (run row17503Orientation.signs 44 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731803171a851a881a787a5a28575a182a1a25151a8518375a853a871a887a3a381) = box17503_3_gram158_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731803171a851a881a787a5a28575a182a1a25151a8518375a853a871a887a3a381 box17503_3_gram158_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731803171a851a881a787a5a28575a182a1 box17503_3_gram158_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731 box17503_3_gram158_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a97470838173 box17503_3_gram158_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x92a192818271a251a92121a0a980a280827021a9a1875187 box17503_3_gram158_run32_eq (box17503_3_gram158_run40_eq)))))

def box17503_3_gram158 : Tree 11 := .close 44 0x92a192818271a251a92121a0a980a280827021a9a1875187a0879276a285728591a4a9747083817387a175a174a182a197817481a0818731803171a851a881a787a5a28575a182a1a25151a8518375a853a871a887a3a381
private theorem box17503_3_gram158_checked : box17503_3_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram154_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram158_run (by decide +kernel)

def box17503_3_gram154 : Tree 11 := .split 3 0xa041408184a1 8 10 (-118754469714583) box17503_3_gram155 box17503_3_gram158
private theorem box17503_3_gram154_checked : box17503_3_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram153_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram154_run box17503_3_gram154_left_eq box17503_3_gram154_right_eq box17503_3_gram155_checked box17503_3_gram158_checked

private def box17503_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram153_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_3_gram159_run0 : Option (Grid 11) := box17503_3_gram159_run0Rows.map Grid.ofRows
private theorem box17503_3_gram159_run0_eq : (box17503_3_gram153_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram159_run0 := by decide +kernel

private theorem box17503_3_gram159_run : box17503_3_gram153_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram159_run0 :=
  box17503_3_gram159_run0_eq

private def box17503_3_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram159_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram159_left : Option (Grid 11) := box17503_3_gram159_leftRows.map Grid.ofRows
private theorem box17503_3_gram159_left_eq : splitChild? row17503Orientation.signs box17503_3_gram159_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram159_left := by decide +kernel

private def box17503_3_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram159_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram159_right : Option (Grid 11) := box17503_3_gram159_rightRows.map Grid.ofRows
private theorem box17503_3_gram159_right_eq : splitChild? row17503Orientation.signs box17503_3_gram159_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram159_right := by decide +kernel

private def box17503_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram159_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1))).map Grid.toRows)
private def box17503_3_gram160_run0 : Option (Grid 11) := box17503_3_gram160_run0Rows.map Grid.ofRows
private theorem box17503_3_gram160_run0_eq : (box17503_3_gram159_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1)) = box17503_3_gram160_run0 := by decide +kernel

private theorem box17503_3_gram160_run : box17503_3_gram159_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1) = box17503_3_gram160_run0 :=
  box17503_3_gram160_run0_eq

private def box17503_3_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram160_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram160_left : Option (Grid 11) := box17503_3_gram160_leftRows.map Grid.ofRows
private theorem box17503_3_gram160_left_eq : splitChild? row17503Orientation.signs box17503_3_gram160_run0 0 0 1 8 (121256414159129) false = box17503_3_gram160_left := by decide +kernel

private def box17503_3_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram160_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram160_right : Option (Grid 11) := box17503_3_gram160_rightRows.map Grid.ofRows
private theorem box17503_3_gram160_right_eq : splitChild? row17503Orientation.signs box17503_3_gram160_run0 0 0 1 8 (121256414159129) true = box17503_3_gram160_right := by decide +kernel

private def box17503_3_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram160_left.bind (run row17503Orientation.signs 8 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183708387a175a17481408184a075a851a887a3518384a1a381a081408187318031))).map Grid.toRows)
private def box17503_3_gram161_run0 : Option (Grid 11) := box17503_3_gram161_run0Rows.map Grid.ofRows
private theorem box17503_3_gram161_run0_eq : (box17503_3_gram160_left.bind (run row17503Orientation.signs 8 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183708387a175a17481408184a075a851a887a3518384a1a381a081408187318031)) = box17503_3_gram161_run0 := by decide +kernel

private def box17503_3_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram161_run0.bind (run row17503Orientation.signs 8 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183708387a175a17481408184a075a851a8))).map Grid.toRows)
private def box17503_3_gram161_run8 : Option (Grid 11) := box17503_3_gram161_run8Rows.map Grid.ofRows
private theorem box17503_3_gram161_run8_eq : (box17503_3_gram161_run0.bind (run row17503Orientation.signs 8 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183708387a175a17481408184a075a851a8)) = box17503_3_gram161_run8 := by decide +kernel

private def box17503_3_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram161_run8.bind (run row17503Orientation.signs 8 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183))).map Grid.toRows)
private def box17503_3_gram161_run16 : Option (Grid 11) := box17503_3_gram161_run16Rows.map Grid.ofRows
private theorem box17503_3_gram161_run16_eq : (box17503_3_gram161_run8.bind (run row17503Orientation.signs 8 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183)) = box17503_3_gram161_run16 := by decide +kernel

private def box17503_3_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram161_run16.bind (run row17503Orientation.signs 8 0x521021a950a8a0879276a28572859184a97450a275a174a197818271))).map Grid.toRows)
private def box17503_3_gram161_run24 : Option (Grid 11) := box17503_3_gram161_run24Rows.map Grid.ofRows
private theorem box17503_3_gram161_run24_eq : (box17503_3_gram161_run16.bind (run row17503Orientation.signs 8 0x521021a950a8a0879276a28572859184a97450a275a174a197818271)) = box17503_3_gram161_run24 := by decide +kernel

private def box17503_3_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram161_run24.bind (run row17503Orientation.signs 6 0x521021a950a8a0879276a285))).map Grid.toRows)
private def box17503_3_gram161_run32 : Option (Grid 11) := box17503_3_gram161_run32Rows.map Grid.ofRows
private theorem box17503_3_gram161_run32_eq : (box17503_3_gram161_run24.bind (run row17503Orientation.signs 6 0x521021a950a8a0879276a285)) = box17503_3_gram161_run32 := by decide +kernel

private theorem box17503_3_gram161_run : box17503_3_gram160_left.bind (run row17503Orientation.signs 38 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183708387a175a17481408184a075a851a887a3518384a1a381a081408187318031) = box17503_3_gram161_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183708387a175a17481408184a075a851a887a3518384a1a381a081408187318031 box17503_3_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183708387a175a17481408184a075a851a8 box17503_3_gram161_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183 box17503_3_gram161_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x521021a950a8a0879276a28572859184a97450a275a174a197818271 box17503_3_gram161_run24_eq (box17503_3_gram161_run32_eq))))

def box17503_3_gram161 : Tree 11 := .close 38 0x521021a950a8a0879276a28572859184a97450a275a174a197818271a2517251873184a05187a08791847183708387a175a17481408184a075a851a887a3518384a1a381a081408187318031
private theorem box17503_3_gram161_checked : box17503_3_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram160_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram161_run (by decide +kernel)

private def box17503_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram160_right.bind (run row17503Orientation.signs 3 0x51a851838031))).map Grid.toRows)
private def box17503_3_gram162_run0 : Option (Grid 11) := box17503_3_gram162_run0Rows.map Grid.ofRows
private theorem box17503_3_gram162_run0_eq : (box17503_3_gram160_right.bind (run row17503Orientation.signs 3 0x51a851838031)) = box17503_3_gram162_run0 := by decide +kernel

private theorem box17503_3_gram162_run : box17503_3_gram160_right.bind (run row17503Orientation.signs 3 0x51a851838031) = box17503_3_gram162_run0 :=
  box17503_3_gram162_run0_eq

private def box17503_3_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram162_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram162_left : Option (Grid 11) := box17503_3_gram162_leftRows.map Grid.ofRows
private theorem box17503_3_gram162_left_eq : splitChild? row17503Orientation.signs box17503_3_gram162_run0 0 0 1 10 (80163107474706) false = box17503_3_gram162_left := by decide +kernel

private def box17503_3_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram162_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram162_right : Option (Grid 11) := box17503_3_gram162_rightRows.map Grid.ofRows
private theorem box17503_3_gram162_right_eq : splitChild? row17503Orientation.signs box17503_3_gram162_run0 0 0 1 10 (80163107474706) true = box17503_3_gram162_right := by decide +kernel

private def box17503_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram162_left.bind (run row17503Orientation.signs 8 0x312021a99276a9749781a2517251518771a487a175a174a1748151a85187918487a375a184a1a381))).map Grid.toRows)
private def box17503_3_gram163_run0 : Option (Grid 11) := box17503_3_gram163_run0Rows.map Grid.ofRows
private theorem box17503_3_gram163_run0_eq : (box17503_3_gram162_left.bind (run row17503Orientation.signs 8 0x312021a99276a9749781a2517251518771a487a175a174a1748151a85187918487a375a184a1a381)) = box17503_3_gram163_run0 := by decide +kernel

private def box17503_3_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram163_run0.bind (run row17503Orientation.signs 8 0x312021a99276a9749781a2517251518771a487a175a174a1))).map Grid.toRows)
private def box17503_3_gram163_run8 : Option (Grid 11) := box17503_3_gram163_run8Rows.map Grid.ofRows
private theorem box17503_3_gram163_run8_eq : (box17503_3_gram163_run0.bind (run row17503Orientation.signs 8 0x312021a99276a9749781a2517251518771a487a175a174a1)) = box17503_3_gram163_run8 := by decide +kernel

private def box17503_3_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram163_run8.bind (run row17503Orientation.signs 4 0x312021a99276a974))).map Grid.toRows)
private def box17503_3_gram163_run16 : Option (Grid 11) := box17503_3_gram163_run16Rows.map Grid.ofRows
private theorem box17503_3_gram163_run16_eq : (box17503_3_gram163_run8.bind (run row17503Orientation.signs 4 0x312021a99276a974)) = box17503_3_gram163_run16 := by decide +kernel

private theorem box17503_3_gram163_run : box17503_3_gram162_left.bind (run row17503Orientation.signs 20 0x312021a99276a9749781a2517251518771a487a175a174a1748151a85187918487a375a184a1a381) = box17503_3_gram163_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312021a99276a9749781a2517251518771a487a175a174a1748151a85187918487a375a184a1a381 box17503_3_gram163_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a99276a9749781a2517251518771a487a175a174a1 box17503_3_gram163_run8_eq (box17503_3_gram163_run16_eq))

def box17503_3_gram163 : Tree 11 := .close 20 0x312021a99276a9749781a2517251518771a487a175a174a1748151a85187918487a375a184a1a381
private theorem box17503_3_gram163_checked : box17503_3_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram162_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram163_run (by decide +kernel)

private def box17503_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram162_right.bind (run row17503Orientation.signs 3 0x87a3a381a371))).map Grid.toRows)
private def box17503_3_gram164_run0 : Option (Grid 11) := box17503_3_gram164_run0Rows.map Grid.ofRows
private theorem box17503_3_gram164_run0_eq : (box17503_3_gram162_right.bind (run row17503Orientation.signs 3 0x87a3a381a371)) = box17503_3_gram164_run0 := by decide +kernel

private theorem box17503_3_gram164_run : box17503_3_gram162_right.bind (run row17503Orientation.signs 3 0x87a3a381a371) = box17503_3_gram164_run0 :=
  box17503_3_gram164_run0_eq

private def box17503_3_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram164_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram164_left : Option (Grid 11) := box17503_3_gram164_leftRows.map Grid.ofRows
private theorem box17503_3_gram164_left_eq : splitChild? row17503Orientation.signs box17503_3_gram164_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram164_left := by decide +kernel

private def box17503_3_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram164_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram164_right : Option (Grid 11) := box17503_3_gram164_rightRows.map Grid.ofRows
private theorem box17503_3_gram164_right_eq : splitChild? row17503Orientation.signs box17503_3_gram164_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram164_right := by decide +kernel

private def box17503_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram164_left.bind (run row17503Orientation.signs 8 0x321021a932a8927672a5a28582a021a0a98075a19781a251904151a8518782a5918487a184a1a081))).map Grid.toRows)
private def box17503_3_gram165_run0 : Option (Grid 11) := box17503_3_gram165_run0Rows.map Grid.ofRows
private theorem box17503_3_gram165_run0_eq : (box17503_3_gram164_left.bind (run row17503Orientation.signs 8 0x321021a932a8927672a5a28582a021a0a98075a19781a251904151a8518782a5918487a184a1a081)) = box17503_3_gram165_run0 := by decide +kernel

private def box17503_3_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram165_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927672a5a28582a021a0a98075a19781a251))).map Grid.toRows)
private def box17503_3_gram165_run8 : Option (Grid 11) := box17503_3_gram165_run8Rows.map Grid.ofRows
private theorem box17503_3_gram165_run8_eq : (box17503_3_gram165_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927672a5a28582a021a0a98075a19781a251)) = box17503_3_gram165_run8 := by decide +kernel

private def box17503_3_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram165_run8.bind (run row17503Orientation.signs 4 0x321021a932a89276))).map Grid.toRows)
private def box17503_3_gram165_run16 : Option (Grid 11) := box17503_3_gram165_run16Rows.map Grid.ofRows
private theorem box17503_3_gram165_run16_eq : (box17503_3_gram165_run8.bind (run row17503Orientation.signs 4 0x321021a932a89276)) = box17503_3_gram165_run16 := by decide +kernel

private theorem box17503_3_gram165_run : box17503_3_gram164_left.bind (run row17503Orientation.signs 20 0x321021a932a8927672a5a28582a021a0a98075a19781a251904151a8518782a5918487a184a1a081) = box17503_3_gram165_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321021a932a8927672a5a28582a021a0a98075a19781a251904151a8518782a5918487a184a1a081 box17503_3_gram165_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a8927672a5a28582a021a0a98075a19781a251 box17503_3_gram165_run8_eq (box17503_3_gram165_run16_eq))

def box17503_3_gram165 : Tree 11 := .close 20 0x321021a932a8927672a5a28582a021a0a98075a19781a251904151a8518782a5918487a184a1a081
private theorem box17503_3_gram165_checked : box17503_3_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram164_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram165_run (by decide +kernel)

private def box17503_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram164_right.bind (run row17503Orientation.signs 8 0x512021a951879276a2859184a97475a174a182a197817481a251725184a075a851a850a85187918487a184a140a1a081))).map Grid.toRows)
private def box17503_3_gram166_run0 : Option (Grid 11) := box17503_3_gram166_run0Rows.map Grid.ofRows
private theorem box17503_3_gram166_run0_eq : (box17503_3_gram164_right.bind (run row17503Orientation.signs 8 0x512021a951879276a2859184a97475a174a182a197817481a251725184a075a851a850a85187918487a184a140a1a081)) = box17503_3_gram166_run0 := by decide +kernel

private def box17503_3_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram166_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a2859184a97475a174a182a197817481a251725184a075a8))).map Grid.toRows)
private def box17503_3_gram166_run8 : Option (Grid 11) := box17503_3_gram166_run8Rows.map Grid.ofRows
private theorem box17503_3_gram166_run8_eq : (box17503_3_gram166_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a2859184a97475a174a182a197817481a251725184a075a8)) = box17503_3_gram166_run8 := by decide +kernel

private def box17503_3_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram166_run8.bind (run row17503Orientation.signs 8 0x512021a951879276a2859184a97475a1))).map Grid.toRows)
private def box17503_3_gram166_run16 : Option (Grid 11) := box17503_3_gram166_run16Rows.map Grid.ofRows
private theorem box17503_3_gram166_run16_eq : (box17503_3_gram166_run8.bind (run row17503Orientation.signs 8 0x512021a951879276a2859184a97475a1)) = box17503_3_gram166_run16 := by decide +kernel

private theorem box17503_3_gram166_run : box17503_3_gram164_right.bind (run row17503Orientation.signs 24 0x512021a951879276a2859184a97475a174a182a197817481a251725184a075a851a850a85187918487a184a140a1a081) = box17503_3_gram166_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x512021a951879276a2859184a97475a174a182a197817481a251725184a075a851a850a85187918487a184a140a1a081 box17503_3_gram166_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a951879276a2859184a97475a174a182a197817481a251725184a075a8 box17503_3_gram166_run8_eq (box17503_3_gram166_run16_eq))

def box17503_3_gram166 : Tree 11 := .close 24 0x512021a951879276a2859184a97475a174a182a197817481a251725184a075a851a850a85187918487a184a140a1a081
private theorem box17503_3_gram166_checked : box17503_3_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram164_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram166_run (by decide +kernel)

def box17503_3_gram164 : Tree 11 := .split 3 0x87a3a381a371 8 10 (-131618257127875) box17503_3_gram165 box17503_3_gram166
private theorem box17503_3_gram164_checked : box17503_3_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram162_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram164_run box17503_3_gram164_left_eq box17503_3_gram164_right_eq box17503_3_gram165_checked box17503_3_gram166_checked

def box17503_3_gram162 : Tree 11 := .split 3 0x51a851838031 1 10 (80163107474706) box17503_3_gram163 box17503_3_gram164
private theorem box17503_3_gram162_checked : box17503_3_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram160_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram162_run box17503_3_gram162_left_eq box17503_3_gram162_right_eq box17503_3_gram163_checked box17503_3_gram164_checked

def box17503_3_gram160 : Tree 11 := .split 6 0xa041408175a853a882a584a1 1 8 (121256414159129) box17503_3_gram161 box17503_3_gram162
private theorem box17503_3_gram160_checked : box17503_3_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram159_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram160_run box17503_3_gram160_left_eq box17503_3_gram160_right_eq box17503_3_gram161_checked box17503_3_gram162_checked

private def box17503_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram159_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_3_gram167_run0 : Option (Grid 11) := box17503_3_gram167_run0Rows.map Grid.ofRows
private theorem box17503_3_gram167_run0_eq : (box17503_3_gram159_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_3_gram167_run0 := by decide +kernel

private theorem box17503_3_gram167_run : box17503_3_gram159_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_3_gram167_run0 :=
  box17503_3_gram167_run0_eq

private def box17503_3_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram167_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram167_left : Option (Grid 11) := box17503_3_gram167_leftRows.map Grid.ofRows
private theorem box17503_3_gram167_left_eq : splitChild? row17503Orientation.signs box17503_3_gram167_run0 0 0 1 8 (121256414159129) false = box17503_3_gram167_left := by decide +kernel

private def box17503_3_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram167_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram167_right : Option (Grid 11) := box17503_3_gram167_rightRows.map Grid.ofRows
private theorem box17503_3_gram167_right_eq : splitChild? row17503Orientation.signs box17503_3_gram167_run0 0 0 1 8 (121256414159129) true = box17503_3_gram167_right := by decide +kernel

private def box17503_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram167_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_3_gram168_run0 : Option (Grid 11) := box17503_3_gram168_run0Rows.map Grid.ofRows
private theorem box17503_3_gram168_run0_eq : (box17503_3_gram167_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_3_gram168_run0 := by decide +kernel

private theorem box17503_3_gram168_run : box17503_3_gram167_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_3_gram168_run0 :=
  box17503_3_gram168_run0_eq

def box17503_3_gram168 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_3_gram168_checked : box17503_3_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram167_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram168_run (by decide +kernel)

private def box17503_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram167_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031))).map Grid.toRows)
private def box17503_3_gram169_run0 : Option (Grid 11) := box17503_3_gram169_run0Rows.map Grid.ofRows
private theorem box17503_3_gram169_run0_eq : (box17503_3_gram167_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031)) = box17503_3_gram169_run0 := by decide +kernel

private def box17503_3_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram169_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a85187a087918471835183708387a14081))).map Grid.toRows)
private def box17503_3_gram169_run8 : Option (Grid 11) := box17503_3_gram169_run8Rows.map Grid.ofRows
private theorem box17503_3_gram169_run8_eq : (box17503_3_gram169_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a85187a087918471835183708387a14081)) = box17503_3_gram169_run8 := by decide +kernel

private def box17503_3_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram169_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a8))).map Grid.toRows)
private def box17503_3_gram169_run16 : Option (Grid 11) := box17503_3_gram169_run16Rows.map Grid.ofRows
private theorem box17503_3_gram169_run16_eq : (box17503_3_gram169_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a8)) = box17503_3_gram169_run16 := by decide +kernel

private def box17503_3_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram169_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a1))).map Grid.toRows)
private def box17503_3_gram169_run24 : Option (Grid 11) := box17503_3_gram169_run24Rows.map Grid.ofRows
private theorem box17503_3_gram169_run24_eq : (box17503_3_gram169_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a1)) = box17503_3_gram169_run24 := by decide +kernel

private def box17503_3_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram169_run24.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187))).map Grid.toRows)
private def box17503_3_gram169_run32 : Option (Grid 11) := box17503_3_gram169_run32Rows.map Grid.ofRows
private theorem box17503_3_gram169_run32_eq : (box17503_3_gram169_run24.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a950a85187)) = box17503_3_gram169_run32 := by decide +kernel

private theorem box17503_3_gram169_run : box17503_3_gram167_right.bind (run row17503Orientation.signs 40 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031) = box17503_3_gram169_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031 box17503_3_gram169_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a85187a087918471835183708387a14081 box17503_3_gram169_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a8 box17503_3_gram169_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a1 box17503_3_gram169_run24_eq (box17503_3_gram169_run32_eq))))

def box17503_3_gram169 : Tree 11 := .close 40 0xa52121305120a210321021a950a85187a0879276a2859184a97475a174a182a197817481a2517251873184a075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031
private theorem box17503_3_gram169_checked : box17503_3_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram167_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram169_run (by decide +kernel)

def box17503_3_gram167 : Tree 11 := .split 3 0xa041408184a1 1 8 (121256414159129) box17503_3_gram168 box17503_3_gram169
private theorem box17503_3_gram167_checked : box17503_3_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram159_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram167_run box17503_3_gram167_left_eq box17503_3_gram167_right_eq box17503_3_gram168_checked box17503_3_gram169_checked

def box17503_3_gram159 : Tree 11 := .split 1 0xa371 8 10 (-118754469714583) box17503_3_gram160 box17503_3_gram167
private theorem box17503_3_gram159_checked : box17503_3_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram153_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram159_run box17503_3_gram159_left_eq box17503_3_gram159_right_eq box17503_3_gram160_checked box17503_3_gram167_checked

def box17503_3_gram153 : Tree 11 := .split 2 0x40314381 1 10 (67299320061414) box17503_3_gram154 box17503_3_gram159
theorem box17503_3_gram153_checked : box17503_3_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram152_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram153_run box17503_3_gram153_left_eq box17503_3_gram153_right_eq box17503_3_gram154_checked box17503_3_gram159_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
