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
private theorem box17503_6_gram1016_run : box17503_6_gram1015_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1015_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1015_left

private def box17503_6_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1015_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1016_left : Option (Grid 11) := box17503_6_gram1016_leftRows.map Grid.ofRows
private theorem box17503_6_gram1016_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1015_left 0 0 1 8 (172583114980650) false = box17503_6_gram1016_left := by decide +kernel

private def box17503_6_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1015_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1016_right : Option (Grid 11) := box17503_6_gram1016_rightRows.map Grid.ofRows
private theorem box17503_6_gram1016_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1015_left 0 0 1 8 (172583114980650) true = box17503_6_gram1016_right := by decide +kernel

private def box17503_6_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1016_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_6_gram1017_run0 : Option (Grid 11) := box17503_6_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1017_run0_eq : (box17503_6_gram1016_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_6_gram1017_run0 := by decide +kernel

private theorem box17503_6_gram1017_run : box17503_6_gram1016_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_6_gram1017_run0 :=
  box17503_6_gram1017_run0_eq

private def box17503_6_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1017_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram1017_left : Option (Grid 11) := box17503_6_gram1017_leftRows.map Grid.ofRows
private theorem box17503_6_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1017_run0 0 0 1 10 (133628207861626) false = box17503_6_gram1017_left := by decide +kernel

private def box17503_6_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1017_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram1017_right : Option (Grid 11) := box17503_6_gram1017_rightRows.map Grid.ofRows
private theorem box17503_6_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1017_run0 0 0 1 10 (133628207861626) true = box17503_6_gram1017_right := by decide +kernel

private def box17503_6_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1017_left.bind (run row17503Orientation.signs 8 0xa941918393819183938154a1904151a8918484a140a1a081a371))).map Grid.toRows)
private def box17503_6_gram1018_run0 : Option (Grid 11) := box17503_6_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1018_run0_eq : (box17503_6_gram1017_left.bind (run row17503Orientation.signs 8 0xa941918393819183938154a1904151a8918484a140a1a081a371)) = box17503_6_gram1018_run0 := by decide +kernel

private def box17503_6_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1018_run0.bind (run row17503Orientation.signs 5 0xa9419183938191839381))).map Grid.toRows)
private def box17503_6_gram1018_run8 : Option (Grid 11) := box17503_6_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1018_run8_eq : (box17503_6_gram1018_run0.bind (run row17503Orientation.signs 5 0xa9419183938191839381)) = box17503_6_gram1018_run8 := by decide +kernel

private theorem box17503_6_gram1018_run : box17503_6_gram1017_left.bind (run row17503Orientation.signs 13 0xa941918393819183938154a1904151a8918484a140a1a081a371) = box17503_6_gram1018_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa941918393819183938154a1904151a8918484a140a1a081a371 box17503_6_gram1018_run0_eq (box17503_6_gram1018_run8_eq)

private def box17503_6_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1018_run8 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1018_left : Option (Grid 11) := box17503_6_gram1018_leftRows.map Grid.ofRows
private theorem box17503_6_gram1018_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1018_run8 0 0 8 10 (-31870477412520) false = box17503_6_gram1018_left := by decide +kernel

private def box17503_6_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1018_run8 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1018_right : Option (Grid 11) := box17503_6_gram1018_rightRows.map Grid.ofRows
private theorem box17503_6_gram1018_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1018_run8 0 0 8 10 (-31870477412520) true = box17503_6_gram1018_right := by decide +kernel

private def box17503_6_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1018_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276a285728582a0a285978182a0a08787a175a174a17451a25175a851a887a3a381))).map Grid.toRows)
private def box17503_6_gram1019_run0 : Option (Grid 11) := box17503_6_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1019_run0_eq : (box17503_6_gram1018_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276a285728582a0a285978182a0a08787a175a174a17451a25175a851a887a3a381)) = box17503_6_gram1019_run0 := by decide +kernel

private def box17503_6_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1019_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276a285728582a0a285978182a0a08787a1))).map Grid.toRows)
private def box17503_6_gram1019_run8 : Option (Grid 11) := box17503_6_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1019_run8_eq : (box17503_6_gram1019_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276a285728582a0a285978182a0a08787a1)) = box17503_6_gram1019_run8 := by decide +kernel

private def box17503_6_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1019_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276))).map Grid.toRows)
private def box17503_6_gram1019_run16 : Option (Grid 11) := box17503_6_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1019_run16_eq : (box17503_6_gram1019_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276)) = box17503_6_gram1019_run16 := by decide +kernel

private def box17503_6_gram1019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1019_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276a28597a491a4))).map Grid.toRows)
private def box17503_6_gram1019_run24 : Option (Grid 11) := box17503_6_gram1019_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1019_run24_eq : (box17503_6_gram1019_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276a28597a491a4)) = box17503_6_gram1019_run24 := by decide +kernel

private theorem box17503_6_gram1019_run : box17503_6_gram1018_left.bind (run row17503Orientation.signs 31 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276a285728582a0a285978182a0a08787a175a174a17451a25175a851a887a3a381) = box17503_6_gram1019_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276a285728582a0a285978182a0a08787a175a174a17451a25175a851a887a3a381 box17503_6_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276a285728582a0a285978182a0a08787a1 box17503_6_gram1019_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276 box17503_6_gram1019_run16_eq (box17503_6_gram1019_run24_eq)))

def box17503_6_gram1019 : Tree 11 := .close 31 0x21a7219772969276a28597a491a4a98292a1725182a021a0a28582a09276a285728582a0a285978182a0a08787a175a174a17451a25175a851a887a3a381
private theorem box17503_6_gram1019_checked : box17503_6_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1018_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1019_run (by decide +kernel)

private def box17503_6_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1018_right.bind (run row17503Orientation.signs 8 0x8094905292a121a095809276a2857285908475a140a1978182a071a850a8a08787a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram1020_run0 : Option (Grid 11) := box17503_6_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1020_run0_eq : (box17503_6_gram1018_right.bind (run row17503Orientation.signs 8 0x8094905292a121a095809276a2857285908475a140a1978182a071a850a8a08787a1a25151a8918487a384a1a381a081)) = box17503_6_gram1020_run0 := by decide +kernel

private def box17503_6_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1020_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a095809276a2857285908475a140a1978182a071a850a8a087))).map Grid.toRows)
private def box17503_6_gram1020_run8 : Option (Grid 11) := box17503_6_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1020_run8_eq : (box17503_6_gram1020_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a095809276a2857285908475a140a1978182a071a850a8a087)) = box17503_6_gram1020_run8 := by decide +kernel

private def box17503_6_gram1020_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1020_run8.bind (run row17503Orientation.signs 8 0x8094905292a121a095809276a2857285))).map Grid.toRows)
private def box17503_6_gram1020_run16 : Option (Grid 11) := box17503_6_gram1020_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1020_run16_eq : (box17503_6_gram1020_run8.bind (run row17503Orientation.signs 8 0x8094905292a121a095809276a2857285)) = box17503_6_gram1020_run16 := by decide +kernel

private theorem box17503_6_gram1020_run : box17503_6_gram1018_right.bind (run row17503Orientation.signs 24 0x8094905292a121a095809276a2857285908475a140a1978182a071a850a8a08787a1a25151a8918487a384a1a381a081) = box17503_6_gram1020_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a121a095809276a2857285908475a140a1978182a071a850a8a08787a1a25151a8918487a384a1a381a081 box17503_6_gram1020_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a121a095809276a2857285908475a140a1978182a071a850a8a087 box17503_6_gram1020_run8_eq (box17503_6_gram1020_run16_eq))

def box17503_6_gram1020 : Tree 11 := .close 24 0x8094905292a121a095809276a2857285908475a140a1978182a071a850a8a08787a1a25151a8918487a384a1a381a081
private theorem box17503_6_gram1020_checked : box17503_6_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1018_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1020_run (by decide +kernel)

def box17503_6_gram1018 : Tree 11 := .split 13 0xa941918393819183938154a1904151a8918484a140a1a081a371 8 10 (-31870477412520) box17503_6_gram1019 box17503_6_gram1020
private theorem box17503_6_gram1018_checked : box17503_6_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1017_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1018_run box17503_6_gram1018_left_eq box17503_6_gram1018_right_eq box17503_6_gram1019_checked box17503_6_gram1020_checked

private def box17503_6_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1017_right.bind (run row17503Orientation.signs 3 0x904140a1a041))).map Grid.toRows)
private def box17503_6_gram1021_run0 : Option (Grid 11) := box17503_6_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1021_run0_eq : (box17503_6_gram1017_right.bind (run row17503Orientation.signs 3 0x904140a1a041)) = box17503_6_gram1021_run0 := by decide +kernel

private theorem box17503_6_gram1021_run : box17503_6_gram1017_right.bind (run row17503Orientation.signs 3 0x904140a1a041) = box17503_6_gram1021_run0 :=
  box17503_6_gram1021_run0_eq

private def box17503_6_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1021_run0 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1021_left : Option (Grid 11) := box17503_6_gram1021_leftRows.map Grid.ofRows
private theorem box17503_6_gram1021_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1021_run0 0 0 8 10 (-31870477412520) false = box17503_6_gram1021_left := by decide +kernel

private def box17503_6_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1021_run0 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1021_right : Option (Grid 11) := box17503_6_gram1021_rightRows.map Grid.ofRows
private theorem box17503_6_gram1021_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1021_run0 0 0 8 10 (-31870477412520) true = box17503_6_gram1021_right := by decide +kernel

private def box17503_6_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1021_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_6_gram1022_run0 : Option (Grid 11) := box17503_6_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1022_run0_eq : (box17503_6_gram1021_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_6_gram1022_run0 := by decide +kernel

private def box17503_6_gram1022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1022_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_6_gram1022_run8 : Option (Grid 11) := box17503_6_gram1022_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1022_run8_eq : (box17503_6_gram1022_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_6_gram1022_run8 := by decide +kernel

private theorem box17503_6_gram1022_run : box17503_6_gram1021_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_6_gram1022_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a25151a8 box17503_6_gram1022_run0_eq (box17503_6_gram1022_run8_eq)

private def box17503_6_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1022_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1022_left : Option (Grid 11) := box17503_6_gram1022_leftRows.map Grid.ofRows
private theorem box17503_6_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1022_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1022_left := by decide +kernel

private def box17503_6_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1022_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1022_right : Option (Grid 11) := box17503_6_gram1022_rightRows.map Grid.ofRows
private theorem box17503_6_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1022_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1022_right := by decide +kernel

private def box17503_6_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1022_left.bind (run row17503Orientation.signs 8 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a197819381438184a082a042a053a851a850a89184908487a3918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram1023_run0 : Option (Grid 11) := box17503_6_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1023_run0_eq : (box17503_6_gram1022_left.bind (run row17503Orientation.signs 8 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a197819381438184a082a042a053a851a850a89184908487a3918384a140a1a3819381a0818031)) = box17503_6_gram1023_run0 := by decide +kernel

private def box17503_6_gram1023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1023_run0.bind (run row17503Orientation.signs 8 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a197819381438184a082a042a053a851a850a891849084))).map Grid.toRows)
private def box17503_6_gram1023_run8 : Option (Grid 11) := box17503_6_gram1023_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1023_run8_eq : (box17503_6_gram1023_run0.bind (run row17503Orientation.signs 8 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a197819381438184a082a042a053a851a850a891849084)) = box17503_6_gram1023_run8 := by decide +kernel

private def box17503_6_gram1023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1023_run8.bind (run row17503Orientation.signs 8 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a1978193814381))).map Grid.toRows)
private def box17503_6_gram1023_run16 : Option (Grid 11) := box17503_6_gram1023_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1023_run16_eq : (box17503_6_gram1023_run8.bind (run row17503Orientation.signs 8 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a1978193814381)) = box17503_6_gram1023_run16 := by decide +kernel

private def box17503_6_gram1023_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1023_run16.bind (run row17503Orientation.signs 8 0x905495435092958293729762905290814081725182a021a0324075a842987296))).map Grid.toRows)
private def box17503_6_gram1023_run24 : Option (Grid 11) := box17503_6_gram1023_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1023_run24_eq : (box17503_6_gram1023_run16.bind (run row17503Orientation.signs 8 0x905495435092958293729762905290814081725182a021a0324075a842987296)) = box17503_6_gram1023_run24 := by decide +kernel

private def box17503_6_gram1023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1023_run24.bind (run row17503Orientation.signs 8 0x90549543509295829372976290529081))).map Grid.toRows)
private def box17503_6_gram1023_run32 : Option (Grid 11) := box17503_6_gram1023_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1023_run32_eq : (box17503_6_gram1023_run24.bind (run row17503Orientation.signs 8 0x90549543509295829372976290529081)) = box17503_6_gram1023_run32 := by decide +kernel

private theorem box17503_6_gram1023_run : box17503_6_gram1022_left.bind (run row17503Orientation.signs 40 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a197819381438184a082a042a053a851a850a89184908487a3918384a140a1a3819381a0818031) = box17503_6_gram1023_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a197819381438184a082a042a053a851a850a89184908487a3918384a140a1a3819381a0818031 box17503_6_gram1023_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a197819381438184a082a042a053a851a850a891849084 box17503_6_gram1023_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a1978193814381 box17503_6_gram1023_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x905495435092958293729762905290814081725182a021a0324075a842987296 box17503_6_gram1023_run24_eq (box17503_6_gram1023_run32_eq))))

def box17503_6_gram1023 : Tree 11 := .close 40 0x905495435092958293729762905290814081725182a021a0324075a842987296a2859285954387a154a197819381438184a082a042a053a851a850a89184908487a3918384a140a1a3819381a0818031
private theorem box17503_6_gram1023_checked : box17503_6_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1022_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1023_run (by decide +kernel)

private def box17503_6_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1022_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1024_run0 : Option (Grid 11) := box17503_6_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1024_run0_eq : (box17503_6_gram1022_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_6_gram1024_run0 := by decide +kernel

private def box17503_6_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1024_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_6_gram1024_run8 : Option (Grid 11) := box17503_6_gram1024_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1024_run8_eq : (box17503_6_gram1024_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_6_gram1024_run8 := by decide +kernel

private def box17503_6_gram1024_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1024_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram1024_run16 : Option (Grid 11) := box17503_6_gram1024_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1024_run16_eq : (box17503_6_gram1024_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram1024_run16 := by decide +kernel

private theorem box17503_6_gram1024_run : box17503_6_gram1022_right.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_6_gram1024_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_6_gram1024_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_6_gram1024_run8_eq (box17503_6_gram1024_run16_eq))

def box17503_6_gram1024 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_6_gram1024_checked : box17503_6_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1022_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1024_run (by decide +kernel)

def box17503_6_gram1022 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (160261277774816) box17503_6_gram1023 box17503_6_gram1024
private theorem box17503_6_gram1022_checked : box17503_6_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1021_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1022_run box17503_6_gram1022_left_eq box17503_6_gram1022_right_eq box17503_6_gram1023_checked box17503_6_gram1024_checked

private def box17503_6_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1021_right.bind (run row17503Orientation.signs 8 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_6_gram1025_run0 : Option (Grid 11) := box17503_6_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1025_run0_eq : (box17503_6_gram1021_right.bind (run row17503Orientation.signs 8 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25153a851a8918484a1a381a081)) = box17503_6_gram1025_run0 := by decide +kernel

private def box17503_6_gram1025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1025_run0.bind (run row17503Orientation.signs 8 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a1))).map Grid.toRows)
private def box17503_6_gram1025_run8 : Option (Grid 11) := box17503_6_gram1025_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1025_run8_eq : (box17503_6_gram1025_run0.bind (run row17503Orientation.signs 8 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a1)) = box17503_6_gram1025_run8 := by decide +kernel

private def box17503_6_gram1025_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1025_run8.bind (run row17503Orientation.signs 8 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_6_gram1025_run16 : Option (Grid 11) := box17503_6_gram1025_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1025_run16_eq : (box17503_6_gram1025_run8.bind (run row17503Orientation.signs 8 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_6_gram1025_run16 := by decide +kernel

private def box17503_6_gram1025_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1025_run16.bind (run row17503Orientation.signs 4 0xa285918382a0a285))).map Grid.toRows)
private def box17503_6_gram1025_run24 : Option (Grid 11) := box17503_6_gram1025_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1025_run24_eq : (box17503_6_gram1025_run16.bind (run row17503Orientation.signs 4 0xa285918382a0a285)) = box17503_6_gram1025_run24 := by decide +kernel

private theorem box17503_6_gram1025_run : box17503_6_gram1021_right.bind (run row17503Orientation.signs 28 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25153a851a8918484a1a381a081) = box17503_6_gram1025_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25153a851a8918484a1a381a081 box17503_6_gram1025_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a1 box17503_6_gram1025_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a285 box17503_6_gram1025_run16_eq (box17503_6_gram1025_run24_eq)))

private def box17503_6_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1025_run24 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1025_left : Option (Grid 11) := box17503_6_gram1025_leftRows.map Grid.ofRows
private theorem box17503_6_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1025_run24 0 0 1 8 (160261277774816) false = box17503_6_gram1025_left := by decide +kernel

private def box17503_6_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1025_run24 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1025_right : Option (Grid 11) := box17503_6_gram1025_rightRows.map Grid.ofRows
private theorem box17503_6_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1025_run24 0 0 1 8 (160261277774816) true = box17503_6_gram1025_right := by decide +kernel

private def box17503_6_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1025_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a870a84298a2859285918487a3954384a1a3814381a0814081a941803182a042a0))).map Grid.toRows)
private def box17503_6_gram1026_run0 : Option (Grid 11) := box17503_6_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1026_run0_eq : (box17503_6_gram1025_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a870a84298a2859285918487a3954384a1a3814381a0814081a941803182a042a0)) = box17503_6_gram1026_run0 := by decide +kernel

private def box17503_6_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1026_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a870a84298a2859285918487a3954384a1))).map Grid.toRows)
private def box17503_6_gram1026_run8 : Option (Grid 11) := box17503_6_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1026_run8_eq : (box17503_6_gram1026_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a870a84298a2859285918487a3954384a1)) = box17503_6_gram1026_run8 := by decide +kernel

private def box17503_6_gram1026_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1026_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a8))).map Grid.toRows)
private def box17503_6_gram1026_run16 : Option (Grid 11) := box17503_6_gram1026_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1026_run16_eq : (box17503_6_gram1026_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a8)) = box17503_6_gram1026_run16 := by decide +kernel

private def box17503_6_gram1026_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1026_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a19231))).map Grid.toRows)
private def box17503_6_gram1026_run24 : Option (Grid 11) := box17503_6_gram1026_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1026_run24_eq : (box17503_6_gram1026_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a19231)) = box17503_6_gram1026_run24 := by decide +kernel

private def box17503_6_gram1026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1026_run24.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285))).map Grid.toRows)
private def box17503_6_gram1026_run32 : Option (Grid 11) := box17503_6_gram1026_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1026_run32_eq : (box17503_6_gram1026_run24.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285)) = box17503_6_gram1026_run32 := by decide +kernel

private theorem box17503_6_gram1026_run : box17503_6_gram1025_left.bind (run row17503Orientation.signs 40 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a870a84298a2859285918487a3954384a1a3814381a0814081a941803182a042a0) = box17503_6_gram1026_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a870a84298a2859285918487a3954384a1a3814381a0814081a941803182a042a0 box17503_6_gram1026_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a870a84298a2859285918487a3954384a1 box17503_6_gram1026_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a8 box17503_6_gram1026_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a19231 box17503_6_gram1026_run24_eq (box17503_6_gram1026_run32_eq))))

def box17503_6_gram1026 : Tree 11 := .close 40 0x429882a742a772969276a2859285728597a49543a98287a175a174a154a1923184a082a021a03240743075a893a851a870a84298a2859285918487a3954384a1a3814381a0814081a941803182a042a0
private theorem box17503_6_gram1026_checked : box17503_6_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1025_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1026_run (by decide +kernel)

private def box17503_6_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1025_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285954354a1938143814081a94182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1027_run0 : Option (Grid 11) := box17503_6_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1027_run0_eq : (box17503_6_gram1025_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285954354a1938143814081a94182a053a851a850a89184918384a1a381a0818031)) = box17503_6_gram1027_run0 := by decide +kernel

private def box17503_6_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1027_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285954354a1938143814081a94182a053a8))).map Grid.toRows)
private def box17503_6_gram1027_run8 : Option (Grid 11) := box17503_6_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1027_run8_eq : (box17503_6_gram1027_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285954354a1938143814081a94182a053a8)) = box17503_6_gram1027_run8 := by decide +kernel

private def box17503_6_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1027_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285))).map Grid.toRows)
private def box17503_6_gram1027_run16 : Option (Grid 11) := box17503_6_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1027_run16_eq : (box17503_6_gram1027_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285)) = box17503_6_gram1027_run16 := by decide +kernel

private theorem box17503_6_gram1027_run : box17503_6_gram1025_right.bind (run row17503Orientation.signs 21 0x8094905292a8a2859285954354a1938143814081a94182a053a851a850a89184918384a1a381a0818031) = box17503_6_gram1027_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a8a2859285954354a1938143814081a94182a053a851a850a89184918384a1a381a0818031 box17503_6_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a8a2859285954354a1938143814081a94182a053a8 box17503_6_gram1027_run8_eq (box17503_6_gram1027_run16_eq))

def box17503_6_gram1027 : Tree 11 := .close 21 0x8094905292a8a2859285954354a1938143814081a94182a053a851a850a89184918384a1a381a0818031
private theorem box17503_6_gram1027_checked : box17503_6_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1025_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1027_run (by decide +kernel)

def box17503_6_gram1025 : Tree 11 := .split 28 0xa285918382a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25153a851a8918484a1a381a081 1 8 (160261277774816) box17503_6_gram1026 box17503_6_gram1027
private theorem box17503_6_gram1025_checked : box17503_6_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1021_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1025_run box17503_6_gram1025_left_eq box17503_6_gram1025_right_eq box17503_6_gram1026_checked box17503_6_gram1027_checked

def box17503_6_gram1021 : Tree 11 := .split 3 0x904140a1a041 8 10 (-31870477412520) box17503_6_gram1022 box17503_6_gram1025
private theorem box17503_6_gram1021_checked : box17503_6_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1017_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1021_run box17503_6_gram1021_left_eq box17503_6_gram1021_right_eq box17503_6_gram1022_checked box17503_6_gram1025_checked

def box17503_6_gram1017 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (133628207861626) box17503_6_gram1018 box17503_6_gram1021
private theorem box17503_6_gram1017_checked : box17503_6_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1016_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1017_run box17503_6_gram1017_left_eq box17503_6_gram1017_right_eq box17503_6_gram1018_checked box17503_6_gram1021_checked

private def box17503_6_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1016_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938191838431))).map Grid.toRows)
private def box17503_6_gram1028_run0 : Option (Grid 11) := box17503_6_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1028_run0_eq : (box17503_6_gram1016_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938191838431)) = box17503_6_gram1028_run0 := by decide +kernel

private def box17503_6_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1028_run0.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_6_gram1028_run8 : Option (Grid 11) := box17503_6_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1028_run8_eq : (box17503_6_gram1028_run0.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_6_gram1028_run8 := by decide +kernel

private theorem box17503_6_gram1028_run : box17503_6_gram1016_right.bind (run row17503Orientation.signs 10 0x9183938191839381918393819183938191838431) = box17503_6_gram1028_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9183938191839381918393819183938191838431 box17503_6_gram1028_run0_eq (box17503_6_gram1028_run8_eq)

private def box17503_6_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1028_run8 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram1028_left : Option (Grid 11) := box17503_6_gram1028_leftRows.map Grid.ofRows
private theorem box17503_6_gram1028_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1028_run8 0 0 1 10 (133628207861626) false = box17503_6_gram1028_left := by decide +kernel

private def box17503_6_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1028_run8 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram1028_right : Option (Grid 11) := box17503_6_gram1028_rightRows.map Grid.ofRows
private theorem box17503_6_gram1028_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1028_run8 0 0 1 10 (133628207861626) true = box17503_6_gram1028_right := by decide +kernel

private def box17503_6_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1028_left.bind (run row17503Orientation.signs 5 0xa941903191839381a371))).map Grid.toRows)
private def box17503_6_gram1029_run0 : Option (Grid 11) := box17503_6_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1029_run0_eq : (box17503_6_gram1028_left.bind (run row17503Orientation.signs 5 0xa941903191839381a371)) = box17503_6_gram1029_run0 := by decide +kernel

private theorem box17503_6_gram1029_run : box17503_6_gram1028_left.bind (run row17503Orientation.signs 5 0xa941903191839381a371) = box17503_6_gram1029_run0 :=
  box17503_6_gram1029_run0_eq

private def box17503_6_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1029_run0 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1029_left : Option (Grid 11) := box17503_6_gram1029_leftRows.map Grid.ofRows
private theorem box17503_6_gram1029_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1029_run0 0 0 8 10 (-31870477412520) false = box17503_6_gram1029_left := by decide +kernel

private def box17503_6_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1029_run0 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1029_right : Option (Grid 11) := box17503_6_gram1029_rightRows.map Grid.ofRows
private theorem box17503_6_gram1029_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1029_run0 0 0 8 10 (-31870477412520) true = box17503_6_gram1029_right := by decide +kernel

private def box17503_6_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1029_left.bind (run row17503Orientation.signs 3 0x87a575a151a8))).map Grid.toRows)
private def box17503_6_gram1030_run0 : Option (Grid 11) := box17503_6_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1030_run0_eq : (box17503_6_gram1029_left.bind (run row17503Orientation.signs 3 0x87a575a151a8)) = box17503_6_gram1030_run0 := by decide +kernel

private theorem box17503_6_gram1030_run : box17503_6_gram1029_left.bind (run row17503Orientation.signs 3 0x87a575a151a8) = box17503_6_gram1030_run0 :=
  box17503_6_gram1030_run0_eq

private def box17503_6_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1030_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1030_left : Option (Grid 11) := box17503_6_gram1030_leftRows.map Grid.ofRows
private theorem box17503_6_gram1030_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1030_run0 0 0 1 8 (184904952186484) false = box17503_6_gram1030_left := by decide +kernel

private def box17503_6_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1030_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1030_right : Option (Grid 11) := box17503_6_gram1030_rightRows.map Grid.ofRows
private theorem box17503_6_gram1030_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1030_run0 0 0 1 8 (184904952186484) true = box17503_6_gram1030_right := by decide +kernel

private def box17503_6_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1030_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a94182a0918375a154a14381a25193a853a851a8918487a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram1031_run0 : Option (Grid 11) := box17503_6_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1031_run0_eq : (box17503_6_gram1030_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a94182a0918375a154a14381a25193a853a851a8918487a184a1a3819381a0818031)) = box17503_6_gram1031_run0 := by decide +kernel

private def box17503_6_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1031_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a94182a0918375a154a14381a25193a853a8))).map Grid.toRows)
private def box17503_6_gram1031_run8 : Option (Grid 11) := box17503_6_gram1031_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1031_run8_eq : (box17503_6_gram1031_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a94182a0918375a154a14381a25193a853a8)) = box17503_6_gram1031_run8 := by decide +kernel

private def box17503_6_gram1031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1031_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a941))).map Grid.toRows)
private def box17503_6_gram1031_run16 : Option (Grid 11) := box17503_6_gram1031_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1031_run16_eq : (box17503_6_gram1031_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a941)) = box17503_6_gram1031_run16 := by decide +kernel

private def box17503_6_gram1031_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1031_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a0))).map Grid.toRows)
private def box17503_6_gram1031_run24 : Option (Grid 11) := box17503_6_gram1031_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1031_run24_eq : (box17503_6_gram1031_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a0)) = box17503_6_gram1031_run24 := by decide +kernel

private def box17503_6_gram1031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1031_run24.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_6_gram1031_run32 : Option (Grid 11) := box17503_6_gram1031_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1031_run32_eq : (box17503_6_gram1031_run24.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_6_gram1031_run32 := by decide +kernel

private theorem box17503_6_gram1031_run : box17503_6_gram1030_left.bind (run row17503Orientation.signs 34 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a94182a0918375a154a14381a25193a853a851a8918487a184a1a3819381a0818031) = box17503_6_gram1031_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a94182a0918375a154a14381a25193a853a851a8918487a184a1a3819381a0818031 box17503_6_gram1031_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a94182a0918375a154a14381a25193a853a8 box17503_6_gram1031_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a941 box17503_6_gram1031_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a28592859762725182a021a0 box17503_6_gram1031_run24_eq (box17503_6_gram1031_run32_eq))))

def box17503_6_gram1031 : Tree 11 := .close 34 0x21a7219772969276a28592859762725182a021a097a87296a2859285954397a19781a94182a0918375a154a14381a25193a853a851a8918487a184a1a3819381a0818031
private theorem box17503_6_gram1031_checked : box17503_6_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1030_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1031_run (by decide +kernel)

private def box17503_6_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1030_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram1032_run0 : Option (Grid 11) := box17503_6_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run0_eq : (box17503_6_gram1030_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_6_gram1032_run0 := by decide +kernel

private def box17503_6_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1032_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a14381a251a941215093a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram1032_run8 : Option (Grid 11) := box17503_6_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run8_eq : (box17503_6_gram1032_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a14381a251a941215093a853a851a850a8)) = box17503_6_gram1032_run8 := by decide +kernel

private def box17503_6_gram1032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1032_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a1))).map Grid.toRows)
private def box17503_6_gram1032_run16 : Option (Grid 11) := box17503_6_gram1032_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run16_eq : (box17503_6_gram1032_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a1)) = box17503_6_gram1032_run16 := by decide +kernel

private def box17503_6_gram1032_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1032_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a2859285))).map Grid.toRows)
private def box17503_6_gram1032_run24 : Option (Grid 11) := box17503_6_gram1032_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run24_eq : (box17503_6_gram1032_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a2859285)) = box17503_6_gram1032_run24 := by decide +kernel

private def box17503_6_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1032_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a285928591848493))).map Grid.toRows)
private def box17503_6_gram1032_run32 : Option (Grid 11) := box17503_6_gram1032_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run32_eq : (box17503_6_gram1032_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a285928591848493)) = box17503_6_gram1032_run32 := by decide +kernel

private def box17503_6_gram1032_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1032_run32.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a980))).map Grid.toRows)
private def box17503_6_gram1032_run40 : Option (Grid 11) := box17503_6_gram1032_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run40_eq : (box17503_6_gram1032_run32.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a980)) = box17503_6_gram1032_run40 := by decide +kernel

private def box17503_6_gram1032_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1032_run40.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043))).map Grid.toRows)
private def box17503_6_gram1032_run48 : Option (Grid 11) := box17503_6_gram1032_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run48_eq : (box17503_6_gram1032_run40.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043)) = box17503_6_gram1032_run48 := by decide +kernel

private def box17503_6_gram1032_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1032_run48.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a9809130))).map Grid.toRows)
private def box17503_6_gram1032_run56 : Option (Grid 11) := box17503_6_gram1032_run56Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run56_eq : (box17503_6_gram1032_run48.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a9809130)) = box17503_6_gram1032_run56 := by decide +kernel

private def box17503_6_gram1032_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1032_run56.bind (run row17503Orientation.signs 4 0x1053509292a190a1))).map Grid.toRows)
private def box17503_6_gram1032_run64 : Option (Grid 11) := box17503_6_gram1032_run64Rows.map Grid.ofRows
private theorem box17503_6_gram1032_run64_eq : (box17503_6_gram1032_run56.bind (run row17503Orientation.signs 4 0x1053509292a190a1)) = box17503_6_gram1032_run64 := by decide +kernel

private theorem box17503_6_gram1032_run : box17503_6_gram1030_right.bind (run row17503Orientation.signs 68 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031) = box17503_6_gram1032_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031 box17503_6_gram1032_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a14381a251a941215093a853a851a850a8 box17503_6_gram1032_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a1 box17503_6_gram1032_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a2859285 box17503_6_gram1032_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a285928591848493 box17503_6_gram1032_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a980 box17503_6_gram1032_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043 box17503_6_gram1032_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x1053509292a190a150a1a271a251a941a04121a0a9809130 box17503_6_gram1032_run56_eq (box17503_6_gram1032_run64_eq))))))))

def box17503_6_gram1032 : Tree 11 := .close 68 0x1053509292a190a150a1a271a251a941a04121a0a980913093a8409872969276a285928591a49043905240a17251a941a04182a021a0a98097a895a893a84098a28592859184849391839052a94182a095a893a8a285928591839543a94182a093a8918375a154a14381a251a941215093a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_6_gram1032_checked : box17503_6_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1030_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1032_run (by decide +kernel)

def box17503_6_gram1030 : Tree 11 := .split 3 0x87a575a151a8 1 8 (184904952186484) box17503_6_gram1031 box17503_6_gram1032
private theorem box17503_6_gram1030_checked : box17503_6_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1029_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1030_run box17503_6_gram1030_left_eq box17503_6_gram1030_right_eq box17503_6_gram1031_checked box17503_6_gram1032_checked

private def box17503_6_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1029_right.bind (run row17503Orientation.signs 8 0x9783918393a8a941918387a1938187a5918375a1938151a8918484a1a381))).map Grid.toRows)
private def box17503_6_gram1033_run0 : Option (Grid 11) := box17503_6_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1033_run0_eq : (box17503_6_gram1029_right.bind (run row17503Orientation.signs 8 0x9783918393a8a941918387a1938187a5918375a1938151a8918484a1a381)) = box17503_6_gram1033_run0 := by decide +kernel

private def box17503_6_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1033_run0.bind (run row17503Orientation.signs 7 0x9783918393a8a941918387a19381))).map Grid.toRows)
private def box17503_6_gram1033_run8 : Option (Grid 11) := box17503_6_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1033_run8_eq : (box17503_6_gram1033_run0.bind (run row17503Orientation.signs 7 0x9783918393a8a941918387a19381)) = box17503_6_gram1033_run8 := by decide +kernel

private theorem box17503_6_gram1033_run : box17503_6_gram1029_right.bind (run row17503Orientation.signs 15 0x9783918393a8a941918387a1938187a5918375a1938151a8918484a1a381) = box17503_6_gram1033_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9783918393a8a941918387a1938187a5918375a1938151a8918484a1a381 box17503_6_gram1033_run0_eq (box17503_6_gram1033_run8_eq)

private def box17503_6_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1033_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1033_left : Option (Grid 11) := box17503_6_gram1033_leftRows.map Grid.ofRows
private theorem box17503_6_gram1033_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1033_run8 0 0 1 8 (184904952186484) false = box17503_6_gram1033_left := by decide +kernel

private def box17503_6_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1033_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1033_right : Option (Grid 11) := box17503_6_gram1033_rightRows.map Grid.ofRows
private theorem box17503_6_gram1033_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1033_run8 0 0 1 8 (184904952186484) true = box17503_6_gram1033_right := by decide +kernel

private def box17503_6_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1033_left.bind (run row17503Orientation.signs 8 0x905290a850a89276954354a192a1a2517251a94197a875a893a853a851a8a087918487a184a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_6_gram1034_run0 : Option (Grid 11) := box17503_6_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1034_run0_eq : (box17503_6_gram1033_left.bind (run row17503Orientation.signs 8 0x905290a850a89276954354a192a1a2517251a94197a875a893a853a851a8a087918487a184a1a3814381a081a9418031)) = box17503_6_gram1034_run0 := by decide +kernel

private def box17503_6_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1034_run0.bind (run row17503Orientation.signs 8 0x905290a850a89276954354a192a1a2517251a94197a875a893a853a851a8a087))).map Grid.toRows)
private def box17503_6_gram1034_run8 : Option (Grid 11) := box17503_6_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1034_run8_eq : (box17503_6_gram1034_run0.bind (run row17503Orientation.signs 8 0x905290a850a89276954354a192a1a2517251a94197a875a893a853a851a8a087)) = box17503_6_gram1034_run8 := by decide +kernel

private def box17503_6_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1034_run8.bind (run row17503Orientation.signs 8 0x905290a850a89276954354a192a1a251))).map Grid.toRows)
private def box17503_6_gram1034_run16 : Option (Grid 11) := box17503_6_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1034_run16_eq : (box17503_6_gram1034_run8.bind (run row17503Orientation.signs 8 0x905290a850a89276954354a192a1a251)) = box17503_6_gram1034_run16 := by decide +kernel

private theorem box17503_6_gram1034_run : box17503_6_gram1033_left.bind (run row17503Orientation.signs 24 0x905290a850a89276954354a192a1a2517251a94197a875a893a853a851a8a087918487a184a1a3814381a081a9418031) = box17503_6_gram1034_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905290a850a89276954354a192a1a2517251a94197a875a893a853a851a8a087918487a184a1a3814381a081a9418031 box17503_6_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905290a850a89276954354a192a1a2517251a94197a875a893a853a851a8a087 box17503_6_gram1034_run8_eq (box17503_6_gram1034_run16_eq))

def box17503_6_gram1034 : Tree 11 := .close 24 0x905290a850a89276954354a192a1a2517251a94197a875a893a853a851a8a087918487a184a1a3814381a081a9418031
private theorem box17503_6_gram1034_checked : box17503_6_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1033_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1034_run (by decide +kernel)

private def box17503_6_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1033_right.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a251a94193a851a870a89184918384a1a381a081a9418031))).map Grid.toRows)
private def box17503_6_gram1035_run0 : Option (Grid 11) := box17503_6_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1035_run0_eq : (box17503_6_gram1033_right.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a251a94193a851a870a89184918384a1a381a081a9418031)) = box17503_6_gram1035_run0 := by decide +kernel

private def box17503_6_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1035_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a251a94193a851a8))).map Grid.toRows)
private def box17503_6_gram1035_run8 : Option (Grid 11) := box17503_6_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1035_run8_eq : (box17503_6_gram1035_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a251a94193a851a8)) = box17503_6_gram1035_run8 := by decide +kernel

private def box17503_6_gram1035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1035_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_6_gram1035_run16 : Option (Grid 11) := box17503_6_gram1035_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1035_run16_eq : (box17503_6_gram1035_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183)) = box17503_6_gram1035_run16 := by decide +kernel

private def box17503_6_gram1035_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1035_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a941))).map Grid.toRows)
private def box17503_6_gram1035_run24 : Option (Grid 11) := box17503_6_gram1035_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1035_run24_eq : (box17503_6_gram1035_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a941)) = box17503_6_gram1035_run24 := by decide +kernel

private def box17503_6_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1035_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a89183))).map Grid.toRows)
private def box17503_6_gram1035_run32 : Option (Grid 11) := box17503_6_gram1035_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1035_run32_eq : (box17503_6_gram1035_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a89183)) = box17503_6_gram1035_run32 := by decide +kernel

private def box17503_6_gram1035_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1035_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a8))).map Grid.toRows)
private def box17503_6_gram1035_run40 : Option (Grid 11) := box17503_6_gram1035_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1035_run40_eq : (box17503_6_gram1035_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a271a251a9809180215091a8)) = box17503_6_gram1035_run40 := by decide +kernel

private def box17503_6_gram1035_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1035_run40.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_6_gram1035_run48 : Option (Grid 11) := box17503_6_gram1035_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1035_run48_eq : (box17503_6_gram1035_run40.bind (run row17503Orientation.signs 1 0x9052)) = box17503_6_gram1035_run48 := by decide +kernel

private theorem box17503_6_gram1035_run : box17503_6_gram1033_right.bind (run row17503Orientation.signs 49 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a251a94193a851a870a89184918384a1a381a081a9418031) = box17503_6_gram1035_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a251a94193a851a870a89184918384a1a381a081a9418031 box17503_6_gram1035_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a251a94193a851a8 box17503_6_gram1035_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183 box17503_6_gram1035_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a941 box17503_6_gram1035_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a89183 box17503_6_gram1035_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a192a1a271a251a9809180215091a8 box17503_6_gram1035_run40_eq (box17503_6_gram1035_run48_eq))))))

def box17503_6_gram1035 : Tree 11 := .close 49 0x905295a192a1a271a251a9809180215091a890a850a8a098906292a1a94191a891836072a94193a891a87296918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a251a94193a851a870a89184918384a1a381a081a9418031
private theorem box17503_6_gram1035_checked : box17503_6_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1033_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1035_run (by decide +kernel)

def box17503_6_gram1033 : Tree 11 := .split 15 0x9783918393a8a941918387a1938187a5918375a1938151a8918484a1a381 1 8 (184904952186484) box17503_6_gram1034 box17503_6_gram1035
private theorem box17503_6_gram1033_checked : box17503_6_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1029_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1033_run box17503_6_gram1033_left_eq box17503_6_gram1033_right_eq box17503_6_gram1034_checked box17503_6_gram1035_checked

def box17503_6_gram1029 : Tree 11 := .split 5 0xa941903191839381a371 8 10 (-31870477412520) box17503_6_gram1030 box17503_6_gram1033
private theorem box17503_6_gram1029_checked : box17503_6_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1028_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1029_run box17503_6_gram1029_left_eq box17503_6_gram1029_right_eq box17503_6_gram1030_checked box17503_6_gram1033_checked

private def box17503_6_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1028_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_6_gram1036_run0 : Option (Grid 11) := box17503_6_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1036_run0_eq : (box17503_6_gram1028_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_6_gram1036_run0 := by decide +kernel

private theorem box17503_6_gram1036_run : box17503_6_gram1028_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_6_gram1036_run0 :=
  box17503_6_gram1036_run0_eq

private def box17503_6_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1036_run0 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1036_left : Option (Grid 11) := box17503_6_gram1036_leftRows.map Grid.ofRows
private theorem box17503_6_gram1036_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1036_run0 0 0 8 10 (-31870477412520) false = box17503_6_gram1036_left := by decide +kernel

private def box17503_6_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1036_run0 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1036_right : Option (Grid 11) := box17503_6_gram1036_rightRows.map Grid.ofRows
private theorem box17503_6_gram1036_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1036_run0 0 0 8 10 (-31870477412520) true = box17503_6_gram1036_right := by decide +kernel

private def box17503_6_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1036_left.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941))).map Grid.toRows)
private def box17503_6_gram1037_run0 : Option (Grid 11) := box17503_6_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1037_run0_eq : (box17503_6_gram1036_left.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941)) = box17503_6_gram1037_run0 := by decide +kernel

private theorem box17503_6_gram1037_run : box17503_6_gram1036_left.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941) = box17503_6_gram1037_run0 :=
  box17503_6_gram1037_run0_eq

private def box17503_6_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1037_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1037_left : Option (Grid 11) := box17503_6_gram1037_leftRows.map Grid.ofRows
private theorem box17503_6_gram1037_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1037_run0 0 0 1 8 (184904952186484) false = box17503_6_gram1037_left := by decide +kernel

private def box17503_6_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1037_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1037_right : Option (Grid 11) := box17503_6_gram1037_rightRows.map Grid.ofRows
private theorem box17503_6_gram1037_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1037_run0 0 0 1 8 (184904952186484) true = box17503_6_gram1037_right := by decide +kernel

private def box17503_6_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1037_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a89183a943954354a14381a25193a853a851a850a884a140a1a381a08190318031))).map Grid.toRows)
private def box17503_6_gram1038_run0 : Option (Grid 11) := box17503_6_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1038_run0_eq : (box17503_6_gram1037_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a89183a943954354a14381a25193a853a851a850a884a140a1a381a08190318031)) = box17503_6_gram1038_run0 := by decide +kernel

private def box17503_6_gram1038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1038_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a89183a943954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_6_gram1038_run8 : Option (Grid 11) := box17503_6_gram1038_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1038_run8_eq : (box17503_6_gram1038_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a89183a943954354a14381a25193a853a8)) = box17503_6_gram1038_run8 := by decide +kernel

private def box17503_6_gram1038_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1038_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a8))).map Grid.toRows)
private def box17503_6_gram1038_run16 : Option (Grid 11) := box17503_6_gram1038_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1038_run16_eq : (box17503_6_gram1038_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a8)) = box17503_6_gram1038_run16 := by decide +kernel

private def box17503_6_gram1038_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1038_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859043))).map Grid.toRows)
private def box17503_6_gram1038_run24 : Option (Grid 11) := box17503_6_gram1038_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1038_run24_eq : (box17503_6_gram1038_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859043)) = box17503_6_gram1038_run24 := by decide +kernel

private def box17503_6_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1038_run24.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_6_gram1038_run32 : Option (Grid 11) := box17503_6_gram1038_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1038_run32_eq : (box17503_6_gram1038_run24.bind (run row17503Orientation.signs 1 0x9084)) = box17503_6_gram1038_run32 := by decide +kernel

private theorem box17503_6_gram1038_run : box17503_6_gram1037_left.bind (run row17503Orientation.signs 33 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a89183a943954354a14381a25193a853a851a850a884a140a1a381a08190318031) = box17503_6_gram1038_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a89183a943954354a14381a25193a853a851a850a884a140a1a381a08190318031 box17503_6_gram1038_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a89183a943954354a14381a25193a853a8 box17503_6_gram1038_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a8 box17503_6_gram1038_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9084905250a140a1a0418490409892859043 box17503_6_gram1038_run24_eq (box17503_6_gram1038_run32_eq))))

def box17503_6_gram1038 : Tree 11 := .close 33 0x9084905250a140a1a0418490409892859043905282a095a8a2859285a94182a095a89183a943954354a14381a25193a853a851a850a884a140a1a381a08190318031
private theorem box17503_6_gram1038_checked : box17503_6_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1037_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1038_run (by decide +kernel)

private def box17503_6_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1037_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a14381a2515031215093a853a851a850a884a150a140a1a381a081a94190318031))).map Grid.toRows)
private def box17503_6_gram1039_run0 : Option (Grid 11) := box17503_6_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run0_eq : (box17503_6_gram1037_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a14381a2515031215093a853a851a850a884a150a140a1a381a081a94190318031)) = box17503_6_gram1039_run0 := by decide +kernel

private def box17503_6_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a14381a2515031215093a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram1039_run8 : Option (Grid 11) := box17503_6_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run8_eq : (box17503_6_gram1039_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a14381a2515031215093a853a851a850a8)) = box17503_6_gram1039_run8 := by decide +kernel

private def box17503_6_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a1))).map Grid.toRows)
private def box17503_6_gram1039_run16 : Option (Grid 11) := box17503_6_gram1039_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run16_eq : (box17503_6_gram1039_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a1)) = box17503_6_gram1039_run16 := by decide +kernel

private def box17503_6_gram1039_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183))).map Grid.toRows)
private def box17503_6_gram1039_run24 : Option (Grid 11) := box17503_6_gram1039_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run24_eq : (box17503_6_gram1039_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183)) = box17503_6_gram1039_run24 := by decide +kernel

private def box17503_6_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a285))).map Grid.toRows)
private def box17503_6_gram1039_run32 : Option (Grid 11) := box17503_6_gram1039_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run32_eq : (box17503_6_gram1039_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a285)) = box17503_6_gram1039_run32 := by decide +kernel

private def box17503_6_gram1039_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285))).map Grid.toRows)
private def box17503_6_gram1039_run40 : Option (Grid 11) := box17503_6_gram1039_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run40_eq : (box17503_6_gram1039_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285)) = box17503_6_gram1039_run40 := by decide +kernel

private def box17503_6_gram1039_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a2859285849390439052))).map Grid.toRows)
private def box17503_6_gram1039_run48 : Option (Grid 11) := box17503_6_gram1039_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run48_eq : (box17503_6_gram1039_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a2859285849390439052)) = box17503_6_gram1039_run48 := by decide +kernel

private def box17503_6_gram1039_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a8))).map Grid.toRows)
private def box17503_6_gram1039_run56 : Option (Grid 11) := box17503_6_gram1039_run56Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run56_eq : (box17503_6_gram1039_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a8)) = box17503_6_gram1039_run56 := by decide +kernel

private def box17503_6_gram1039_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run56.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285))).map Grid.toRows)
private def box17503_6_gram1039_run64 : Option (Grid 11) := box17503_6_gram1039_run64Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run64_eq : (box17503_6_gram1039_run56.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285)) = box17503_6_gram1039_run64 := by decide +kernel

private def box17503_6_gram1039_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run64.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a041))).map Grid.toRows)
private def box17503_6_gram1039_run72 : Option (Grid 11) := box17503_6_gram1039_run72Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run72_eq : (box17503_6_gram1039_run64.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a041)) = box17503_6_gram1039_run72 := by decide +kernel

private def box17503_6_gram1039_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run72.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a0))).map Grid.toRows)
private def box17503_6_gram1039_run80 : Option (Grid 11) := box17503_6_gram1039_run80Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run80_eq : (box17503_6_gram1039_run72.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a4a384a94382a021a0)) = box17503_6_gram1039_run80 := by decide +kernel

private def box17503_6_gram1039_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1039_run80.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_6_gram1039_run88 : Option (Grid 11) := box17503_6_gram1039_run88Rows.map Grid.ofRows
private theorem box17503_6_gram1039_run88_eq : (box17503_6_gram1039_run80.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_6_gram1039_run88 := by decide +kernel

private theorem box17503_6_gram1039_run : box17503_6_gram1037_right.bind (run row17503Orientation.signs 92 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a14381a2515031215093a853a851a850a884a150a140a1a381a081a94190318031) = box17503_6_gram1039_run88 :=
  run_from_eq row17503Orientation.signs 8 84 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a14381a2515031215093a853a851a850a884a150a140a1a381a081a94190318031 box17503_6_gram1039_run0_eq (run_from_eq row17503Orientation.signs 8 76 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a14381a2515031215093a853a851a850a8 box17503_6_gram1039_run8_eq (run_from_eq row17503Orientation.signs 8 68 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a1 box17503_6_gram1039_run16_eq (run_from_eq row17503Orientation.signs 8 60 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183 box17503_6_gram1039_run24_eq (run_from_eq row17503Orientation.signs 8 52 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a285 box17503_6_gram1039_run32_eq (run_from_eq row17503Orientation.signs 8 44 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285 box17503_6_gram1039_run40_eq (run_from_eq row17503Orientation.signs 8 36 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a2859285849390439052 box17503_6_gram1039_run48_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a8 box17503_6_gram1039_run56_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285 box17503_6_gram1039_run64_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a041 box17503_6_gram1039_run72_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a298a285928591a4a384a94382a021a0 box17503_6_gram1039_run80_eq (box17503_6_gram1039_run88_eq)))))))))))

def box17503_6_gram1039 : Tree 11 := .close 92 0x321032a921a993a8a298a285928591a4a384a94382a021a08490a980a31043104098a2859052a04182a0849095a893a850a8409882959285a943504390524381a04182a0849095a893a850a84098a28592858493904390524381a941a04195a893a8409882959285849391839052a94182a095a893a8a28592859183a94195a893a8829592859183a94182a095a893a89183a943954354a14381a2515031215093a853a851a850a884a150a140a1a381a081a94190318031
private theorem box17503_6_gram1039_checked : box17503_6_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1037_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1039_run (by decide +kernel)

def box17503_6_gram1037 : Tree 11 := .split 6 0x918393a8a941918393a8a941 1 8 (184904952186484) box17503_6_gram1038 box17503_6_gram1039
private theorem box17503_6_gram1037_checked : box17503_6_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1036_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1037_run box17503_6_gram1037_left_eq box17503_6_gram1037_right_eq box17503_6_gram1038_checked box17503_6_gram1039_checked

private def box17503_6_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1036_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a381a9419031))).map Grid.toRows)
private def box17503_6_gram1040_run0 : Option (Grid 11) := box17503_6_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1040_run0_eq : (box17503_6_gram1036_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a381a9419031)) = box17503_6_gram1040_run0 := by decide +kernel

private theorem box17503_6_gram1040_run : box17503_6_gram1036_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a381a9419031) = box17503_6_gram1040_run0 :=
  box17503_6_gram1040_run0_eq

private def box17503_6_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1040_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1040_left : Option (Grid 11) := box17503_6_gram1040_leftRows.map Grid.ofRows
private theorem box17503_6_gram1040_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1040_run0 0 0 1 8 (184904952186484) false = box17503_6_gram1040_left := by decide +kernel

private def box17503_6_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1040_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1040_right : Option (Grid 11) := box17503_6_gram1040_rightRows.map Grid.ofRows
private theorem box17503_6_gram1040_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1040_run0 0 0 1 8 (184904952186484) true = box17503_6_gram1040_right := by decide +kernel

private def box17503_6_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1040_left.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031))).map Grid.toRows)
private def box17503_6_gram1041_run0 : Option (Grid 11) := box17503_6_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1041_run0_eq : (box17503_6_gram1040_left.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031)) = box17503_6_gram1041_run0 := by decide +kernel

private def box17503_6_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1041_run0.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a89183954354a14381a251a94193a853a8))).map Grid.toRows)
private def box17503_6_gram1041_run8 : Option (Grid 11) := box17503_6_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1041_run8_eq : (box17503_6_gram1041_run0.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a89183954354a14381a251a94193a853a8)) = box17503_6_gram1041_run8 := by decide +kernel

private def box17503_6_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1041_run8.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a8))).map Grid.toRows)
private def box17503_6_gram1041_run16 : Option (Grid 11) := box17503_6_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1041_run16_eq : (box17503_6_gram1041_run8.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a8)) = box17503_6_gram1041_run16 := by decide +kernel

private def box17503_6_gram1041_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1041_run16.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a941))).map Grid.toRows)
private def box17503_6_gram1041_run24 : Option (Grid 11) := box17503_6_gram1041_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1041_run24_eq : (box17503_6_gram1041_run16.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a941)) = box17503_6_gram1041_run24 := by decide +kernel

private def box17503_6_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1041_run24.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a941))).map Grid.toRows)
private def box17503_6_gram1041_run32 : Option (Grid 11) := box17503_6_gram1041_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1041_run32_eq : (box17503_6_gram1041_run24.bind (run row17503Orientation.signs 8 0x905295a150a1a941a041a980918092a891a84098a2859052a941)) = box17503_6_gram1041_run32 := by decide +kernel

private def box17503_6_gram1041_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1041_run32.bind (run row17503Orientation.signs 5 0x905295a150a1a941a041))).map Grid.toRows)
private def box17503_6_gram1041_run40 : Option (Grid 11) := box17503_6_gram1041_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1041_run40_eq : (box17503_6_gram1041_run32.bind (run row17503Orientation.signs 5 0x905295a150a1a941a041)) = box17503_6_gram1041_run40 := by decide +kernel

private theorem box17503_6_gram1041_run : box17503_6_gram1040_left.bind (run row17503Orientation.signs 45 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031) = box17503_6_gram1041_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031 box17503_6_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a89183954354a14381a251a94193a853a8 box17503_6_gram1041_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a8 box17503_6_gram1041_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a941 box17503_6_gram1041_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x905295a150a1a941a041a980918092a891a84098a2859052a941 box17503_6_gram1041_run32_eq (box17503_6_gram1041_run40_eq)))))

def box17503_6_gram1041 : Tree 11 := .close 45 0x905295a150a1a941a041a980918092a891a84098a2859052a94182a092a891a890a8a28592859183a94182a093a891a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031
private theorem box17503_6_gram1041_checked : box17503_6_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1040_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1041_run (by decide +kernel)

private def box17503_6_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1040_right.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a88493918354a14381a251a94193a853a851a850a8918384a140a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_6_gram1042_run0 : Option (Grid 11) := box17503_6_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1042_run0_eq : (box17503_6_gram1040_right.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a88493918354a14381a251a94193a853a851a850a8918384a140a1a381a0815081a9418031)) = box17503_6_gram1042_run0 := by decide +kernel

private def box17503_6_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1042_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a88493918354a14381a251a94193a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram1042_run8 : Option (Grid 11) := box17503_6_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1042_run8_eq : (box17503_6_gram1042_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a88493918354a14381a251a94193a853a851a850a8)) = box17503_6_gram1042_run8 := by decide +kernel

private def box17503_6_gram1042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1042_run8.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a884939183))).map Grid.toRows)
private def box17503_6_gram1042_run16 : Option (Grid 11) := box17503_6_gram1042_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1042_run16_eq : (box17503_6_gram1042_run8.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a884939183)) = box17503_6_gram1042_run16 := by decide +kernel

private def box17503_6_gram1042_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1042_run16.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a88493))).map Grid.toRows)
private def box17503_6_gram1042_run24 : Option (Grid 11) := box17503_6_gram1042_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1042_run24_eq : (box17503_6_gram1042_run16.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a88493)) = box17503_6_gram1042_run24 := by decide +kernel

private def box17503_6_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1042_run24.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a941))).map Grid.toRows)
private def box17503_6_gram1042_run32 : Option (Grid 11) := box17503_6_gram1042_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1042_run32_eq : (box17503_6_gram1042_run24.bind (run row17503Orientation.signs 8 0x843043104098905295a8928595434381a941)) = box17503_6_gram1042_run32 := by decide +kernel

private def box17503_6_gram1042_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1042_run32.bind (run row17503Orientation.signs 1 0x8430))).map Grid.toRows)
private def box17503_6_gram1042_run40 : Option (Grid 11) := box17503_6_gram1042_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1042_run40_eq : (box17503_6_gram1042_run32.bind (run row17503Orientation.signs 1 0x8430)) = box17503_6_gram1042_run40 := by decide +kernel

private theorem box17503_6_gram1042_run : box17503_6_gram1040_right.bind (run row17503Orientation.signs 41 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a88493918354a14381a251a94193a853a851a850a8918384a140a1a381a0815081a9418031) = box17503_6_gram1042_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a88493918354a14381a251a94193a853a851a850a8918384a140a1a381a0815081a9418031 box17503_6_gram1042_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a88493918354a14381a251a94193a853a851a850a8 box17503_6_gram1042_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a884939183 box17503_6_gram1042_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a88493 box17503_6_gram1042_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x843043104098905295a8928595434381a941 box17503_6_gram1042_run32_eq (box17503_6_gram1042_run40_eq)))))

def box17503_6_gram1042 : Tree 11 := .close 41 0x843043104098905295a8928595434381a94191a8849391834381a94193a891a8849391834381a94182a093a891a88493918354a14381a251a94193a853a851a850a8918384a140a1a381a0815081a9418031
private theorem box17503_6_gram1042_checked : box17503_6_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1040_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1042_run (by decide +kernel)

def box17503_6_gram1040 : Tree 11 := .split 8 0x918393a8a941918393a8a381a9419031 1 8 (184904952186484) box17503_6_gram1041 box17503_6_gram1042
private theorem box17503_6_gram1040_checked : box17503_6_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1036_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1040_run box17503_6_gram1040_left_eq box17503_6_gram1040_right_eq box17503_6_gram1041_checked box17503_6_gram1042_checked

def box17503_6_gram1036 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-31870477412520) box17503_6_gram1037 box17503_6_gram1040
private theorem box17503_6_gram1036_checked : box17503_6_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1028_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1036_run box17503_6_gram1036_left_eq box17503_6_gram1036_right_eq box17503_6_gram1037_checked box17503_6_gram1040_checked

def box17503_6_gram1028 : Tree 11 := .split 10 0x9183938191839381918393819183938191838431 1 10 (133628207861626) box17503_6_gram1029 box17503_6_gram1036
private theorem box17503_6_gram1028_checked : box17503_6_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1016_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1028_run box17503_6_gram1028_left_eq box17503_6_gram1028_right_eq box17503_6_gram1029_checked box17503_6_gram1036_checked

def box17503_6_gram1016 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram1017 box17503_6_gram1028
theorem box17503_6_gram1016_checked : box17503_6_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1015_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1016_run box17503_6_gram1016_left_eq box17503_6_gram1016_right_eq box17503_6_gram1017_checked box17503_6_gram1028_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
