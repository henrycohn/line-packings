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
private def box17503_15_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1020_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_15_gram1021_run0 : Option (Grid 11) := box17503_15_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1021_run0_eq : (box17503_15_gram1020_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram1021_run0 := by decide +kernel

private theorem box17503_15_gram1021_run : box17503_15_gram1020_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram1021_run0 :=
  box17503_15_gram1021_run0_eq

private def box17503_15_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1021_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram1021_left : Option (Grid 11) := box17503_15_gram1021_leftRows.map Grid.ofRows
private theorem box17503_15_gram1021_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1021_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram1021_left := by decide +kernel

private def box17503_15_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1021_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram1021_right : Option (Grid 11) := box17503_15_gram1021_rightRows.map Grid.ofRows
private theorem box17503_15_gram1021_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1021_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram1021_right := by decide +kernel

private def box17503_15_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1021_left.bind (run row17503Orientation.signs 5 0xa941903191a8718387a1))).map Grid.toRows)
private def box17503_15_gram1022_run0 : Option (Grid 11) := box17503_15_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1022_run0_eq : (box17503_15_gram1021_left.bind (run row17503Orientation.signs 5 0xa941903191a8718387a1)) = box17503_15_gram1022_run0 := by decide +kernel

private theorem box17503_15_gram1022_run : box17503_15_gram1021_left.bind (run row17503Orientation.signs 5 0xa941903191a8718387a1) = box17503_15_gram1022_run0 :=
  box17503_15_gram1022_run0_eq

private def box17503_15_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1022_run0 0 0 1 8 (128316012065317) false).map Grid.toRows)
private def box17503_15_gram1022_left : Option (Grid 11) := box17503_15_gram1022_leftRows.map Grid.ofRows
private theorem box17503_15_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1022_run0 0 0 1 8 (128316012065317) false = box17503_15_gram1022_left := by decide +kernel

private def box17503_15_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1022_run0 0 0 1 8 (128316012065317) true).map Grid.toRows)
private def box17503_15_gram1022_right : Option (Grid 11) := box17503_15_gram1022_rightRows.map Grid.ofRows
private theorem box17503_15_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1022_run0 0 0 1 8 (128316012065317) true = box17503_15_gram1022_right := by decide +kernel

private def box17503_15_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1022_left.bind (run row17503Orientation.signs 8 0x321032a821a7218682a5a285619464828671a27172614280218082404296619492a14281218084a964a961a942a021a0a980a398a0989381a081908140818031))).map Grid.toRows)
private def box17503_15_gram1023_run0 : Option (Grid 11) := box17503_15_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1023_run0_eq : (box17503_15_gram1022_left.bind (run row17503Orientation.signs 8 0x321032a821a7218682a5a285619464828671a27172614280218082404296619492a14281218084a964a961a942a021a0a980a398a0989381a081908140818031)) = box17503_15_gram1023_run0 := by decide +kernel

private def box17503_15_gram1023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1023_run0.bind (run row17503Orientation.signs 8 0x321032a821a7218682a5a285619464828671a27172614280218082404296619492a14281218084a964a961a942a021a0))).map Grid.toRows)
private def box17503_15_gram1023_run8 : Option (Grid 11) := box17503_15_gram1023_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1023_run8_eq : (box17503_15_gram1023_run0.bind (run row17503Orientation.signs 8 0x321032a821a7218682a5a285619464828671a27172614280218082404296619492a14281218084a964a961a942a021a0)) = box17503_15_gram1023_run8 := by decide +kernel

private def box17503_15_gram1023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1023_run8.bind (run row17503Orientation.signs 8 0x321032a821a7218682a5a285619464828671a271726142802180824042966194))).map Grid.toRows)
private def box17503_15_gram1023_run16 : Option (Grid 11) := box17503_15_gram1023_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1023_run16_eq : (box17503_15_gram1023_run8.bind (run row17503Orientation.signs 8 0x321032a821a7218682a5a285619464828671a271726142802180824042966194)) = box17503_15_gram1023_run16 := by decide +kernel

private def box17503_15_gram1023_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1023_run16.bind (run row17503Orientation.signs 8 0x321032a821a7218682a5a28561946482))).map Grid.toRows)
private def box17503_15_gram1023_run24 : Option (Grid 11) := box17503_15_gram1023_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1023_run24_eq : (box17503_15_gram1023_run16.bind (run row17503Orientation.signs 8 0x321032a821a7218682a5a28561946482)) = box17503_15_gram1023_run24 := by decide +kernel

private theorem box17503_15_gram1023_run : box17503_15_gram1022_left.bind (run row17503Orientation.signs 32 0x321032a821a7218682a5a285619464828671a27172614280218082404296619492a14281218084a964a961a942a021a0a980a398a0989381a081908140818031) = box17503_15_gram1023_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a821a7218682a5a285619464828671a27172614280218082404296619492a14281218084a964a961a942a021a0a980a398a0989381a081908140818031 box17503_15_gram1023_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a821a7218682a5a285619464828671a27172614280218082404296619492a14281218084a964a961a942a021a0 box17503_15_gram1023_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a821a7218682a5a285619464828671a271726142802180824042966194 box17503_15_gram1023_run16_eq (box17503_15_gram1023_run24_eq)))

def box17503_15_gram1023 : Tree 11 := .close 32 0x321032a821a7218682a5a285619464828671a27172614280218082404296619492a14281218084a964a961a942a021a0a980a398a0989381a081908140818031
private theorem box17503_15_gram1023_checked : box17503_15_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1022_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1023_run (by decide +kernel)

private def box17503_15_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1022_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_15_gram1024_run0 : Option (Grid 11) := box17503_15_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1024_run0_eq : (box17503_15_gram1022_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_15_gram1024_run0 := by decide +kernel

private theorem box17503_15_gram1024_run : box17503_15_gram1022_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_15_gram1024_run0 :=
  box17503_15_gram1024_run0_eq

def box17503_15_gram1024 : Tree 11 := .close 1 0x91a8
private theorem box17503_15_gram1024_checked : box17503_15_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1022_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1024_run (by decide +kernel)

def box17503_15_gram1022 : Tree 11 := .split 5 0xa941903191a8718387a1 1 8 (128316012065317) box17503_15_gram1023 box17503_15_gram1024
private theorem box17503_15_gram1022_checked : box17503_15_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1021_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1022_run box17503_15_gram1022_left_eq box17503_15_gram1022_right_eq box17503_15_gram1023_checked box17503_15_gram1024_checked

private def box17503_15_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1021_right.bind (run row17503Orientation.signs 4 0x82a5a94195a891a8))).map Grid.toRows)
private def box17503_15_gram1025_run0 : Option (Grid 11) := box17503_15_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1025_run0_eq : (box17503_15_gram1021_right.bind (run row17503Orientation.signs 4 0x82a5a94195a891a8)) = box17503_15_gram1025_run0 := by decide +kernel

private theorem box17503_15_gram1025_run : box17503_15_gram1021_right.bind (run row17503Orientation.signs 4 0x82a5a94195a891a8) = box17503_15_gram1025_run0 :=
  box17503_15_gram1025_run0_eq

private def box17503_15_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1025_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1025_left : Option (Grid 11) := box17503_15_gram1025_leftRows.map Grid.ofRows
private theorem box17503_15_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1025_run0 0 0 1 8 (129488755795221) false = box17503_15_gram1025_left := by decide +kernel

private def box17503_15_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1025_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1025_right : Option (Grid 11) := box17503_15_gram1025_rightRows.map Grid.ofRows
private theorem box17503_15_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1025_run0 0 0 1 8 (129488755795221) true = box17503_15_gram1025_right := by decide +kernel

private def box17503_15_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1025_left.bind (run row17503Orientation.signs 7 0x90a14381a0419041a08140818031))).map Grid.toRows)
private def box17503_15_gram1026_run0 : Option (Grid 11) := box17503_15_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1026_run0_eq : (box17503_15_gram1025_left.bind (run row17503Orientation.signs 7 0x90a14381a0419041a08140818031)) = box17503_15_gram1026_run0 := by decide +kernel

private theorem box17503_15_gram1026_run : box17503_15_gram1025_left.bind (run row17503Orientation.signs 7 0x90a14381a0419041a08140818031) = box17503_15_gram1026_run0 :=
  box17503_15_gram1026_run0_eq

private def box17503_15_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1026_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1026_left : Option (Grid 11) := box17503_15_gram1026_leftRows.map Grid.ofRows
private theorem box17503_15_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1026_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1026_left := by decide +kernel

private def box17503_15_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1026_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1026_right : Option (Grid 11) := box17503_15_gram1026_rightRows.map Grid.ofRows
private theorem box17503_15_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1026_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1026_right := by decide +kernel

private def box17503_15_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1026_left.bind (run row17503Orientation.signs 2 0x84a1a041))).map Grid.toRows)
private def box17503_15_gram1027_run0 : Option (Grid 11) := box17503_15_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1027_run0_eq : (box17503_15_gram1026_left.bind (run row17503Orientation.signs 2 0x84a1a041)) = box17503_15_gram1027_run0 := by decide +kernel

private theorem box17503_15_gram1027_run : box17503_15_gram1026_left.bind (run row17503Orientation.signs 2 0x84a1a041) = box17503_15_gram1027_run0 :=
  box17503_15_gram1027_run0_eq

private def box17503_15_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1027_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram1027_left : Option (Grid 11) := box17503_15_gram1027_leftRows.map Grid.ofRows
private theorem box17503_15_gram1027_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1027_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram1027_left := by decide +kernel

private def box17503_15_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1027_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram1027_right : Option (Grid 11) := box17503_15_gram1027_rightRows.map Grid.ofRows
private theorem box17503_15_gram1027_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1027_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram1027_right := by decide +kernel

private def box17503_15_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1027_left.bind (run row17503Orientation.signs 3 0x91a8718387a1))).map Grid.toRows)
private def box17503_15_gram1028_run0 : Option (Grid 11) := box17503_15_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1028_run0_eq : (box17503_15_gram1027_left.bind (run row17503Orientation.signs 3 0x91a8718387a1)) = box17503_15_gram1028_run0 := by decide +kernel

private theorem box17503_15_gram1028_run : box17503_15_gram1027_left.bind (run row17503Orientation.signs 3 0x91a8718387a1) = box17503_15_gram1028_run0 :=
  box17503_15_gram1028_run0_eq

private def box17503_15_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1028_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1028_left : Option (Grid 11) := box17503_15_gram1028_leftRows.map Grid.ofRows
private theorem box17503_15_gram1028_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1028_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1028_left := by decide +kernel

private def box17503_15_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1028_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1028_right : Option (Grid 11) := box17503_15_gram1028_rightRows.map Grid.ofRows
private theorem box17503_15_gram1028_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1028_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1028_right := by decide +kernel

private def box17503_15_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1028_left.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a2856194605292a182a04280218064a982a5a28582a042a0a98050a8a081908140818031))).map Grid.toRows)
private def box17503_15_gram1029_run0 : Option (Grid 11) := box17503_15_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1029_run0_eq : (box17503_15_gram1028_left.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a2856194605292a182a04280218064a982a5a28582a042a0a98050a8a081908140818031)) = box17503_15_gram1029_run0 := by decide +kernel

private def box17503_15_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1029_run0.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a2856194605292a182a04280218064a982a5a285))).map Grid.toRows)
private def box17503_15_gram1029_run8 : Option (Grid 11) := box17503_15_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1029_run8_eq : (box17503_15_gram1029_run0.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a2856194605292a182a04280218064a982a5a285)) = box17503_15_gram1029_run8 := by decide +kernel

private def box17503_15_gram1029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1029_run8.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a2856194))).map Grid.toRows)
private def box17503_15_gram1029_run16 : Option (Grid 11) := box17503_15_gram1029_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1029_run16_eq : (box17503_15_gram1029_run8.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a2856194)) = box17503_15_gram1029_run16 := by decide +kernel

private def box17503_15_gram1029_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1029_run16.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_15_gram1029_run24 : Option (Grid 11) := box17503_15_gram1029_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1029_run24_eq : (box17503_15_gram1029_run16.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_15_gram1029_run24 := by decide +kernel

private theorem box17503_15_gram1029_run : box17503_15_gram1028_left.bind (run row17503Orientation.signs 26 0xa852a2717261218082406120429682a5a2856194605292a182a04280218064a982a5a28582a042a0a98050a8a081908140818031) = box17503_15_gram1029_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa852a2717261218082406120429682a5a2856194605292a182a04280218064a982a5a28582a042a0a98050a8a081908140818031 box17503_15_gram1029_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a2717261218082406120429682a5a2856194605292a182a04280218064a982a5a285 box17503_15_gram1029_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a2717261218082406120429682a5a2856194 box17503_15_gram1029_run16_eq (box17503_15_gram1029_run24_eq)))

def box17503_15_gram1029 : Tree 11 := .close 26 0xa852a2717261218082406120429682a5a2856194605292a182a04280218064a982a5a28582a042a0a98050a8a081908140818031
private theorem box17503_15_gram1029_checked : box17503_15_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1028_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1029_run (by decide +kernel)

private def box17503_15_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1028_right.bind (run row17503Orientation.signs 8 0x82a5a285a27172612180824061a972964296619492a14280218064a9408142a021a0a98091a8718387a184a140a1a081908140818031))).map Grid.toRows)
private def box17503_15_gram1030_run0 : Option (Grid 11) := box17503_15_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1030_run0_eq : (box17503_15_gram1028_right.bind (run row17503Orientation.signs 8 0x82a5a285a27172612180824061a972964296619492a14280218064a9408142a021a0a98091a8718387a184a140a1a081908140818031)) = box17503_15_gram1030_run0 := by decide +kernel

private def box17503_15_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1030_run0.bind (run row17503Orientation.signs 8 0x82a5a285a27172612180824061a972964296619492a14280218064a9408142a021a0a98091a8))).map Grid.toRows)
private def box17503_15_gram1030_run8 : Option (Grid 11) := box17503_15_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1030_run8_eq : (box17503_15_gram1030_run0.bind (run row17503Orientation.signs 8 0x82a5a285a27172612180824061a972964296619492a14280218064a9408142a021a0a98091a8)) = box17503_15_gram1030_run8 := by decide +kernel

private def box17503_15_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1030_run8.bind (run row17503Orientation.signs 8 0x82a5a285a27172612180824061a972964296619492a1))).map Grid.toRows)
private def box17503_15_gram1030_run16 : Option (Grid 11) := box17503_15_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1030_run16_eq : (box17503_15_gram1030_run8.bind (run row17503Orientation.signs 8 0x82a5a285a27172612180824061a972964296619492a1)) = box17503_15_gram1030_run16 := by decide +kernel

private def box17503_15_gram1030_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1030_run16.bind (run row17503Orientation.signs 3 0x82a5a285a271))).map Grid.toRows)
private def box17503_15_gram1030_run24 : Option (Grid 11) := box17503_15_gram1030_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1030_run24_eq : (box17503_15_gram1030_run16.bind (run row17503Orientation.signs 3 0x82a5a285a271)) = box17503_15_gram1030_run24 := by decide +kernel

private theorem box17503_15_gram1030_run : box17503_15_gram1028_right.bind (run row17503Orientation.signs 27 0x82a5a285a27172612180824061a972964296619492a14280218064a9408142a021a0a98091a8718387a184a140a1a081908140818031) = box17503_15_gram1030_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x82a5a285a27172612180824061a972964296619492a14280218064a9408142a021a0a98091a8718387a184a140a1a081908140818031 box17503_15_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x82a5a285a27172612180824061a972964296619492a14280218064a9408142a021a0a98091a8 box17503_15_gram1030_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x82a5a285a27172612180824061a972964296619492a1 box17503_15_gram1030_run16_eq (box17503_15_gram1030_run24_eq)))

def box17503_15_gram1030 : Tree 11 := .close 27 0x82a5a285a27172612180824061a972964296619492a14280218064a9408142a021a0a98091a8718387a184a140a1a081908140818031
private theorem box17503_15_gram1030_checked : box17503_15_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1028_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1030_run (by decide +kernel)

def box17503_15_gram1028 : Tree 11 := .split 3 0x91a8718387a1 1 8 (117554285930045) box17503_15_gram1029 box17503_15_gram1030
private theorem box17503_15_gram1028_checked : box17503_15_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1027_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1028_run box17503_15_gram1028_left_eq box17503_15_gram1028_right_eq box17503_15_gram1029_checked box17503_15_gram1030_checked

private def box17503_15_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1027_right.bind (run row17503Orientation.signs 4 0x95a853a8a285a381))).map Grid.toRows)
private def box17503_15_gram1031_run0 : Option (Grid 11) := box17503_15_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1031_run0_eq : (box17503_15_gram1027_right.bind (run row17503Orientation.signs 4 0x95a853a8a285a381)) = box17503_15_gram1031_run0 := by decide +kernel

private theorem box17503_15_gram1031_run : box17503_15_gram1027_right.bind (run row17503Orientation.signs 4 0x95a853a8a285a381) = box17503_15_gram1031_run0 :=
  box17503_15_gram1031_run0_eq

private def box17503_15_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1031_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1031_left : Option (Grid 11) := box17503_15_gram1031_leftRows.map Grid.ofRows
private theorem box17503_15_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1031_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1031_left := by decide +kernel

private def box17503_15_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1031_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1031_right : Option (Grid 11) := box17503_15_gram1031_rightRows.map Grid.ofRows
private theorem box17503_15_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1031_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1031_right := by decide +kernel

private def box17503_15_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1031_left.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081a25182a042a0a9809580218051a850a8518384a174a17481a081908140818031))).map Grid.toRows)
private def box17503_15_gram1032_run0 : Option (Grid 11) := box17503_15_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1032_run0_eq : (box17503_15_gram1031_left.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081a25182a042a0a9809580218051a850a8518384a174a17481a081908140818031)) = box17503_15_gram1032_run0 := by decide +kernel

private def box17503_15_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1032_run0.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081a25182a042a0a9809580218051a850a8))).map Grid.toRows)
private def box17503_15_gram1032_run8 : Option (Grid 11) := box17503_15_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1032_run8_eq : (box17503_15_gram1032_run0.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081a25182a042a0a9809580218051a850a8)) = box17503_15_gram1032_run8 := by decide +kernel

private def box17503_15_gram1032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1032_run8.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081))).map Grid.toRows)
private def box17503_15_gram1032_run16 : Option (Grid 11) := box17503_15_gram1032_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1032_run16_eq : (box17503_15_gram1032_run8.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081)) = box17503_15_gram1032_run16 := by decide +kernel

private def box17503_15_gram1032_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1032_run16.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180))).map Grid.toRows)
private def box17503_15_gram1032_run24 : Option (Grid 11) := box17503_15_gram1032_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1032_run24_eq : (box17503_15_gram1032_run16.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180)) = box17503_15_gram1032_run24 := by decide +kernel

private def box17503_15_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1032_run24.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084))).map Grid.toRows)
private def box17503_15_gram1032_run32 : Option (Grid 11) := box17503_15_gram1032_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1032_run32_eq : (box17503_15_gram1032_run24.bind (run row17503Orientation.signs 8 0x964292a142a16480218082408620427682a5a2856084)) = box17503_15_gram1032_run32 := by decide +kernel

private def box17503_15_gram1032_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1032_run32.bind (run row17503Orientation.signs 3 0x964292a142a1))).map Grid.toRows)
private def box17503_15_gram1032_run40 : Option (Grid 11) := box17503_15_gram1032_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1032_run40_eq : (box17503_15_gram1032_run32.bind (run row17503Orientation.signs 3 0x964292a142a1)) = box17503_15_gram1032_run40 := by decide +kernel

private theorem box17503_15_gram1032_run : box17503_15_gram1031_left.bind (run row17503Orientation.signs 43 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081a25182a042a0a9809580218051a850a8518384a174a17481a081908140818031) = box17503_15_gram1032_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081a25182a042a0a9809580218051a850a8518384a174a17481a081908140818031 box17503_15_gram1032_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081a25182a042a0a9809580218051a850a8 box17503_15_gram1032_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081 box17503_15_gram1032_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180 box17503_15_gram1032_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x964292a142a16480218082408620427682a5a2856084 box17503_15_gram1032_run32_eq (box17503_15_gram1032_run40_eq)))))

def box17503_15_gram1032 : Tree 11 := .close 43 0x964292a142a16480218082408620427682a5a2856084869292a172a182a06480428091802180729682a5a28590a29052605292a14081a25182a042a0a9809580218051a850a8518384a174a17481a081908140818031
private theorem box17503_15_gram1032_checked : box17503_15_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1031_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1032_run (by decide +kernel)

private def box17503_15_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1031_right.bind (run row17503Orientation.signs 8 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a0218064a982a5a28574a182a042a021a0a980718387a184a17481a081908140818031))).map Grid.toRows)
private def box17503_15_gram1033_run0 : Option (Grid 11) := box17503_15_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1033_run0_eq : (box17503_15_gram1031_right.bind (run row17503Orientation.signs 8 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a0218064a982a5a28574a182a042a021a0a980718387a184a17481a081908140818031)) = box17503_15_gram1033_run0 := by decide +kernel

private def box17503_15_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1033_run0.bind (run row17503Orientation.signs 8 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a0218064a982a5a28574a182a042a021a0a980))).map Grid.toRows)
private def box17503_15_gram1033_run8 : Option (Grid 11) := box17503_15_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1033_run8_eq : (box17503_15_gram1033_run0.bind (run row17503Orientation.signs 8 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a0218064a982a5a28574a182a042a021a0a980)) = box17503_15_gram1033_run8 := by decide +kernel

private def box17503_15_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1033_run8.bind (run row17503Orientation.signs 8 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a02180))).map Grid.toRows)
private def box17503_15_gram1033_run16 : Option (Grid 11) := box17503_15_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1033_run16_eq : (box17503_15_gram1033_run8.bind (run row17503Orientation.signs 8 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a02180)) = box17503_15_gram1033_run16 := by decide +kernel

private def box17503_15_gram1033_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1033_run16.bind (run row17503Orientation.signs 8 0x2176619421808240612064a7427691a2a69292a172a1))).map Grid.toRows)
private def box17503_15_gram1033_run24 : Option (Grid 11) := box17503_15_gram1033_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1033_run24_eq : (box17503_15_gram1033_run16.bind (run row17503Orientation.signs 8 0x2176619421808240612064a7427691a2a69292a172a1)) = box17503_15_gram1033_run24 := by decide +kernel

private def box17503_15_gram1033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1033_run24.bind (run row17503Orientation.signs 3 0x217661942180))).map Grid.toRows)
private def box17503_15_gram1033_run32 : Option (Grid 11) := box17503_15_gram1033_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1033_run32_eq : (box17503_15_gram1033_run24.bind (run row17503Orientation.signs 3 0x217661942180)) = box17503_15_gram1033_run32 := by decide +kernel

private theorem box17503_15_gram1033_run : box17503_15_gram1031_right.bind (run row17503Orientation.signs 35 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a0218064a982a5a28574a182a042a021a0a980718387a184a17481a081908140818031) = box17503_15_gram1033_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a0218064a982a5a28574a182a042a021a0a980718387a184a17481a081908140818031 box17503_15_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a0218064a982a5a28574a182a042a021a0a980 box17503_15_gram1033_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a02180 box17503_15_gram1033_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x2176619421808240612064a7427691a2a69292a172a1 box17503_15_gram1033_run24_eq (box17503_15_gram1033_run32_eq))))

def box17503_15_gram1033 : Tree 11 := .close 35 0x2176619421808240612064a7427691a2a69292a172a142802180729682a5a28592a182a0218064a982a5a28574a182a042a021a0a980718387a184a17481a081908140818031
private theorem box17503_15_gram1033_checked : box17503_15_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1031_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1033_run (by decide +kernel)

def box17503_15_gram1031 : Tree 11 := .split 4 0x95a853a8a285a381 1 8 (117554285930045) box17503_15_gram1032 box17503_15_gram1033
private theorem box17503_15_gram1031_checked : box17503_15_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1027_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1031_run box17503_15_gram1031_left_eq box17503_15_gram1031_right_eq box17503_15_gram1032_checked box17503_15_gram1033_checked

def box17503_15_gram1027 : Tree 11 := .split 2 0x84a1a041 8 10 (-164259653656738) box17503_15_gram1028 box17503_15_gram1031
private theorem box17503_15_gram1027_checked : box17503_15_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1026_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1027_run box17503_15_gram1027_left_eq box17503_15_gram1027_right_eq box17503_15_gram1028_checked box17503_15_gram1031_checked

private def box17503_15_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1026_right.bind (run row17503Orientation.signs 8 0x619464a9a980908191a891a47483718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram1034_run0 : Option (Grid 11) := box17503_15_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1034_run0_eq : (box17503_15_gram1026_right.bind (run row17503Orientation.signs 8 0x619464a9a980908191a891a47483718387a184a1a081)) = box17503_15_gram1034_run0 := by decide +kernel

private def box17503_15_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1034_run0.bind (run row17503Orientation.signs 3 0x619464a9a980))).map Grid.toRows)
private def box17503_15_gram1034_run8 : Option (Grid 11) := box17503_15_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1034_run8_eq : (box17503_15_gram1034_run0.bind (run row17503Orientation.signs 3 0x619464a9a980)) = box17503_15_gram1034_run8 := by decide +kernel

private theorem box17503_15_gram1034_run : box17503_15_gram1026_right.bind (run row17503Orientation.signs 11 0x619464a9a980908191a891a47483718387a184a1a081) = box17503_15_gram1034_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a9a980908191a891a47483718387a184a1a081 box17503_15_gram1034_run0_eq (box17503_15_gram1034_run8_eq)

private def box17503_15_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1034_run8 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram1034_left : Option (Grid 11) := box17503_15_gram1034_leftRows.map Grid.ofRows
private theorem box17503_15_gram1034_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1034_run8 0 0 8 10 (-164259653656738) false = box17503_15_gram1034_left := by decide +kernel

private def box17503_15_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1034_run8 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram1034_right : Option (Grid 11) := box17503_15_gram1034_rightRows.map Grid.ofRows
private theorem box17503_15_gram1034_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1034_run8 0 0 8 10 (-164259653656738) true = box17503_15_gram1034_right := by decide +kernel

private def box17503_15_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1034_left.bind (run row17503Orientation.signs 8 0xa385619442a021a064a9a94161a995a853a891a8a098718387a1a381a081))).map Grid.toRows)
private def box17503_15_gram1035_run0 : Option (Grid 11) := box17503_15_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1035_run0_eq : (box17503_15_gram1034_left.bind (run row17503Orientation.signs 8 0xa385619442a021a064a9a94161a995a853a891a8a098718387a1a381a081)) = box17503_15_gram1035_run0 := by decide +kernel

private def box17503_15_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1035_run0.bind (run row17503Orientation.signs 7 0xa385619442a021a064a9a94161a9))).map Grid.toRows)
private def box17503_15_gram1035_run8 : Option (Grid 11) := box17503_15_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1035_run8_eq : (box17503_15_gram1035_run0.bind (run row17503Orientation.signs 7 0xa385619442a021a064a9a94161a9)) = box17503_15_gram1035_run8 := by decide +kernel

private theorem box17503_15_gram1035_run : box17503_15_gram1034_left.bind (run row17503Orientation.signs 15 0xa385619442a021a064a9a94161a995a853a891a8a098718387a1a381a081) = box17503_15_gram1035_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa385619442a021a064a9a94161a995a853a891a8a098718387a1a381a081 box17503_15_gram1035_run0_eq (box17503_15_gram1035_run8_eq)

private def box17503_15_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1035_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1035_left : Option (Grid 11) := box17503_15_gram1035_leftRows.map Grid.ofRows
private theorem box17503_15_gram1035_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1035_run8 0 0 1 8 (117554285930045) false = box17503_15_gram1035_left := by decide +kernel

private def box17503_15_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1035_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1035_right : Option (Grid 11) := box17503_15_gram1035_rightRows.map Grid.ofRows
private theorem box17503_15_gram1035_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1035_run8 0 0 1 8 (117554285930045) true = box17503_15_gram1035_right := by decide +kernel

private def box17503_15_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1035_left.bind (run row17503Orientation.signs 8 0xa852a2717261a28021808240a098429684a192a14281a0819081408180312180))).map Grid.toRows)
private def box17503_15_gram1036_run0 : Option (Grid 11) := box17503_15_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1036_run0_eq : (box17503_15_gram1035_left.bind (run row17503Orientation.signs 8 0xa852a2717261a28021808240a098429684a192a14281a0819081408180312180)) = box17503_15_gram1036_run0 := by decide +kernel

private def box17503_15_gram1036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1036_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a28021808240a0984296))).map Grid.toRows)
private def box17503_15_gram1036_run8 : Option (Grid 11) := box17503_15_gram1036_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1036_run8_eq : (box17503_15_gram1036_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a28021808240a0984296)) = box17503_15_gram1036_run8 := by decide +kernel

private theorem box17503_15_gram1036_run : box17503_15_gram1035_left.bind (run row17503Orientation.signs 16 0xa852a2717261a28021808240a098429684a192a14281a0819081408180312180) = box17503_15_gram1036_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa852a2717261a28021808240a098429684a192a14281a0819081408180312180 box17503_15_gram1036_run0_eq (box17503_15_gram1036_run8_eq)

def box17503_15_gram1036 : Tree 11 := .close 16 0xa852a2717261a28021808240a098429684a192a14281a0819081408180312180
private theorem box17503_15_gram1036_checked : box17503_15_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1035_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1036_run (by decide +kernel)

private def box17503_15_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1035_right.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a2517251218061a975a891a851a8519895a3718387a1a981a38193818031))).map Grid.toRows)
private def box17503_15_gram1037_run0 : Option (Grid 11) := box17503_15_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1037_run0_eq : (box17503_15_gram1035_right.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a2517251218061a975a891a851a8519895a3718387a1a981a38193818031)) = box17503_15_gram1037_run0 := by decide +kernel

private def box17503_15_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1037_run0.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a2517251218061a975a891a851a8))).map Grid.toRows)
private def box17503_15_gram1037_run8 : Option (Grid 11) := box17503_15_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1037_run8_eq : (box17503_15_gram1037_run0.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a2517251218061a975a891a851a8)) = box17503_15_gram1037_run8 := by decide +kernel

private def box17503_15_gram1037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1037_run8.bind (run row17503Orientation.signs 4 0x51a2517275a1a271))).map Grid.toRows)
private def box17503_15_gram1037_run16 : Option (Grid 11) := box17503_15_gram1037_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1037_run16_eq : (box17503_15_gram1037_run8.bind (run row17503Orientation.signs 4 0x51a2517275a1a271)) = box17503_15_gram1037_run16 := by decide +kernel

private theorem box17503_15_gram1037_run : box17503_15_gram1035_right.bind (run row17503Orientation.signs 20 0x51a2517275a1a2717261a2517251218061a975a891a851a8519895a3718387a1a981a38193818031) = box17503_15_gram1037_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x51a2517275a1a2717261a2517251218061a975a891a851a8519895a3718387a1a981a38193818031 box17503_15_gram1037_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x51a2517275a1a2717261a2517251218061a975a891a851a8 box17503_15_gram1037_run8_eq (box17503_15_gram1037_run16_eq))

def box17503_15_gram1037 : Tree 11 := .close 20 0x51a2517275a1a2717261a2517251218061a975a891a851a8519895a3718387a1a981a38193818031
private theorem box17503_15_gram1037_checked : box17503_15_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1035_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1037_run (by decide +kernel)

def box17503_15_gram1035 : Tree 11 := .split 15 0xa385619442a021a064a9a94161a995a853a891a8a098718387a1a381a081 1 8 (117554285930045) box17503_15_gram1036 box17503_15_gram1037
private theorem box17503_15_gram1035_checked : box17503_15_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1034_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1035_run box17503_15_gram1035_left_eq box17503_15_gram1035_right_eq box17503_15_gram1036_checked box17503_15_gram1037_checked

private def box17503_15_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1034_right.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_15_gram1038_run0 : Option (Grid 11) := box17503_15_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1038_run0_eq : (box17503_15_gram1034_right.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_15_gram1038_run0 := by decide +kernel

private theorem box17503_15_gram1038_run : box17503_15_gram1034_right.bind (run row17503Orientation.signs 1 0x95a8) = box17503_15_gram1038_run0 :=
  box17503_15_gram1038_run0_eq

private def box17503_15_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1038_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1038_left : Option (Grid 11) := box17503_15_gram1038_leftRows.map Grid.ofRows
private theorem box17503_15_gram1038_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1038_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1038_left := by decide +kernel

private def box17503_15_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1038_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1038_right : Option (Grid 11) := box17503_15_gram1038_rightRows.map Grid.ofRows
private theorem box17503_15_gram1038_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1038_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1038_right := by decide +kernel

private def box17503_15_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1038_left.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a285619484906480428082a5605292a142a1408182a042a08490218050a884a1a081908186718031))).map Grid.toRows)
private def box17503_15_gram1039_run0 : Option (Grid 11) := box17503_15_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1039_run0_eq : (box17503_15_gram1038_left.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a285619484906480428082a5605292a142a1408182a042a08490218050a884a1a081908186718031)) = box17503_15_gram1039_run0 := by decide +kernel

private def box17503_15_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1039_run0.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a285619484906480428082a5605292a142a1408182a042a0))).map Grid.toRows)
private def box17503_15_gram1039_run8 : Option (Grid 11) := box17503_15_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1039_run8_eq : (box17503_15_gram1039_run0.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a285619484906480428082a5605292a142a1408182a042a0)) = box17503_15_gram1039_run8 := by decide +kernel

private def box17503_15_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1039_run8.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a285619484906480))).map Grid.toRows)
private def box17503_15_gram1039_run16 : Option (Grid 11) := box17503_15_gram1039_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1039_run16_eq : (box17503_15_gram1039_run8.bind (run row17503Orientation.signs 8 0xa852a2717261218082406120429682a5a285619484906480)) = box17503_15_gram1039_run16 := by decide +kernel

private def box17503_15_gram1039_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1039_run16.bind (run row17503Orientation.signs 4 0xa852a27172612180))).map Grid.toRows)
private def box17503_15_gram1039_run24 : Option (Grid 11) := box17503_15_gram1039_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1039_run24_eq : (box17503_15_gram1039_run16.bind (run row17503Orientation.signs 4 0xa852a27172612180)) = box17503_15_gram1039_run24 := by decide +kernel

private theorem box17503_15_gram1039_run : box17503_15_gram1038_left.bind (run row17503Orientation.signs 28 0xa852a2717261218082406120429682a5a285619484906480428082a5605292a142a1408182a042a08490218050a884a1a081908186718031) = box17503_15_gram1039_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa852a2717261218082406120429682a5a285619484906480428082a5605292a142a1408182a042a08490218050a884a1a081908186718031 box17503_15_gram1039_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa852a2717261218082406120429682a5a285619484906480428082a5605292a142a1408182a042a0 box17503_15_gram1039_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a2717261218082406120429682a5a285619484906480 box17503_15_gram1039_run16_eq (box17503_15_gram1039_run24_eq)))

def box17503_15_gram1039 : Tree 11 := .close 28 0xa852a2717261218082406120429682a5a285619484906480428082a5605292a142a1408182a042a08490218050a884a1a081908186718031
private theorem box17503_15_gram1039_checked : box17503_15_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1038_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1039_run (by decide +kernel)

private def box17503_15_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1038_right.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a98061a975a853a891a851a850a8a098718387a184a1a3819381a081908140818031))).map Grid.toRows)
private def box17503_15_gram1040_run0 : Option (Grid 11) := box17503_15_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1040_run0_eq : (box17503_15_gram1038_right.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a98061a975a853a891a851a850a8a098718387a184a1a3819381a081908140818031)) = box17503_15_gram1040_run0 := by decide +kernel

private def box17503_15_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1040_run0.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a98061a975a853a891a851a850a8a0987183))).map Grid.toRows)
private def box17503_15_gram1040_run8 : Option (Grid 11) := box17503_15_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1040_run8_eq : (box17503_15_gram1040_run0.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a98061a975a853a891a851a850a8a0987183)) = box17503_15_gram1040_run8 := by decide +kernel

private def box17503_15_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1040_run8.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a980))).map Grid.toRows)
private def box17503_15_gram1040_run16 : Option (Grid 11) := box17503_15_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1040_run16_eq : (box17503_15_gram1040_run8.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a980)) = box17503_15_gram1040_run16 := by decide +kernel

private def box17503_15_gram1040_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1040_run16.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a0648021805198))).map Grid.toRows)
private def box17503_15_gram1040_run24 : Option (Grid 11) := box17503_15_gram1040_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1040_run24_eq : (box17503_15_gram1040_run16.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a0648021805198)) = box17503_15_gram1040_run24 := by decide +kernel

private def box17503_15_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1040_run24.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a56194))).map Grid.toRows)
private def box17503_15_gram1040_run32 : Option (Grid 11) := box17503_15_gram1040_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1040_run32_eq : (box17503_15_gram1040_run24.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a56194)) = box17503_15_gram1040_run32 := by decide +kernel

private def box17503_15_gram1040_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1040_run32.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a2717261))).map Grid.toRows)
private def box17503_15_gram1040_run40 : Option (Grid 11) := box17503_15_gram1040_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1040_run40_eq : (box17503_15_gram1040_run32.bind (run row17503Orientation.signs 8 0x432032a8427682a5a385a285a2717261)) = box17503_15_gram1040_run40 := by decide +kernel

private theorem box17503_15_gram1040_run : box17503_15_gram1038_right.bind (run row17503Orientation.signs 48 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a98061a975a853a891a851a850a8a098718387a184a1a3819381a081908140818031) = box17503_15_gram1040_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a98061a975a853a891a851a850a8a098718387a184a1a3819381a081908140818031 box17503_15_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a98061a975a853a891a851a850a8a0987183 box17503_15_gram1040_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a980 box17503_15_gram1040_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a0648021805198 box17503_15_gram1040_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x432032a8427682a5a385a285a271726172512180824061207296429682a56194 box17503_15_gram1040_run32_eq (box17503_15_gram1040_run40_eq)))))

def box17503_15_gram1040 : Tree 11 := .close 48 0x432032a8427682a5a385a285a271726172512180824061207296429682a5619475a192a142a1a25142a064802180519895a3605274a14081867121a08490a98061a975a853a891a851a850a8a098718387a184a1a3819381a081908140818031
private theorem box17503_15_gram1040_checked : box17503_15_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1038_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1040_run (by decide +kernel)

def box17503_15_gram1038 : Tree 11 := .split 1 0x95a8 1 8 (117554285930045) box17503_15_gram1039 box17503_15_gram1040
private theorem box17503_15_gram1038_checked : box17503_15_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1034_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1038_run box17503_15_gram1038_left_eq box17503_15_gram1038_right_eq box17503_15_gram1039_checked box17503_15_gram1040_checked

def box17503_15_gram1034 : Tree 11 := .split 11 0x619464a9a980908191a891a47483718387a184a1a081 8 10 (-164259653656738) box17503_15_gram1035 box17503_15_gram1038
private theorem box17503_15_gram1034_checked : box17503_15_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1026_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1034_run box17503_15_gram1034_left_eq box17503_15_gram1034_right_eq box17503_15_gram1035_checked box17503_15_gram1038_checked

def box17503_15_gram1026 : Tree 11 := .split 7 0x90a14381a0419041a08140818031 1 10 (115145091884018) box17503_15_gram1027 box17503_15_gram1034
private theorem box17503_15_gram1026_checked : box17503_15_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1025_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1026_run box17503_15_gram1026_left_eq box17503_15_gram1026_right_eq box17503_15_gram1027_checked box17503_15_gram1034_checked

private def box17503_15_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1025_right.bind (run row17503Orientation.signs 8 0x9081903191a87483718387a1938143818031))).map Grid.toRows)
private def box17503_15_gram1041_run0 : Option (Grid 11) := box17503_15_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1041_run0_eq : (box17503_15_gram1025_right.bind (run row17503Orientation.signs 8 0x9081903191a87483718387a1938143818031)) = box17503_15_gram1041_run0 := by decide +kernel

private def box17503_15_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1041_run0.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_15_gram1041_run8 : Option (Grid 11) := box17503_15_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1041_run8_eq : (box17503_15_gram1041_run0.bind (run row17503Orientation.signs 1 0x9081)) = box17503_15_gram1041_run8 := by decide +kernel

private theorem box17503_15_gram1041_run : box17503_15_gram1025_right.bind (run row17503Orientation.signs 9 0x9081903191a87483718387a1938143818031) = box17503_15_gram1041_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9081903191a87483718387a1938143818031 box17503_15_gram1041_run0_eq (box17503_15_gram1041_run8_eq)

private def box17503_15_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1041_run8 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1041_left : Option (Grid 11) := box17503_15_gram1041_leftRows.map Grid.ofRows
private theorem box17503_15_gram1041_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1041_run8 0 0 1 10 (115145091884018) false = box17503_15_gram1041_left := by decide +kernel

private def box17503_15_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1041_run8 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1041_right : Option (Grid 11) := box17503_15_gram1041_rightRows.map Grid.ofRows
private theorem box17503_15_gram1041_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1041_run8 0 0 1 10 (115145091884018) true = box17503_15_gram1041_right := by decide +kernel

private def box17503_15_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1041_left.bind (run row17503Orientation.signs 2 0x53a8a371))).map Grid.toRows)
private def box17503_15_gram1042_run0 : Option (Grid 11) := box17503_15_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1042_run0_eq : (box17503_15_gram1041_left.bind (run row17503Orientation.signs 2 0x53a8a371)) = box17503_15_gram1042_run0 := by decide +kernel

private theorem box17503_15_gram1042_run : box17503_15_gram1041_left.bind (run row17503Orientation.signs 2 0x53a8a371) = box17503_15_gram1042_run0 :=
  box17503_15_gram1042_run0_eq

private def box17503_15_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1042_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram1042_left : Option (Grid 11) := box17503_15_gram1042_leftRows.map Grid.ofRows
private theorem box17503_15_gram1042_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1042_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram1042_left := by decide +kernel

private def box17503_15_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1042_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram1042_right : Option (Grid 11) := box17503_15_gram1042_rightRows.map Grid.ofRows
private theorem box17503_15_gram1042_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1042_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram1042_right := by decide +kernel

private def box17503_15_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1042_left.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a397a193814381a371a94195a893a891a851a8a385718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_15_gram1043_run0 : Option (Grid 11) := box17503_15_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1043_run0_eq : (box17503_15_gram1042_left.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a397a193814381a371a94195a893a891a851a8a385718387a184a140a1a981a081)) = box17503_15_gram1043_run0 := by decide +kernel

private def box17503_15_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1043_run0.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a397a193814381a371a94195a893a891a8))).map Grid.toRows)
private def box17503_15_gram1043_run8 : Option (Grid 11) := box17503_15_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1043_run8_eq : (box17503_15_gram1043_run0.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a397a193814381a371a94195a893a891a8)) = box17503_15_gram1043_run8 := by decide +kernel

private def box17503_15_gram1043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1043_run8.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a3))).map Grid.toRows)
private def box17503_15_gram1043_run16 : Option (Grid 11) := box17503_15_gram1043_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1043_run16_eq : (box17503_15_gram1043_run8.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a3)) = box17503_15_gram1043_run16 := by decide +kernel

private def box17503_15_gram1043_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1043_run16.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a1))).map Grid.toRows)
private def box17503_15_gram1043_run24 : Option (Grid 11) := box17503_15_gram1043_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1043_run24_eq : (box17503_15_gram1043_run16.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a1)) = box17503_15_gram1043_run24 := by decide +kernel

private def box17503_15_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1043_run24.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1))).map Grid.toRows)
private def box17503_15_gram1043_run32 : Option (Grid 11) := box17503_15_gram1043_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1043_run32_eq : (box17503_15_gram1043_run24.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09690765062605275a160a1)) = box17503_15_gram1043_run32 := by decide +kernel

private def box17503_15_gram1043_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1043_run32.bind (run row17503Orientation.signs 4 0x7261725151a021a0))).map Grid.toRows)
private def box17503_15_gram1043_run40 : Option (Grid 11) := box17503_15_gram1043_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1043_run40_eq : (box17503_15_gram1043_run32.bind (run row17503Orientation.signs 4 0x7261725151a021a0)) = box17503_15_gram1043_run40 := by decide +kernel

private theorem box17503_15_gram1043_run : box17503_15_gram1042_left.bind (run row17503Orientation.signs 44 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a397a193814381a371a94195a893a891a851a8a385718387a184a140a1a981a081) = box17503_15_gram1043_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a397a193814381a371a94195a893a891a851a8a385718387a184a140a1a981a081 box17503_15_gram1043_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a397a193814381a371a94195a893a891a8 box17503_15_gram1043_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a3 box17503_15_gram1043_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a1 box17503_15_gram1043_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x7261725151a021a0a21061a9a09690765062605275a160a1 box17503_15_gram1043_run32_eq (box17503_15_gram1043_run40_eq)))))

def box17503_15_gram1043 : Tree 11 := .close 44 0x7261725151a021a0a21061a9a09690765062605275a160a1a6716571519861945084718395a175a154a1403187a964a961a95198a09895a397a193814381a371a94195a893a891a851a8a385718387a184a140a1a981a081
private theorem box17503_15_gram1043_checked : box17503_15_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1042_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1043_run (by decide +kernel)

private def box17503_15_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1042_right.bind (run row17503Orientation.signs 4 0x53a8a385a28595a8))).map Grid.toRows)
private def box17503_15_gram1044_run0 : Option (Grid 11) := box17503_15_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1044_run0_eq : (box17503_15_gram1042_right.bind (run row17503Orientation.signs 4 0x53a8a385a28595a8)) = box17503_15_gram1044_run0 := by decide +kernel

private theorem box17503_15_gram1044_run : box17503_15_gram1042_right.bind (run row17503Orientation.signs 4 0x53a8a385a28595a8) = box17503_15_gram1044_run0 :=
  box17503_15_gram1044_run0_eq

private def box17503_15_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1044_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1044_left : Option (Grid 11) := box17503_15_gram1044_leftRows.map Grid.ofRows
private theorem box17503_15_gram1044_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1044_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1044_left := by decide +kernel

private def box17503_15_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1044_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1044_right : Option (Grid 11) := box17503_15_gram1044_rightRows.map Grid.ofRows
private theorem box17503_15_gram1044_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1044_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1044_right := by decide +kernel

private def box17503_15_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1044_left.bind (run row17503Orientation.signs 8 0x519895a3a041a98051a89381a081908140818031))).map Grid.toRows)
private def box17503_15_gram1045_run0 : Option (Grid 11) := box17503_15_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1045_run0_eq : (box17503_15_gram1044_left.bind (run row17503Orientation.signs 8 0x519895a3a041a98051a89381a081908140818031)) = box17503_15_gram1045_run0 := by decide +kernel

private def box17503_15_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1045_run0.bind (run row17503Orientation.signs 2 0x519895a3))).map Grid.toRows)
private def box17503_15_gram1045_run8 : Option (Grid 11) := box17503_15_gram1045_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1045_run8_eq : (box17503_15_gram1045_run0.bind (run row17503Orientation.signs 2 0x519895a3)) = box17503_15_gram1045_run8 := by decide +kernel

private theorem box17503_15_gram1045_run : box17503_15_gram1044_left.bind (run row17503Orientation.signs 10 0x519895a3a041a98051a89381a081908140818031) = box17503_15_gram1045_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x519895a3a041a98051a89381a081908140818031 box17503_15_gram1045_run0_eq (box17503_15_gram1045_run8_eq)

private def box17503_15_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1045_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1045_left : Option (Grid 11) := box17503_15_gram1045_leftRows.map Grid.ofRows
private theorem box17503_15_gram1045_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1045_run8 0 0 1 10 (109005771662428) false = box17503_15_gram1045_left := by decide +kernel

private def box17503_15_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1045_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1045_right : Option (Grid 11) := box17503_15_gram1045_rightRows.map Grid.ofRows
private theorem box17503_15_gram1045_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1045_run8 0 0 1 10 (109005771662428) true = box17503_15_gram1045_right := by decide +kernel

private def box17503_15_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1045_left.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a851a85198729695a397a175a184a174a192a140a1a381a081a371a941a04121a0))).map Grid.toRows)
private def box17503_15_gram1046_run0 : Option (Grid 11) := box17503_15_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1046_run0_eq : (box17503_15_gram1045_left.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a851a85198729695a397a175a184a174a192a140a1a381a081a371a941a04121a0)) = box17503_15_gram1046_run0 := by decide +kernel

private def box17503_15_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1046_run0.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a851a85198729695a397a175a184a174a1))).map Grid.toRows)
private def box17503_15_gram1046_run8 : Option (Grid 11) := box17503_15_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1046_run8_eq : (box17503_15_gram1046_run0.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a851a85198729695a397a175a184a174a1)) = box17503_15_gram1046_run8 := by decide +kernel

private def box17503_15_gram1046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1046_run8.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a8))).map Grid.toRows)
private def box17503_15_gram1046_run16 : Option (Grid 11) := box17503_15_gram1046_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1046_run16_eq : (box17503_15_gram1046_run8.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a8)) = box17503_15_gram1046_run16 := by decide +kernel

private def box17503_15_gram1046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1046_run16.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a1))).map Grid.toRows)
private def box17503_15_gram1046_run24 : Option (Grid 11) := box17503_15_gram1046_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1046_run24_eq : (box17503_15_gram1046_run16.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a1)) = box17503_15_gram1046_run24 := by decide +kernel

private def box17503_15_gram1046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1046_run24.bind (run row17503Orientation.signs 7 0x52a1a271a2512180824051a85198))).map Grid.toRows)
private def box17503_15_gram1046_run32 : Option (Grid 11) := box17503_15_gram1046_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1046_run32_eq : (box17503_15_gram1046_run24.bind (run row17503Orientation.signs 7 0x52a1a271a2512180824051a85198)) = box17503_15_gram1046_run32 := by decide +kernel

private theorem box17503_15_gram1046_run : box17503_15_gram1045_left.bind (run row17503Orientation.signs 39 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a851a85198729695a397a175a184a174a192a140a1a381a081a371a941a04121a0) = box17503_15_gram1046_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a851a85198729695a397a175a184a174a192a140a1a381a081a371a941a04121a0 box17503_15_gram1046_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a851a85198729695a397a175a184a174a1 box17503_15_gram1046_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a8 box17503_15_gram1046_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a1 box17503_15_gram1046_run24_eq (box17503_15_gram1046_run32_eq))))

def box17503_15_gram1046 : Tree 11 := .close 39 0x52a1a271a2512180824051a8519872969276427682a5954354a192a142a14381a271a251725142a0218064a953a851a85198729695a397a175a184a174a192a140a1a381a081a371a941a04121a0
private theorem box17503_15_gram1046_checked : box17503_15_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1045_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1046_run (by decide +kernel)

private def box17503_15_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1045_right.bind (run row17503Orientation.signs 8 0x321021a932a8a296927682a592a1a671a271a251725121805198a6977296619497a195a175a192a1a94121a064a961a991a851a8519891a495a3a381a081a941))).map Grid.toRows)
private def box17503_15_gram1047_run0 : Option (Grid 11) := box17503_15_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1047_run0_eq : (box17503_15_gram1045_right.bind (run row17503Orientation.signs 8 0x321021a932a8a296927682a592a1a671a271a251725121805198a6977296619497a195a175a192a1a94121a064a961a991a851a8519891a495a3a381a081a941)) = box17503_15_gram1047_run0 := by decide +kernel

private def box17503_15_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1047_run0.bind (run row17503Orientation.signs 8 0x321021a932a8a296927682a592a1a671a271a251725121805198a6977296619497a195a175a192a1a94121a064a961a9))).map Grid.toRows)
private def box17503_15_gram1047_run8 : Option (Grid 11) := box17503_15_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1047_run8_eq : (box17503_15_gram1047_run0.bind (run row17503Orientation.signs 8 0x321021a932a8a296927682a592a1a671a271a251725121805198a6977296619497a195a175a192a1a94121a064a961a9)) = box17503_15_gram1047_run8 := by decide +kernel

private def box17503_15_gram1047_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1047_run8.bind (run row17503Orientation.signs 8 0x321021a932a8a296927682a592a1a671a271a251725121805198a69772966194))).map Grid.toRows)
private def box17503_15_gram1047_run16 : Option (Grid 11) := box17503_15_gram1047_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1047_run16_eq : (box17503_15_gram1047_run8.bind (run row17503Orientation.signs 8 0x321021a932a8a296927682a592a1a671a271a251725121805198a69772966194)) = box17503_15_gram1047_run16 := by decide +kernel

private def box17503_15_gram1047_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1047_run16.bind (run row17503Orientation.signs 8 0x321021a932a8a296927682a592a1a671))).map Grid.toRows)
private def box17503_15_gram1047_run24 : Option (Grid 11) := box17503_15_gram1047_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1047_run24_eq : (box17503_15_gram1047_run16.bind (run row17503Orientation.signs 8 0x321021a932a8a296927682a592a1a671)) = box17503_15_gram1047_run24 := by decide +kernel

private theorem box17503_15_gram1047_run : box17503_15_gram1045_right.bind (run row17503Orientation.signs 32 0x321021a932a8a296927682a592a1a671a271a251725121805198a6977296619497a195a175a192a1a94121a064a961a991a851a8519891a495a3a381a081a941) = box17503_15_gram1047_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321021a932a8a296927682a592a1a671a271a251725121805198a6977296619497a195a175a192a1a94121a064a961a991a851a8519891a495a3a381a081a941 box17503_15_gram1047_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a932a8a296927682a592a1a671a271a251725121805198a6977296619497a195a175a192a1a94121a064a961a9 box17503_15_gram1047_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a932a8a296927682a592a1a671a271a251725121805198a69772966194 box17503_15_gram1047_run16_eq (box17503_15_gram1047_run24_eq)))

def box17503_15_gram1047 : Tree 11 := .close 32 0x321021a932a8a296927682a592a1a671a271a251725121805198a6977296619497a195a175a192a1a94121a064a961a991a851a8519891a495a3a381a081a941
private theorem box17503_15_gram1047_checked : box17503_15_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1045_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1047_run (by decide +kernel)

def box17503_15_gram1045 : Tree 11 := .split 10 0x519895a3a041a98051a89381a081908140818031 1 10 (109005771662428) box17503_15_gram1046 box17503_15_gram1047
private theorem box17503_15_gram1045_checked : box17503_15_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1044_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1045_run box17503_15_gram1045_left_eq box17503_15_gram1045_right_eq box17503_15_gram1046_checked box17503_15_gram1047_checked

private def box17503_15_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1044_right.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a192a19381a94121a091a851a85198a09895a37183a981a3819381a08190818031))).map Grid.toRows)
private def box17503_15_gram1048_run0 : Option (Grid 11) := box17503_15_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1048_run0_eq : (box17503_15_gram1044_right.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a192a19381a94121a091a851a85198a09895a37183a981a3819381a08190818031)) = box17503_15_gram1048_run0 := by decide +kernel

private def box17503_15_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1048_run0.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a192a19381a94121a091a851a85198a098))).map Grid.toRows)
private def box17503_15_gram1048_run8 : Option (Grid 11) := box17503_15_gram1048_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1048_run8_eq : (box17503_15_gram1048_run0.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a192a19381a94121a091a851a85198a098)) = box17503_15_gram1048_run8 := by decide +kernel

private def box17503_15_gram1048_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1048_run8.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a1))).map Grid.toRows)
private def box17503_15_gram1048_run16 : Option (Grid 11) := box17503_15_gram1048_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1048_run16_eq : (box17503_15_gram1048_run8.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a1)) = box17503_15_gram1048_run16 := by decide +kernel

private def box17503_15_gram1048_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1048_run16.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a99276a285))).map Grid.toRows)
private def box17503_15_gram1048_run24 : Option (Grid 11) := box17503_15_gram1048_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1048_run24_eq : (box17503_15_gram1048_run16.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a99276a285)) = box17503_15_gram1048_run24 := by decide +kernel

private theorem box17503_15_gram1048_run : box17503_15_gram1044_right.bind (run row17503Orientation.signs 32 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a192a19381a94121a091a851a85198a09895a37183a981a3819381a08190818031) = box17503_15_gram1048_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a192a19381a94121a091a851a85198a09895a37183a981a3819381a08190818031 box17503_15_gram1048_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a192a19381a94121a091a851a85198a098 box17503_15_gram1048_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a1 box17503_15_gram1048_run16_eq (box17503_15_gram1048_run24_eq)))

def box17503_15_gram1048 : Tree 11 := .close 32 0xa9212130a210321032a921a99276a2857251823121803210519895a397a175a192a19381a94121a091a851a85198a09895a37183a981a3819381a08190818031
private theorem box17503_15_gram1048_checked : box17503_15_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1044_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1048_run (by decide +kernel)

def box17503_15_gram1044 : Tree 11 := .split 4 0x53a8a385a28595a8 1 8 (141423225660397) box17503_15_gram1045 box17503_15_gram1048
private theorem box17503_15_gram1044_checked : box17503_15_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1042_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1044_run box17503_15_gram1044_left_eq box17503_15_gram1044_right_eq box17503_15_gram1045_checked box17503_15_gram1048_checked

def box17503_15_gram1042 : Tree 11 := .split 2 0x53a8a371 8 10 (-164259653656738) box17503_15_gram1043 box17503_15_gram1044
private theorem box17503_15_gram1042_checked : box17503_15_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1041_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1042_run box17503_15_gram1042_left_eq box17503_15_gram1042_right_eq box17503_15_gram1043_checked box17503_15_gram1044_checked

private def box17503_15_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1041_right.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a69754a1938143819081a371a94175a891a851a891a4718397a187a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram1049_run0 : Option (Grid 11) := box17503_15_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run0_eq : (box17503_15_gram1041_right.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a69754a1938143819081a371a94175a891a851a891a4718397a187a184a140a1a081)) = box17503_15_gram1049_run0 := by decide +kernel

private def box17503_15_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run0.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a69754a1938143819081a371a94175a891a8))).map Grid.toRows)
private def box17503_15_gram1049_run8 : Option (Grid 11) := box17503_15_gram1049_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run8_eq : (box17503_15_gram1049_run0.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a69754a1938143819081a371a94175a891a8)) = box17503_15_gram1049_run8 := by decide +kernel

private def box17503_15_gram1049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run8.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a697))).map Grid.toRows)
private def box17503_15_gram1049_run16 : Option (Grid 11) := box17503_15_gram1049_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run16_eq : (box17503_15_gram1049_run8.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a697)) = box17503_15_gram1049_run16 := by decide +kernel

private def box17503_15_gram1049_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run16.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a14031))).map Grid.toRows)
private def box17503_15_gram1049_run24 : Option (Grid 11) := box17503_15_gram1049_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run24_eq : (box17503_15_gram1049_run16.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a14031)) = box17503_15_gram1049_run24 := by decide +kernel

private def box17503_15_gram1049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run24.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a95043))).map Grid.toRows)
private def box17503_15_gram1049_run32 : Option (Grid 11) := box17503_15_gram1049_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run32_eq : (box17503_15_gram1049_run24.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a95043)) = box17503_15_gram1049_run32 := by decide +kernel

private def box17503_15_gram1049_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run32.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a9))).map Grid.toRows)
private def box17503_15_gram1049_run40 : Option (Grid 11) := box17503_15_gram1049_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run40_eq : (box17503_15_gram1049_run32.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a9)) = box17503_15_gram1049_run40 := by decide +kernel

private def box17503_15_gram1049_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run40.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671))).map Grid.toRows)
private def box17503_15_gram1049_run48 : Option (Grid 11) := box17503_15_gram1049_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run48_eq : (box17503_15_gram1049_run40.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671)) = box17503_15_gram1049_run48 := by decide +kernel

private def box17503_15_gram1049_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run48.bind (run row17503Orientation.signs 8 0x61949062605265716480619460526081657164806194605286716571648061946052))).map Grid.toRows)
private def box17503_15_gram1049_run56 : Option (Grid 11) := box17503_15_gram1049_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run56_eq : (box17503_15_gram1049_run48.bind (run row17503Orientation.signs 8 0x61949062605265716480619460526081657164806194605286716571648061946052)) = box17503_15_gram1049_run56 := by decide +kernel

private def box17503_15_gram1049_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run56.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571))).map Grid.toRows)
private def box17503_15_gram1049_run64 : Option (Grid 11) := box17503_15_gram1049_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run64_eq : (box17503_15_gram1049_run56.bind (run row17503Orientation.signs 8 0x619490626052657164806194605260816571)) = box17503_15_gram1049_run64 := by decide +kernel

private def box17503_15_gram1049_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_run64.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_15_gram1049_run72 : Option (Grid 11) := box17503_15_gram1049_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1049_run72_eq : (box17503_15_gram1049_run64.bind (run row17503Orientation.signs 1 0x6194)) = box17503_15_gram1049_run72 := by decide +kernel

private theorem box17503_15_gram1049_run : box17503_15_gram1041_right.bind (run row17503Orientation.signs 73 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a69754a1938143819081a371a94175a891a851a891a4718397a187a184a140a1a081) = box17503_15_gram1049_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a69754a1938143819081a371a94175a891a851a891a4718397a187a184a140a1a081 box17503_15_gram1049_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a69754a1938143819081a371a94175a891a8 box17503_15_gram1049_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a697 box17503_15_gram1049_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a14031 box17503_15_gram1049_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a95043 box17503_15_gram1049_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a9 box17503_15_gram1049_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671 box17503_15_gram1049_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x61949062605265716480619460526081657164806194605286716571648061946052 box17503_15_gram1049_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x619490626052657164806194605260816571 box17503_15_gram1049_run64_eq (box17503_15_gram1049_run72_eq)))))))))

private def box17503_15_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1049_run72 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram1049_left : Option (Grid 11) := box17503_15_gram1049_leftRows.map Grid.ofRows
private theorem box17503_15_gram1049_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1049_run72 0 0 8 10 (-164259653656738) false = box17503_15_gram1049_left := by decide +kernel

private def box17503_15_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1049_run72 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram1049_right : Option (Grid 11) := box17503_15_gram1049_rightRows.map Grid.ofRows
private theorem box17503_15_gram1049_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1049_run72 0 0 8 10 (-164259653656738) true = box17503_15_gram1049_right := by decide +kernel

private def box17503_15_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_15_gram1050_run0 : Option (Grid 11) := box17503_15_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1050_run0_eq : (box17503_15_gram1049_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_15_gram1050_run0 := by decide +kernel

private theorem box17503_15_gram1050_run : box17503_15_gram1049_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_15_gram1050_run0 :=
  box17503_15_gram1050_run0_eq

def box17503_15_gram1050 : Tree 11 := .close 1 0x91a8
private theorem box17503_15_gram1050_checked : box17503_15_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1049_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1050_run (by decide +kernel)

private def box17503_15_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1049_right.bind (run row17503Orientation.signs 8 0xa098a09680a5a0859085506260526081a6716571869095a851a890a850a8a098a0856194506260526081657186906480))).map Grid.toRows)
private def box17503_15_gram1051_run0 : Option (Grid 11) := box17503_15_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1051_run0_eq : (box17503_15_gram1049_right.bind (run row17503Orientation.signs 8 0xa098a09680a5a0859085506260526081a6716571869095a851a890a850a8a098a0856194506260526081657186906480)) = box17503_15_gram1051_run0 := by decide +kernel

private def box17503_15_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1051_run0.bind (run row17503Orientation.signs 8 0xa098a09680a5a0859085506260526081a6716571869095a851a890a850a8a098))).map Grid.toRows)
private def box17503_15_gram1051_run8 : Option (Grid 11) := box17503_15_gram1051_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1051_run8_eq : (box17503_15_gram1051_run0.bind (run row17503Orientation.signs 8 0xa098a09680a5a0859085506260526081a6716571869095a851a890a850a8a098)) = box17503_15_gram1051_run8 := by decide +kernel

private def box17503_15_gram1051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1051_run8.bind (run row17503Orientation.signs 8 0xa098a09680a5a0859085506260526081))).map Grid.toRows)
private def box17503_15_gram1051_run16 : Option (Grid 11) := box17503_15_gram1051_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1051_run16_eq : (box17503_15_gram1051_run8.bind (run row17503Orientation.signs 8 0xa098a09680a5a0859085506260526081)) = box17503_15_gram1051_run16 := by decide +kernel

private theorem box17503_15_gram1051_run : box17503_15_gram1049_right.bind (run row17503Orientation.signs 24 0xa098a09680a5a0859085506260526081a6716571869095a851a890a850a8a098a0856194506260526081657186906480) = box17503_15_gram1051_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa098a09680a5a0859085506260526081a6716571869095a851a890a850a8a098a0856194506260526081657186906480 box17503_15_gram1051_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa098a09680a5a0859085506260526081a6716571869095a851a890a850a8a098 box17503_15_gram1051_run8_eq (box17503_15_gram1051_run16_eq))

def box17503_15_gram1051 : Tree 11 := .close 24 0xa098a09680a5a0859085506260526081a6716571869095a851a890a850a8a098a0856194506260526081657186906480
private theorem box17503_15_gram1051_checked : box17503_15_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1049_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1051_run (by decide +kernel)

def box17503_15_gram1049 : Tree 11 := .split 73 0x619490626052657164806194605260816571648061946052867165716480619460528671657164806194605260a1a6718671657164806194605286716571648061a96052a6718671657161a9a67161a9504375a1a6715198619495a354a392a1403121a064a961a993a853a8a398a098a69754a1938143819081a371a94175a891a851a891a4718397a187a184a140a1a081 8 10 (-164259653656738) box17503_15_gram1050 box17503_15_gram1051
private theorem box17503_15_gram1049_checked : box17503_15_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1041_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1049_run box17503_15_gram1049_left_eq box17503_15_gram1049_right_eq box17503_15_gram1050_checked box17503_15_gram1051_checked

def box17503_15_gram1041 : Tree 11 := .split 9 0x9081903191a87483718387a1938143818031 1 10 (115145091884018) box17503_15_gram1042 box17503_15_gram1049
private theorem box17503_15_gram1041_checked : box17503_15_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1025_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1041_run box17503_15_gram1041_left_eq box17503_15_gram1041_right_eq box17503_15_gram1042_checked box17503_15_gram1049_checked

def box17503_15_gram1025 : Tree 11 := .split 4 0x82a5a94195a891a8 1 8 (129488755795221) box17503_15_gram1026 box17503_15_gram1041
private theorem box17503_15_gram1025_checked : box17503_15_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1021_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1025_run box17503_15_gram1025_left_eq box17503_15_gram1025_right_eq box17503_15_gram1026_checked box17503_15_gram1041_checked

def box17503_15_gram1021 : Tree 11 := .split 1 0x84a1 8 10 (-176538294099918) box17503_15_gram1022 box17503_15_gram1025
theorem box17503_15_gram1021_checked : box17503_15_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1020_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1021_run box17503_15_gram1021_left_eq box17503_15_gram1021_right_eq box17503_15_gram1022_checked box17503_15_gram1025_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
