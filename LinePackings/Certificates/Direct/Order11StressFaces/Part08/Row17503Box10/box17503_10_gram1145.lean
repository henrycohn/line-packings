module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1123_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_10_gram1145_run0 : Option (Grid 11) := box17503_10_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1145_run0_eq : (box17503_10_gram1123_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_10_gram1145_run0 := by decide +kernel

private theorem box17503_10_gram1145_run : box17503_10_gram1123_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_10_gram1145_run0 :=
  box17503_10_gram1145_run0_eq

private def box17503_10_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1145_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram1145_left : Option (Grid 11) := box17503_10_gram1145_leftRows.map Grid.ofRows
private theorem box17503_10_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1145_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram1145_left := by decide +kernel

private def box17503_10_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1145_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram1145_right : Option (Grid 11) := box17503_10_gram1145_rightRows.map Grid.ofRows
private theorem box17503_10_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1145_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram1145_right := by decide +kernel

private theorem box17503_10_gram1146_run : box17503_10_gram1145_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1145_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1145_left

private def box17503_10_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1145_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1146_left : Option (Grid 11) := box17503_10_gram1146_leftRows.map Grid.ofRows
private theorem box17503_10_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1145_left 0 0 1 8 (126034387028458) false = box17503_10_gram1146_left := by decide +kernel

private def box17503_10_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1145_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1146_right : Option (Grid 11) := box17503_10_gram1146_rightRows.map Grid.ofRows
private theorem box17503_10_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1145_left 0 0 1 8 (126034387028458) true = box17503_10_gram1146_right := by decide +kernel

private def box17503_10_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1146_left.bind (run row17503Orientation.signs 8 0x91849084904184a09184408184a0a0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_10_gram1147_run0 : Option (Grid 11) := box17503_10_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1147_run0_eq : (box17503_10_gram1146_left.bind (run row17503Orientation.signs 8 0x91849084904184a09184408184a0a0814081a08384a1a3818031)) = box17503_10_gram1147_run0 := by decide +kernel

private def box17503_10_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1147_run0.bind (run row17503Orientation.signs 5 0x91849084904184a09184))).map Grid.toRows)
private def box17503_10_gram1147_run8 : Option (Grid 11) := box17503_10_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1147_run8_eq : (box17503_10_gram1147_run0.bind (run row17503Orientation.signs 5 0x91849084904184a09184)) = box17503_10_gram1147_run8 := by decide +kernel

private theorem box17503_10_gram1147_run : box17503_10_gram1146_left.bind (run row17503Orientation.signs 13 0x91849084904184a09184408184a0a0814081a08384a1a3818031) = box17503_10_gram1147_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91849084904184a09184408184a0a0814081a08384a1a3818031 box17503_10_gram1147_run0_eq (box17503_10_gram1147_run8_eq)

private def box17503_10_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1147_run8 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1147_left : Option (Grid 11) := box17503_10_gram1147_leftRows.map Grid.ofRows
private theorem box17503_10_gram1147_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1147_run8 0 0 1 10 (136319630653016) false = box17503_10_gram1147_left := by decide +kernel

private def box17503_10_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1147_run8 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1147_right : Option (Grid 11) := box17503_10_gram1147_rightRows.map Grid.ofRows
private theorem box17503_10_gram1147_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1147_run8 0 0 1 10 (136319630653016) true = box17503_10_gram1147_right := by decide +kernel

private def box17503_10_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1147_left.bind (run row17503Orientation.signs 8 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a284a082a0a285408184a082a04081a2515198918484a0958051a850a8a0819081))).map Grid.toRows)
private def box17503_10_gram1148_run0 : Option (Grid 11) := box17503_10_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1148_run0_eq : (box17503_10_gram1147_left.bind (run row17503Orientation.signs 8 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a284a082a0a285408184a082a04081a2515198918484a0958051a850a8a0819081)) = box17503_10_gram1148_run0 := by decide +kernel

private def box17503_10_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1148_run0.bind (run row17503Orientation.signs 8 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a284a082a0a285408184a082a04081a251))).map Grid.toRows)
private def box17503_10_gram1148_run8 : Option (Grid 11) := box17503_10_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1148_run8_eq : (box17503_10_gram1148_run0.bind (run row17503Orientation.signs 8 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a284a082a0a285408184a082a04081a251)) = box17503_10_gram1148_run8 := by decide +kernel

private def box17503_10_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1148_run8.bind (run row17503Orientation.signs 8 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a2))).map Grid.toRows)
private def box17503_10_gram1148_run16 : Option (Grid 11) := box17503_10_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1148_run16_eq : (box17503_10_gram1148_run8.bind (run row17503Orientation.signs 8 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a2)) = box17503_10_gram1148_run16 := by decide +kernel

private def box17503_10_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1148_run16.bind (run row17503Orientation.signs 8 0xa941a92191802140a92042984098a285905292a1a981))).map Grid.toRows)
private def box17503_10_gram1148_run24 : Option (Grid 11) := box17503_10_gram1148_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1148_run24_eq : (box17503_10_gram1148_run16.bind (run row17503Orientation.signs 8 0xa941a92191802140a92042984098a285905292a1a981)) = box17503_10_gram1148_run24 := by decide +kernel

private def box17503_10_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1148_run24.bind (run row17503Orientation.signs 3 0xa941a9219180))).map Grid.toRows)
private def box17503_10_gram1148_run32 : Option (Grid 11) := box17503_10_gram1148_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1148_run32_eq : (box17503_10_gram1148_run24.bind (run row17503Orientation.signs 3 0xa941a9219180)) = box17503_10_gram1148_run32 := by decide +kernel

private theorem box17503_10_gram1148_run : box17503_10_gram1147_left.bind (run row17503Orientation.signs 35 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a284a082a0a285408184a082a04081a2515198918484a0958051a850a8a0819081) = box17503_10_gram1148_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a284a082a0a285408184a082a04081a2515198918484a0958051a850a8a0819081 box17503_10_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a284a082a0a285408184a082a04081a251 box17503_10_gram1148_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a2 box17503_10_gram1148_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a92191802140a92042984098a285905292a1a981 box17503_10_gram1148_run24_eq (box17503_10_gram1148_run32_eq))))

def box17503_10_gram1148 : Tree 11 := .close 35 0xa941a92191802140a92042984098a285905292a1a98182a042a021a09580a2859184908450a284a082a0a285408184a082a04081a2515198918484a0958051a850a8a0819081
private theorem box17503_10_gram1148_checked : box17503_10_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1147_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1148_run (by decide +kernel)

private def box17503_10_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1147_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram1149_run0 : Option (Grid 11) := box17503_10_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1149_run0_eq : (box17503_10_gram1147_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram1149_run0 := by decide +kernel

private theorem box17503_10_gram1149_run : box17503_10_gram1147_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram1149_run0 :=
  box17503_10_gram1149_run0_eq

private def box17503_10_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1149_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1149_left : Option (Grid 11) := box17503_10_gram1149_leftRows.map Grid.ofRows
private theorem box17503_10_gram1149_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1149_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1149_left := by decide +kernel

private def box17503_10_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1149_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1149_right : Option (Grid 11) := box17503_10_gram1149_rightRows.map Grid.ofRows
private theorem box17503_10_gram1149_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1149_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1149_right := by decide +kernel

private def box17503_10_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1149_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a09180a940a920a2859084905292a1a98182a021a0a285918484a082a04081a25184a0958051a850a8))).map Grid.toRows)
private def box17503_10_gram1150_run0 : Option (Grid 11) := box17503_10_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1150_run0_eq : (box17503_10_gram1149_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a09180a940a920a2859084905292a1a98182a021a0a285918484a082a04081a25184a0958051a850a8)) = box17503_10_gram1150_run0 := by decide +kernel

private def box17503_10_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1150_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a09180a940a920a2859084905292a1a98182a021a0a2859184))).map Grid.toRows)
private def box17503_10_gram1150_run8 : Option (Grid 11) := box17503_10_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1150_run8_eq : (box17503_10_gram1150_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a09180a940a920a2859084905292a1a98182a021a0a2859184)) = box17503_10_gram1150_run8 := by decide +kernel

private def box17503_10_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1150_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a09180a940a920a285))).map Grid.toRows)
private def box17503_10_gram1150_run16 : Option (Grid 11) := box17503_10_gram1150_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1150_run16_eq : (box17503_10_gram1150_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a09180a940a920a285)) = box17503_10_gram1150_run16 := by decide +kernel

private def box17503_10_gram1150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1150_run16.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_10_gram1150_run24 : Option (Grid 11) := box17503_10_gram1150_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1150_run24_eq : (box17503_10_gram1150_run16.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_10_gram1150_run24 := by decide +kernel

private theorem box17503_10_gram1150_run : box17503_10_gram1149_left.bind (run row17503Orientation.signs 26 0x90a2a092905292a1908121a09180a940a920a2859084905292a1a98182a021a0a285918484a082a04081a25184a0958051a850a8) = box17503_10_gram1150_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90a2a092905292a1908121a09180a940a920a2859084905292a1a98182a021a0a285918484a082a04081a25184a0958051a850a8 box17503_10_gram1150_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2a092905292a1908121a09180a940a920a2859084905292a1a98182a021a0a2859184 box17503_10_gram1150_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a092905292a1908121a09180a940a920a285 box17503_10_gram1150_run16_eq (box17503_10_gram1150_run24_eq)))

def box17503_10_gram1150 : Tree 11 := .close 26 0x90a2a092905292a1908121a09180a940a920a2859084905292a1a98182a021a0a285918484a082a04081a25184a0958051a850a8
private theorem box17503_10_gram1150_checked : box17503_10_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1149_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1150_run (by decide +kernel)

private def box17503_10_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1149_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0a285918482a09580a25184a051a850a8a081))).map Grid.toRows)
private def box17503_10_gram1151_run0 : Option (Grid 11) := box17503_10_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1151_run0_eq : (box17503_10_gram1149_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0a285918482a09580a25184a051a850a8a081)) = box17503_10_gram1151_run0 := by decide +kernel

private def box17503_10_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1151_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408121a0a285))).map Grid.toRows)
private def box17503_10_gram1151_run8 : Option (Grid 11) := box17503_10_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1151_run8_eq : (box17503_10_gram1151_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408121a0a285)) = box17503_10_gram1151_run8 := by decide +kernel

private theorem box17503_10_gram1151_run : box17503_10_gram1149_right.bind (run row17503Orientation.signs 15 0x8094905292a1a981408121a0a285918482a09580a25184a051a850a8a081) = box17503_10_gram1151_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a981408121a0a285918482a09580a25184a051a850a8a081 box17503_10_gram1151_run0_eq (box17503_10_gram1151_run8_eq)

def box17503_10_gram1151 : Tree 11 := .close 15 0x8094905292a1a981408121a0a285918482a09580a25184a051a850a8a081
private theorem box17503_10_gram1151_checked : box17503_10_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1149_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1151_run (by decide +kernel)

def box17503_10_gram1149 : Tree 11 := .split 1 0xa041 8 10 (-86218335450391) box17503_10_gram1150 box17503_10_gram1151
private theorem box17503_10_gram1149_checked : box17503_10_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1147_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1149_run box17503_10_gram1149_left_eq box17503_10_gram1149_right_eq box17503_10_gram1150_checked box17503_10_gram1151_checked

def box17503_10_gram1147 : Tree 11 := .split 13 0x91849084904184a09184408184a0a0814081a08384a1a3818031 1 10 (136319630653016) box17503_10_gram1148 box17503_10_gram1149
private theorem box17503_10_gram1147_checked : box17503_10_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1146_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1147_run box17503_10_gram1147_left_eq box17503_10_gram1147_right_eq box17503_10_gram1148_checked box17503_10_gram1149_checked

private def box17503_10_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1146_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1152_run0 : Option (Grid 11) := box17503_10_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1152_run0_eq : (box17503_10_gram1146_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1152_run0 := by decide +kernel

private theorem box17503_10_gram1152_run : box17503_10_gram1146_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1152_run0 :=
  box17503_10_gram1152_run0_eq

private def box17503_10_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1152_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1152_left : Option (Grid 11) := box17503_10_gram1152_leftRows.map Grid.ofRows
private theorem box17503_10_gram1152_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1152_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1152_left := by decide +kernel

private def box17503_10_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1152_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1152_right : Option (Grid 11) := box17503_10_gram1152_rightRows.map Grid.ofRows
private theorem box17503_10_gram1152_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1152_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1152_right := by decide +kernel

private def box17503_10_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1152_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_10_gram1153_run0 : Option (Grid 11) := box17503_10_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1153_run0_eq : (box17503_10_gram1152_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_10_gram1153_run0 := by decide +kernel

private theorem box17503_10_gram1153_run : box17503_10_gram1152_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_10_gram1153_run0 :=
  box17503_10_gram1153_run0_eq

private def box17503_10_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1153_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1153_left : Option (Grid 11) := box17503_10_gram1153_leftRows.map Grid.ofRows
private theorem box17503_10_gram1153_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1153_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1153_left := by decide +kernel

private def box17503_10_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1153_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1153_right : Option (Grid 11) := box17503_10_gram1153_rightRows.map Grid.ofRows
private theorem box17503_10_gram1153_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1153_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1153_right := by decide +kernel

private def box17503_10_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1153_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081))).map Grid.toRows)
private def box17503_10_gram1154_run0 : Option (Grid 11) := box17503_10_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1154_run0_eq : (box17503_10_gram1153_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081)) = box17503_10_gram1154_run0 := by decide +kernel

private def box17503_10_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1154_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859041))).map Grid.toRows)
private def box17503_10_gram1154_run8 : Option (Grid 11) := box17503_10_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1154_run8_eq : (box17503_10_gram1154_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859041)) = box17503_10_gram1154_run8 := by decide +kernel

private theorem box17503_10_gram1154_run : box17503_10_gram1153_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081) = box17503_10_gram1154_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081 box17503_10_gram1154_run0_eq (box17503_10_gram1154_run8_eq)

private def box17503_10_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1154_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1154_left : Option (Grid 11) := box17503_10_gram1154_leftRows.map Grid.ofRows
private theorem box17503_10_gram1154_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1154_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1154_left := by decide +kernel

private def box17503_10_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1154_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1154_right : Option (Grid 11) := box17503_10_gram1154_rightRows.map Grid.ofRows
private theorem box17503_10_gram1154_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1154_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1154_right := by decide +kernel

private def box17503_10_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1154_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a081))).map Grid.toRows)
private def box17503_10_gram1155_run0 : Option (Grid 11) := box17503_10_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1155_run0_eq : (box17503_10_gram1154_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a081)) = box17503_10_gram1155_run0 := by decide +kernel

private def box17503_10_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1155_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081))).map Grid.toRows)
private def box17503_10_gram1155_run8 : Option (Grid 11) := box17503_10_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1155_run8_eq : (box17503_10_gram1155_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081)) = box17503_10_gram1155_run8 := by decide +kernel

private theorem box17503_10_gram1155_run : box17503_10_gram1154_left.bind (run row17503Orientation.signs 14 0x809490a2905292a1a981408121a050a89184954384a193814381a081) = box17503_10_gram1155_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a981408121a050a89184954384a193814381a081 box17503_10_gram1155_run0_eq (box17503_10_gram1155_run8_eq)

def box17503_10_gram1155 : Tree 11 := .close 14 0x809490a2905292a1a981408121a050a89184954384a193814381a081
private theorem box17503_10_gram1155_checked : box17503_10_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1154_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1155_run (by decide +kernel)

private def box17503_10_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1154_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1156_run0 : Option (Grid 11) := box17503_10_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1156_run0_eq : (box17503_10_gram1154_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031)) = box17503_10_gram1156_run0 := by decide +kernel

private def box17503_10_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1156_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a8))).map Grid.toRows)
private def box17503_10_gram1156_run8 : Option (Grid 11) := box17503_10_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1156_run8_eq : (box17503_10_gram1156_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a8)) = box17503_10_gram1156_run8 := by decide +kernel

private theorem box17503_10_gram1156_run : box17503_10_gram1154_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031) = box17503_10_gram1156_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031 box17503_10_gram1156_run0_eq (box17503_10_gram1156_run8_eq)

def box17503_10_gram1156 : Tree 11 := .close 16 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031
private theorem box17503_10_gram1156_checked : box17503_10_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1154_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1156_run (by decide +kernel)

def box17503_10_gram1154 : Tree 11 := .split 14 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081 1 8 (138186364133098) box17503_10_gram1155 box17503_10_gram1156
private theorem box17503_10_gram1154_checked : box17503_10_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1153_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1154_run box17503_10_gram1154_left_eq box17503_10_gram1154_right_eq box17503_10_gram1155_checked box17503_10_gram1156_checked

private def box17503_10_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1153_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a251904153a851a8918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram1157_run0 : Option (Grid 11) := box17503_10_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1157_run0_eq : (box17503_10_gram1153_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a251904153a851a8918484a140a1a081)) = box17503_10_gram1157_run0 := by decide +kernel

private def box17503_10_gram1157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1157_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a054a1))).map Grid.toRows)
private def box17503_10_gram1157_run8 : Option (Grid 11) := box17503_10_gram1157_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1157_run8_eq : (box17503_10_gram1157_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a054a1)) = box17503_10_gram1157_run8 := by decide +kernel

private theorem box17503_10_gram1157_run : box17503_10_gram1153_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a054a1a251904153a851a8918484a140a1a081) = box17503_10_gram1157_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a054a1a251904153a851a8918484a140a1a081 box17503_10_gram1157_run0_eq (box17503_10_gram1157_run8_eq)

private def box17503_10_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1157_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1157_left : Option (Grid 11) := box17503_10_gram1157_leftRows.map Grid.ofRows
private theorem box17503_10_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1157_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1157_left := by decide +kernel

private def box17503_10_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1157_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1157_right : Option (Grid 11) := box17503_10_gram1157_rightRows.map Grid.ofRows
private theorem box17503_10_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1157_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1157_right := by decide +kernel

private def box17503_10_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1157_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a0814081))).map Grid.toRows)
private def box17503_10_gram1158_run0 : Option (Grid 11) := box17503_10_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1158_run0_eq : (box17503_10_gram1157_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a0814081)) = box17503_10_gram1158_run0 := by decide +kernel

private def box17503_10_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1158_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a021a0))).map Grid.toRows)
private def box17503_10_gram1158_run8 : Option (Grid 11) := box17503_10_gram1158_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1158_run8_eq : (box17503_10_gram1158_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a021a0)) = box17503_10_gram1158_run8 := by decide +kernel

private theorem box17503_10_gram1158_run : box17503_10_gram1157_left.bind (run row17503Orientation.signs 15 0x8094905292a1a981408184a021a050a89184954384a193814381a0814081) = box17503_10_gram1158_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a981408184a021a050a89184954384a193814381a0814081 box17503_10_gram1158_run0_eq (box17503_10_gram1158_run8_eq)

def box17503_10_gram1158 : Tree 11 := .close 15 0x8094905292a1a981408184a021a050a89184954384a193814381a0814081
private theorem box17503_10_gram1158_checked : box17503_10_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1157_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1158_run (by decide +kernel)

private def box17503_10_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1157_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1159_run0 : Option (Grid 11) := box17503_10_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1159_run0_eq : (box17503_10_gram1157_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031)) = box17503_10_gram1159_run0 := by decide +kernel

private def box17503_10_gram1159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1159_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a8))).map Grid.toRows)
private def box17503_10_gram1159_run8 : Option (Grid 11) := box17503_10_gram1159_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1159_run8_eq : (box17503_10_gram1159_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a091a8)) = box17503_10_gram1159_run8 := by decide +kernel

private theorem box17503_10_gram1159_run : box17503_10_gram1157_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031) = box17503_10_gram1159_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031 box17503_10_gram1159_run0_eq (box17503_10_gram1159_run8_eq)

def box17503_10_gram1159 : Tree 11 := .close 16 0x809490a2905292a1a981408121a091a850a89184954384a193814381a0818031
private theorem box17503_10_gram1159_checked : box17503_10_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1157_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1159_run (by decide +kernel)

def box17503_10_gram1157 : Tree 11 := .split 13 0xa28582a0a28582a054a1a251904153a851a8918484a140a1a081 1 8 (138186364133098) box17503_10_gram1158 box17503_10_gram1159
private theorem box17503_10_gram1157_checked : box17503_10_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1153_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1157_run box17503_10_gram1157_left_eq box17503_10_gram1157_right_eq box17503_10_gram1158_checked box17503_10_gram1159_checked

def box17503_10_gram1153 : Tree 11 := .split 2 0xa083a381 8 10 (-86218335450391) box17503_10_gram1154 box17503_10_gram1157
private theorem box17503_10_gram1153_checked : box17503_10_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1152_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1153_run box17503_10_gram1153_left_eq box17503_10_gram1153_right_eq box17503_10_gram1154_checked box17503_10_gram1157_checked

private def box17503_10_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1152_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_10_gram1160_run0 : Option (Grid 11) := box17503_10_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1160_run0_eq : (box17503_10_gram1152_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_10_gram1160_run0 := by decide +kernel

private theorem box17503_10_gram1160_run : box17503_10_gram1152_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_10_gram1160_run0 :=
  box17503_10_gram1160_run0_eq

private def box17503_10_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1160_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1160_left : Option (Grid 11) := box17503_10_gram1160_leftRows.map Grid.ofRows
private theorem box17503_10_gram1160_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1160_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1160_left := by decide +kernel

private def box17503_10_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1160_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1160_right : Option (Grid 11) := box17503_10_gram1160_rightRows.map Grid.ofRows
private theorem box17503_10_gram1160_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1160_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1160_right := by decide +kernel

private def box17503_10_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1160_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8))).map Grid.toRows)
private def box17503_10_gram1161_run0 : Option (Grid 11) := box17503_10_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1161_run0_eq : (box17503_10_gram1160_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8)) = box17503_10_gram1161_run0 := by decide +kernel

private theorem box17503_10_gram1161_run : box17503_10_gram1160_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8) = box17503_10_gram1161_run0 :=
  box17503_10_gram1161_run0_eq

private def box17503_10_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1161_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1161_left : Option (Grid 11) := box17503_10_gram1161_leftRows.map Grid.ofRows
private theorem box17503_10_gram1161_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1161_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1161_left := by decide +kernel

private def box17503_10_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1161_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1161_right : Option (Grid 11) := box17503_10_gram1161_rightRows.map Grid.ofRows
private theorem box17503_10_gram1161_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1161_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1161_right := by decide +kernel

private def box17503_10_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1161_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1162_run0 : Option (Grid 11) := box17503_10_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1162_run0_eq : (box17503_10_gram1161_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031)) = box17503_10_gram1162_run0 := by decide +kernel

private def box17503_10_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1162_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285a943954354a19381438182a053a850a8))).map Grid.toRows)
private def box17503_10_gram1162_run8 : Option (Grid 11) := box17503_10_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1162_run8_eq : (box17503_10_gram1162_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285a943954354a19381438182a053a850a8)) = box17503_10_gram1162_run8 := by decide +kernel

private def box17503_10_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1162_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285))).map Grid.toRows)
private def box17503_10_gram1162_run16 : Option (Grid 11) := box17503_10_gram1162_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1162_run16_eq : (box17503_10_gram1162_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285)) = box17503_10_gram1162_run16 := by decide +kernel

private def box17503_10_gram1162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1162_run16.bind (run row17503Orientation.signs 6 0xa092905292a19081a9419180))).map Grid.toRows)
private def box17503_10_gram1162_run24 : Option (Grid 11) := box17503_10_gram1162_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1162_run24_eq : (box17503_10_gram1162_run16.bind (run row17503Orientation.signs 6 0xa092905292a19081a9419180)) = box17503_10_gram1162_run24 := by decide +kernel

private theorem box17503_10_gram1162_run : box17503_10_gram1161_left.bind (run row17503Orientation.signs 30 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031) = box17503_10_gram1162_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031 box17503_10_gram1162_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285a943954354a19381438182a053a850a8 box17503_10_gram1162_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285 box17503_10_gram1162_run16_eq (box17503_10_gram1162_run24_eq)))

def box17503_10_gram1162 : Tree 11 := .close 30 0xa092905292a19081a9419180a920a28591a2905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031
private theorem box17503_10_gram1162_checked : box17503_10_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1161_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1162_run (by decide +kernel)

private def box17503_10_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1161_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1163_run0 : Option (Grid 11) := box17503_10_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1163_run0_eq : (box17503_10_gram1161_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031)) = box17503_10_gram1163_run0 := by decide +kernel

private def box17503_10_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1163_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_10_gram1163_run8 : Option (Grid 11) := box17503_10_gram1163_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1163_run8_eq : (box17503_10_gram1163_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a8)) = box17503_10_gram1163_run8 := by decide +kernel

private def box17503_10_gram1163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1163_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1163_run16 : Option (Grid 11) := box17503_10_gram1163_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1163_run16_eq : (box17503_10_gram1163_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a28582a0)) = box17503_10_gram1163_run16 := by decide +kernel

private theorem box17503_10_gram1163_run : box17503_10_gram1161_right.bind (run row17503Orientation.signs 23 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031) = box17503_10_gram1163_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031 box17503_10_gram1163_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a8 box17503_10_gram1163_run8_eq (box17503_10_gram1163_run16_eq))

def box17503_10_gram1163 : Tree 11 := .close 23 0x809490a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031
private theorem box17503_10_gram1163_checked : box17503_10_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1161_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1163_run (by decide +kernel)

def box17503_10_gram1161 : Tree 11 := .split 4 0x90319381a25151a8 1 8 (138186364133098) box17503_10_gram1162 box17503_10_gram1163
private theorem box17503_10_gram1161_checked : box17503_10_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1160_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1161_run box17503_10_gram1161_left_eq box17503_10_gram1161_right_eq box17503_10_gram1162_checked box17503_10_gram1163_checked

private def box17503_10_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1160_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_10_gram1164_run0 : Option (Grid 11) := box17503_10_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1164_run0_eq : (box17503_10_gram1160_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081)) = box17503_10_gram1164_run0 := by decide +kernel

private def box17503_10_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1164_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285904182a0))).map Grid.toRows)
private def box17503_10_gram1164_run8 : Option (Grid 11) := box17503_10_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1164_run8_eq : (box17503_10_gram1164_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285904182a0)) = box17503_10_gram1164_run8 := by decide +kernel

private theorem box17503_10_gram1164_run : box17503_10_gram1160_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081) = box17503_10_gram1164_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081 box17503_10_gram1164_run0_eq (box17503_10_gram1164_run8_eq)

private def box17503_10_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1164_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1164_left : Option (Grid 11) := box17503_10_gram1164_leftRows.map Grid.ofRows
private theorem box17503_10_gram1164_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1164_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1164_left := by decide +kernel

private def box17503_10_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1164_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1164_right : Option (Grid 11) := box17503_10_gram1164_rightRows.map Grid.ofRows
private theorem box17503_10_gram1164_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1164_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1164_right := by decide +kernel

private def box17503_10_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1164_left.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a981938143819081408182a042a021a051a850a891849084954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1165_run0 : Option (Grid 11) := box17503_10_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1165_run0_eq : (box17503_10_gram1164_left.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a981938143819081408182a042a021a051a850a891849084954384a193814381a0818031)) = box17503_10_gram1165_run0 := by decide +kernel

private def box17503_10_gram1165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1165_run0.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a981938143819081408182a042a021a051a850a8))).map Grid.toRows)
private def box17503_10_gram1165_run8 : Option (Grid 11) := box17503_10_gram1165_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1165_run8_eq : (box17503_10_gram1165_run0.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a981938143819081408182a042a021a051a850a8)) = box17503_10_gram1165_run8 := by decide +kernel

private def box17503_10_gram1165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1165_run8.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a9819381))).map Grid.toRows)
private def box17503_10_gram1165_run16 : Option (Grid 11) := box17503_10_gram1165_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1165_run16_eq : (box17503_10_gram1165_run8.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a9819381)) = box17503_10_gram1165_run16 := by decide +kernel

private def box17503_10_gram1165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1165_run16.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285))).map Grid.toRows)
private def box17503_10_gram1165_run24 : Option (Grid 11) := box17503_10_gram1165_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1165_run24_eq : (box17503_10_gram1165_run16.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285)) = box17503_10_gram1165_run24 := by decide +kernel

private theorem box17503_10_gram1165_run : box17503_10_gram1164_left.bind (run row17503Orientation.signs 32 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a981938143819081408182a042a021a051a850a891849084954384a193814381a0818031) = box17503_10_gram1165_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a981938143819081408182a042a021a051a850a891849084954384a193814381a0818031 box17503_10_gram1165_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a981938143819081408182a042a021a051a850a8 box17503_10_gram1165_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a9819381 box17503_10_gram1165_run16_eq (box17503_10_gram1165_run24_eq)))

def box17503_10_gram1165 : Tree 11 := .close 32 0xa9219180a9402140a92042984098a28592859543905254a192a142a1a981938143819081408182a042a021a051a850a891849084954384a193814381a0818031
private theorem box17503_10_gram1165_checked : box17503_10_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1164_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1165_run (by decide +kernel)

private def box17503_10_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1164_right.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1166_run0 : Option (Grid 11) := box17503_10_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1166_run0_eq : (box17503_10_gram1164_right.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031)) = box17503_10_gram1166_run0 := by decide +kernel

private def box17503_10_gram1166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1166_run0.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a92091a2905292a1a981908121a091a850a8))).map Grid.toRows)
private def box17503_10_gram1166_run8 : Option (Grid 11) := box17503_10_gram1166_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1166_run8_eq : (box17503_10_gram1166_run0.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a92091a2905292a1a981908121a091a850a8)) = box17503_10_gram1166_run8 := by decide +kernel

private def box17503_10_gram1166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1166_run8.bind (run row17503Orientation.signs 7 0x90a2a09292a19081a9419180a920))).map Grid.toRows)
private def box17503_10_gram1166_run16 : Option (Grid 11) := box17503_10_gram1166_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1166_run16_eq : (box17503_10_gram1166_run8.bind (run row17503Orientation.signs 7 0x90a2a09292a19081a9419180a920)) = box17503_10_gram1166_run16 := by decide +kernel

private theorem box17503_10_gram1166_run : box17503_10_gram1164_right.bind (run row17503Orientation.signs 23 0x90a2a09292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031) = box17503_10_gram1166_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a09292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031 box17503_10_gram1166_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a09292a19081a9419180a92091a2905292a1a981908121a091a850a8 box17503_10_gram1166_run8_eq (box17503_10_gram1166_run16_eq))

def box17503_10_gram1166 : Tree 11 := .close 23 0x90a2a09292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031
private theorem box17503_10_gram1166_checked : box17503_10_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1164_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1166_run (by decide +kernel)

def box17503_10_gram1164 : Tree 11 := .split 15 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a381a081 1 8 (138186364133098) box17503_10_gram1165 box17503_10_gram1166
private theorem box17503_10_gram1164_checked : box17503_10_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1160_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1164_run box17503_10_gram1164_left_eq box17503_10_gram1164_right_eq box17503_10_gram1165_checked box17503_10_gram1166_checked

def box17503_10_gram1160 : Tree 11 := .split 2 0x91a451a4 8 10 (-86218335450391) box17503_10_gram1161 box17503_10_gram1164
private theorem box17503_10_gram1160_checked : box17503_10_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1152_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1160_run box17503_10_gram1160_left_eq box17503_10_gram1160_right_eq box17503_10_gram1161_checked box17503_10_gram1164_checked

def box17503_10_gram1152 : Tree 11 := .split 1 0x8031 1 10 (136319630653016) box17503_10_gram1153 box17503_10_gram1160
private theorem box17503_10_gram1152_checked : box17503_10_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1146_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1152_run box17503_10_gram1152_left_eq box17503_10_gram1152_right_eq box17503_10_gram1153_checked box17503_10_gram1160_checked

def box17503_10_gram1146 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1147 box17503_10_gram1152
private theorem box17503_10_gram1146_checked : box17503_10_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1145_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1146_run box17503_10_gram1146_left_eq box17503_10_gram1146_right_eq box17503_10_gram1147_checked box17503_10_gram1152_checked

private theorem box17503_10_gram1167_run : box17503_10_gram1145_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1145_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1145_right

private def box17503_10_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1145_right 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1167_left : Option (Grid 11) := box17503_10_gram1167_leftRows.map Grid.ofRows
private theorem box17503_10_gram1167_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1145_right 0 0 1 8 (126034387028458) false = box17503_10_gram1167_left := by decide +kernel

private def box17503_10_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1145_right 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1167_right : Option (Grid 11) := box17503_10_gram1167_rightRows.map Grid.ofRows
private theorem box17503_10_gram1167_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1145_right 0 0 1 8 (126034387028458) true = box17503_10_gram1167_right := by decide +kernel

private def box17503_10_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1167_left.bind (run row17503Orientation.signs 8 0x90319184408184a040a19381a0818031))).map Grid.toRows)
private def box17503_10_gram1168_run0 : Option (Grid 11) := box17503_10_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1168_run0_eq : (box17503_10_gram1167_left.bind (run row17503Orientation.signs 8 0x90319184408184a040a19381a0818031)) = box17503_10_gram1168_run0 := by decide +kernel

private theorem box17503_10_gram1168_run : box17503_10_gram1167_left.bind (run row17503Orientation.signs 8 0x90319184408184a040a19381a0818031) = box17503_10_gram1168_run0 :=
  box17503_10_gram1168_run0_eq

private def box17503_10_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1168_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1168_left : Option (Grid 11) := box17503_10_gram1168_leftRows.map Grid.ofRows
private theorem box17503_10_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1168_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1168_left := by decide +kernel

private def box17503_10_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1168_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1168_right : Option (Grid 11) := box17503_10_gram1168_rightRows.map Grid.ofRows
private theorem box17503_10_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1168_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1168_right := by decide +kernel

private def box17503_10_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1168_left.bind (run row17503Orientation.signs 8 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a09580a28591849084938184a082a091844081a25184a021a051a850a8a381a081))).map Grid.toRows)
private def box17503_10_gram1169_run0 : Option (Grid 11) := box17503_10_gram1169_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1169_run0_eq : (box17503_10_gram1168_left.bind (run row17503Orientation.signs 8 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a09580a28591849084938184a082a091844081a25184a021a051a850a8a381a081)) = box17503_10_gram1169_run0 := by decide +kernel

private def box17503_10_gram1169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1169_run0.bind (run row17503Orientation.signs 8 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a09580a28591849084938184a082a09184))).map Grid.toRows)
private def box17503_10_gram1169_run8 : Option (Grid 11) := box17503_10_gram1169_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1169_run8_eq : (box17503_10_gram1169_run0.bind (run row17503Orientation.signs 8 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a09580a28591849084938184a082a09184)) = box17503_10_gram1169_run8 := by decide +kernel

private def box17503_10_gram1169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1169_run8.bind (run row17503Orientation.signs 8 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a0))).map Grid.toRows)
private def box17503_10_gram1169_run16 : Option (Grid 11) := box17503_10_gram1169_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1169_run16_eq : (box17503_10_gram1169_run8.bind (run row17503Orientation.signs 8 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a0)) = box17503_10_gram1169_run16 := by decide +kernel

private def box17503_10_gram1169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1169_run16.bind (run row17503Orientation.signs 8 0x90a2904292a1908142a021a09180a940a9204298))).map Grid.toRows)
private def box17503_10_gram1169_run24 : Option (Grid 11) := box17503_10_gram1169_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1169_run24_eq : (box17503_10_gram1169_run16.bind (run row17503Orientation.signs 8 0x90a2904292a1908142a021a09180a940a9204298)) = box17503_10_gram1169_run24 := by decide +kernel

private def box17503_10_gram1169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1169_run24.bind (run row17503Orientation.signs 2 0x90a29042))).map Grid.toRows)
private def box17503_10_gram1169_run32 : Option (Grid 11) := box17503_10_gram1169_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1169_run32_eq : (box17503_10_gram1169_run24.bind (run row17503Orientation.signs 2 0x90a29042)) = box17503_10_gram1169_run32 := by decide +kernel

private theorem box17503_10_gram1169_run : box17503_10_gram1168_left.bind (run row17503Orientation.signs 34 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a09580a28591849084938184a082a091844081a25184a021a051a850a8a381a081) = box17503_10_gram1169_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a09580a28591849084938184a082a091844081a25184a021a051a850a8a381a081 box17503_10_gram1169_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a09580a28591849084938184a082a09184 box17503_10_gram1169_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a0 box17503_10_gram1169_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2904292a1908142a021a09180a940a9204298 box17503_10_gram1169_run24_eq (box17503_10_gram1169_run32_eq))))

def box17503_10_gram1169 : Tree 11 := .close 34 0x90a2904292a1908142a021a09180a940a9204298a2859052a9814081923182a032a021a09580a28591849084938184a082a091844081a25184a021a051a850a8a381a081
private theorem box17503_10_gram1169_checked : box17503_10_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1168_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1169_run (by decide +kernel)

private def box17503_10_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1168_right.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a2859285938143819081408182a042a09580a285918484a082a09084a25151a850a851a4a041))).map Grid.toRows)
private def box17503_10_gram1170_run0 : Option (Grid 11) := box17503_10_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1170_run0_eq : (box17503_10_gram1168_right.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a2859285938143819081408182a042a09580a285918484a082a09084a25151a850a851a4a041)) = box17503_10_gram1170_run0 := by decide +kernel

private def box17503_10_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1170_run0.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a2859285938143819081408182a042a09580a2859184))).map Grid.toRows)
private def box17503_10_gram1170_run8 : Option (Grid 11) := box17503_10_gram1170_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1170_run8_eq : (box17503_10_gram1170_run0.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a2859285938143819081408182a042a09580a2859184)) = box17503_10_gram1170_run8 := by decide +kernel

private def box17503_10_gram1170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1170_run8.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a28592859381))).map Grid.toRows)
private def box17503_10_gram1170_run16 : Option (Grid 11) := box17503_10_gram1170_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1170_run16_eq : (box17503_10_gram1170_run8.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a28592859381)) = box17503_10_gram1170_run16 := by decide +kernel

private def box17503_10_gram1170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1170_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_10_gram1170_run24 : Option (Grid 11) := box17503_10_gram1170_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1170_run24_eq : (box17503_10_gram1170_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_10_gram1170_run24 := by decide +kernel

private theorem box17503_10_gram1170_run : box17503_10_gram1168_right.bind (run row17503Orientation.signs 26 0x80949052923121a0958032404298a2859285938143819081408182a042a09580a285918484a082a09084a25151a850a851a4a041) = box17503_10_gram1170_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x80949052923121a0958032404298a2859285938143819081408182a042a09580a285918484a082a09084a25151a850a851a4a041 box17503_10_gram1170_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x80949052923121a0958032404298a2859285938143819081408182a042a09580a2859184 box17503_10_gram1170_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x80949052923121a0958032404298a28592859381 box17503_10_gram1170_run16_eq (box17503_10_gram1170_run24_eq)))

def box17503_10_gram1170 : Tree 11 := .close 26 0x80949052923121a0958032404298a2859285938143819081408182a042a09580a285918484a082a09084a25151a850a851a4a041
private theorem box17503_10_gram1170_checked : box17503_10_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1168_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1170_run (by decide +kernel)

def box17503_10_gram1168 : Tree 11 := .split 8 0x90319184408184a040a19381a0818031 1 10 (136319630653016) box17503_10_gram1169 box17503_10_gram1170
private theorem box17503_10_gram1168_checked : box17503_10_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1167_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1168_run box17503_10_gram1168_left_eq box17503_10_gram1168_right_eq box17503_10_gram1169_checked box17503_10_gram1170_checked

private def box17503_10_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1167_right.bind (run row17503Orientation.signs 3 0xa081a0838031))).map Grid.toRows)
private def box17503_10_gram1171_run0 : Option (Grid 11) := box17503_10_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1171_run0_eq : (box17503_10_gram1167_right.bind (run row17503Orientation.signs 3 0xa081a0838031)) = box17503_10_gram1171_run0 := by decide +kernel

private theorem box17503_10_gram1171_run : box17503_10_gram1167_right.bind (run row17503Orientation.signs 3 0xa081a0838031) = box17503_10_gram1171_run0 :=
  box17503_10_gram1171_run0_eq

private def box17503_10_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1171_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1171_left : Option (Grid 11) := box17503_10_gram1171_leftRows.map Grid.ofRows
private theorem box17503_10_gram1171_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1171_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1171_left := by decide +kernel

private def box17503_10_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1171_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1171_right : Option (Grid 11) := box17503_10_gram1171_rightRows.map Grid.ofRows
private theorem box17503_10_gram1171_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1171_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1171_right := by decide +kernel

private def box17503_10_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1171_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285425182a054a1a25151a840a1a081))).map Grid.toRows)
private def box17503_10_gram1172_run0 : Option (Grid 11) := box17503_10_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1172_run0_eq : (box17503_10_gram1171_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285425182a054a1a25151a840a1a081)) = box17503_10_gram1172_run0 := by decide +kernel

private def box17503_10_gram1172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1172_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1172_run8 : Option (Grid 11) := box17503_10_gram1172_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1172_run8_eq : (box17503_10_gram1172_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_10_gram1172_run8 := by decide +kernel

private theorem box17503_10_gram1172_run : box17503_10_gram1171_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a285425182a054a1a25151a840a1a081) = box17503_10_gram1172_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a285425182a054a1a25151a840a1a081 box17503_10_gram1172_run0_eq (box17503_10_gram1172_run8_eq)

private def box17503_10_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1172_run8 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1172_left : Option (Grid 11) := box17503_10_gram1172_leftRows.map Grid.ofRows
private theorem box17503_10_gram1172_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1172_run8 0 0 8 10 (-61167687849078) false = box17503_10_gram1172_left := by decide +kernel

private def box17503_10_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1172_run8 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1172_right : Option (Grid 11) := box17503_10_gram1172_rightRows.map Grid.ofRows
private theorem box17503_10_gram1172_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1172_run8 0 0 8 10 (-61167687849078) true = box17503_10_gram1172_right := by decide +kernel

private def box17503_10_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1172_left.bind (run row17503Orientation.signs 8 0x53a8a32121a03280a28582a0a285918484a082a0a285))).map Grid.toRows)
private def box17503_10_gram1173_run0 : Option (Grid 11) := box17503_10_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1173_run0_eq : (box17503_10_gram1172_left.bind (run row17503Orientation.signs 8 0x53a8a32121a03280a28582a0a285918484a082a0a285)) = box17503_10_gram1173_run0 := by decide +kernel

private def box17503_10_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1173_run0.bind (run row17503Orientation.signs 3 0x53a8a32121a0))).map Grid.toRows)
private def box17503_10_gram1173_run8 : Option (Grid 11) := box17503_10_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1173_run8_eq : (box17503_10_gram1173_run0.bind (run row17503Orientation.signs 3 0x53a8a32121a0)) = box17503_10_gram1173_run8 := by decide +kernel

private theorem box17503_10_gram1173_run : box17503_10_gram1172_left.bind (run row17503Orientation.signs 11 0x53a8a32121a03280a28582a0a285918484a082a0a285) = box17503_10_gram1173_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a8a32121a03280a28582a0a285918484a082a0a285 box17503_10_gram1173_run0_eq (box17503_10_gram1173_run8_eq)

private def box17503_10_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1173_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1173_left : Option (Grid 11) := box17503_10_gram1173_leftRows.map Grid.ofRows
private theorem box17503_10_gram1173_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1173_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1173_left := by decide +kernel

private def box17503_10_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1173_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1173_right : Option (Grid 11) := box17503_10_gram1173_rightRows.map Grid.ofRows
private theorem box17503_10_gram1173_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1173_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1173_right := by decide +kernel

private def box17503_10_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1173_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a050a89184954384a193814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1174_run0 : Option (Grid 11) := box17503_10_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1174_run0_eq : (box17503_10_gram1173_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a050a89184954384a193814381a08140818031)) = box17503_10_gram1174_run0 := by decide +kernel

private def box17503_10_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1174_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a050a8))).map Grid.toRows)
private def box17503_10_gram1174_run8 : Option (Grid 11) := box17503_10_gram1174_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1174_run8_eq : (box17503_10_gram1174_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a050a8)) = box17503_10_gram1174_run8 := by decide +kernel

private theorem box17503_10_gram1174_run : box17503_10_gram1173_left.bind (run row17503Orientation.signs 15 0x8094905292a1a981408184a050a89184954384a193814381a08140818031) = box17503_10_gram1174_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a981408184a050a89184954384a193814381a08140818031 box17503_10_gram1174_run0_eq (box17503_10_gram1174_run8_eq)

def box17503_10_gram1174 : Tree 11 := .close 15 0x8094905292a1a981408184a050a89184954384a193814381a08140818031
private theorem box17503_10_gram1174_checked : box17503_10_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1173_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1174_run (by decide +kernel)

private def box17503_10_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1173_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1175_run0 : Option (Grid 11) := box17503_10_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1175_run0_eq : (box17503_10_gram1173_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031)) = box17503_10_gram1175_run0 := by decide +kernel

private def box17503_10_gram1175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1175_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a8))).map Grid.toRows)
private def box17503_10_gram1175_run8 : Option (Grid 11) := box17503_10_gram1175_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1175_run8_eq : (box17503_10_gram1175_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a8)) = box17503_10_gram1175_run8 := by decide +kernel

private theorem box17503_10_gram1175_run : box17503_10_gram1173_right.bind (run row17503Orientation.signs 16 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031) = box17503_10_gram1175_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031 box17503_10_gram1175_run0_eq (box17503_10_gram1175_run8_eq)

def box17503_10_gram1175 : Tree 11 := .close 16 0x8094905292a1a981408184a021a050a89184954384a193814381a08140818031
private theorem box17503_10_gram1175_checked : box17503_10_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1173_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1175_run (by decide +kernel)

def box17503_10_gram1173 : Tree 11 := .split 11 0x53a8a32121a03280a28582a0a285918484a082a0a285 1 8 (138186364133098) box17503_10_gram1174 box17503_10_gram1175
private theorem box17503_10_gram1173_checked : box17503_10_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1172_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1173_run box17503_10_gram1173_left_eq box17503_10_gram1173_right_eq box17503_10_gram1174_checked box17503_10_gram1175_checked

private def box17503_10_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1172_right.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1a9814381408184a082a021a075a851a8a285918487a384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_10_gram1176_run0 : Option (Grid 11) := box17503_10_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1176_run0_eq : (box17503_10_gram1172_right.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1a9814381408184a082a021a075a851a8a285918487a384a140a1a381a08182a0)) = box17503_10_gram1176_run0 := by decide +kernel

private def box17503_10_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1176_run0.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1a9814381408184a082a021a075a851a8))).map Grid.toRows)
private def box17503_10_gram1176_run8 : Option (Grid 11) := box17503_10_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1176_run8_eq : (box17503_10_gram1176_run0.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1a9814381408184a082a021a075a851a8)) = box17503_10_gram1176_run8 := by decide +kernel

private def box17503_10_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1176_run8.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1))).map Grid.toRows)
private def box17503_10_gram1176_run16 : Option (Grid 11) := box17503_10_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1176_run16_eq : (box17503_10_gram1176_run8.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1)) = box17503_10_gram1176_run16 := by decide +kernel

private def box17503_10_gram1176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1176_run16.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a0))).map Grid.toRows)
private def box17503_10_gram1176_run24 : Option (Grid 11) := box17503_10_gram1176_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1176_run24_eq : (box17503_10_gram1176_run16.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a0)) = box17503_10_gram1176_run24 := by decide +kernel

private def box17503_10_gram1176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1176_run24.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a1))).map Grid.toRows)
private def box17503_10_gram1176_run32 : Option (Grid 11) := box17503_10_gram1176_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1176_run32_eq : (box17503_10_gram1176_run24.bind (run row17503Orientation.signs 8 0xa241429821a772969276a28597a421a49243a98274a192a1)) = box17503_10_gram1176_run32 := by decide +kernel

private def box17503_10_gram1176_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1176_run32.bind (run row17503Orientation.signs 4 0xa241429821a77296))).map Grid.toRows)
private def box17503_10_gram1176_run40 : Option (Grid 11) := box17503_10_gram1176_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1176_run40_eq : (box17503_10_gram1176_run32.bind (run row17503Orientation.signs 4 0xa241429821a77296)) = box17503_10_gram1176_run40 := by decide +kernel

private theorem box17503_10_gram1176_run : box17503_10_gram1172_right.bind (run row17503Orientation.signs 44 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1a9814381408184a082a021a075a851a8a285918487a384a140a1a381a08182a0) = box17503_10_gram1176_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1a9814381408184a082a021a075a851a8a285918487a384a140a1a381a08182a0 box17503_10_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1a9814381408184a082a021a075a851a8 box17503_10_gram1176_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1 box17503_10_gram1176_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a0 box17503_10_gram1176_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa241429821a772969276a28597a421a49243a98274a192a1 box17503_10_gram1176_run32_eq (box17503_10_gram1176_run40_eq)))))

def box17503_10_gram1176 : Tree 11 := .close 44 0xa241429821a772969276a28597a421a49243a98274a192a172a142a1a9819381745184a082a021a032404298a2859184a98275a192a142a1a9814381408184a082a021a075a851a8a285918487a384a140a1a381a08182a0
private theorem box17503_10_gram1176_checked : box17503_10_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1172_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1176_run (by decide +kernel)

def box17503_10_gram1172 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a285425182a054a1a25151a840a1a081 8 10 (-61167687849078) box17503_10_gram1173 box17503_10_gram1176
private theorem box17503_10_gram1172_checked : box17503_10_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1171_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1172_run box17503_10_gram1172_left_eq box17503_10_gram1172_right_eq box17503_10_gram1173_checked box17503_10_gram1176_checked

private def box17503_10_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1171_right.bind (run row17503Orientation.signs 6 0x82a0a25151a891a451a4a041))).map Grid.toRows)
private def box17503_10_gram1177_run0 : Option (Grid 11) := box17503_10_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1177_run0_eq : (box17503_10_gram1171_right.bind (run row17503Orientation.signs 6 0x82a0a25151a891a451a4a041)) = box17503_10_gram1177_run0 := by decide +kernel

private theorem box17503_10_gram1177_run : box17503_10_gram1171_right.bind (run row17503Orientation.signs 6 0x82a0a25151a891a451a4a041) = box17503_10_gram1177_run0 :=
  box17503_10_gram1177_run0_eq

private def box17503_10_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1177_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1177_left : Option (Grid 11) := box17503_10_gram1177_leftRows.map Grid.ofRows
private theorem box17503_10_gram1177_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1177_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1177_left := by decide +kernel

private def box17503_10_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1177_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1177_right : Option (Grid 11) := box17503_10_gram1177_rightRows.map Grid.ofRows
private theorem box17503_10_gram1177_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1177_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1177_right := by decide +kernel

private def box17503_10_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1177_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a28554a1408182a053a8a28584a1a381))).map Grid.toRows)
private def box17503_10_gram1178_run0 : Option (Grid 11) := box17503_10_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1178_run0_eq : (box17503_10_gram1177_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a28554a1408182a053a8a28584a1a381)) = box17503_10_gram1178_run0 := by decide +kernel

private def box17503_10_gram1178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1178_run0.bind (run row17503Orientation.signs 5 0xa28582a0a285904182a0))).map Grid.toRows)
private def box17503_10_gram1178_run8 : Option (Grid 11) := box17503_10_gram1178_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1178_run8_eq : (box17503_10_gram1178_run0.bind (run row17503Orientation.signs 5 0xa28582a0a285904182a0)) = box17503_10_gram1178_run8 := by decide +kernel

private theorem box17503_10_gram1178_run : box17503_10_gram1177_left.bind (run row17503Orientation.signs 13 0xa28582a0a285904182a0a28554a1408182a053a8a28584a1a381) = box17503_10_gram1178_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a285904182a0a28554a1408182a053a8a28584a1a381 box17503_10_gram1178_run0_eq (box17503_10_gram1178_run8_eq)

private def box17503_10_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1178_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1178_left : Option (Grid 11) := box17503_10_gram1178_leftRows.map Grid.ofRows
private theorem box17503_10_gram1178_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1178_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1178_left := by decide +kernel

private def box17503_10_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1178_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1178_right : Option (Grid 11) := box17503_10_gram1178_rightRows.map Grid.ofRows
private theorem box17503_10_gram1178_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1178_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1178_right := by decide +kernel

private def box17503_10_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1178_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1179_run0 : Option (Grid 11) := box17503_10_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1179_run0_eq : (box17503_10_gram1178_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_10_gram1179_run0 := by decide +kernel

private def box17503_10_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1179_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0))).map Grid.toRows)
private def box17503_10_gram1179_run8 : Option (Grid 11) := box17503_10_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1179_run8_eq : (box17503_10_gram1179_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0)) = box17503_10_gram1179_run8 := by decide +kernel

private theorem box17503_10_gram1179_run : box17503_10_gram1178_left.bind (run row17503Orientation.signs 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031) = box17503_10_gram1179_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a981408121a050a89184954384a193814381a0818031 box17503_10_gram1179_run0_eq (box17503_10_gram1179_run8_eq)

def box17503_10_gram1179 : Tree 11 := .close 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_10_gram1179_checked : box17503_10_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1178_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1179_run (by decide +kernel)

private def box17503_10_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1178_right.bind (run row17503Orientation.signs 8 0x9052504292a190a1a041a940a92042984098a285928590849543905254a192a1a98193814381408182a021a051a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1180_run0 : Option (Grid 11) := box17503_10_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1180_run0_eq : (box17503_10_gram1178_right.bind (run row17503Orientation.signs 8 0x9052504292a190a1a041a940a92042984098a285928590849543905254a192a1a98193814381408182a021a051a850a89184954384a193814381a0818031)) = box17503_10_gram1180_run0 := by decide +kernel

private def box17503_10_gram1180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1180_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a1a041a940a92042984098a285928590849543905254a192a1a98193814381408182a021a051a8))).map Grid.toRows)
private def box17503_10_gram1180_run8 : Option (Grid 11) := box17503_10_gram1180_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1180_run8_eq : (box17503_10_gram1180_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a1a041a940a92042984098a285928590849543905254a192a1a98193814381408182a021a051a8)) = box17503_10_gram1180_run8 := by decide +kernel

private def box17503_10_gram1180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1180_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a1a041a940a92042984098a285928590849543905254a1))).map Grid.toRows)
private def box17503_10_gram1180_run16 : Option (Grid 11) := box17503_10_gram1180_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1180_run16_eq : (box17503_10_gram1180_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a1a041a940a92042984098a285928590849543905254a1)) = box17503_10_gram1180_run16 := by decide +kernel

private def box17503_10_gram1180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1180_run16.bind (run row17503Orientation.signs 7 0x9052504292a190a1a041a940a920))).map Grid.toRows)
private def box17503_10_gram1180_run24 : Option (Grid 11) := box17503_10_gram1180_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1180_run24_eq : (box17503_10_gram1180_run16.bind (run row17503Orientation.signs 7 0x9052504292a190a1a041a940a920)) = box17503_10_gram1180_run24 := by decide +kernel

private theorem box17503_10_gram1180_run : box17503_10_gram1178_right.bind (run row17503Orientation.signs 31 0x9052504292a190a1a041a940a92042984098a285928590849543905254a192a1a98193814381408182a021a051a850a89184954384a193814381a0818031) = box17503_10_gram1180_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9052504292a190a1a041a940a92042984098a285928590849543905254a192a1a98193814381408182a021a051a850a89184954384a193814381a0818031 box17503_10_gram1180_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9052504292a190a1a041a940a92042984098a285928590849543905254a192a1a98193814381408182a021a051a8 box17503_10_gram1180_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9052504292a190a1a041a940a92042984098a285928590849543905254a1 box17503_10_gram1180_run16_eq (box17503_10_gram1180_run24_eq)))

def box17503_10_gram1180 : Tree 11 := .close 31 0x9052504292a190a1a041a940a92042984098a285928590849543905254a192a1a98193814381408182a021a051a850a89184954384a193814381a0818031
private theorem box17503_10_gram1180_checked : box17503_10_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1178_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1180_run (by decide +kernel)

def box17503_10_gram1178 : Tree 11 := .split 13 0xa28582a0a285904182a0a28554a1408182a053a8a28584a1a381 1 8 (138186364133098) box17503_10_gram1179 box17503_10_gram1180
private theorem box17503_10_gram1178_checked : box17503_10_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1177_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1178_run box17503_10_gram1178_left_eq box17503_10_gram1178_right_eq box17503_10_gram1179_checked box17503_10_gram1180_checked

private def box17503_10_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1177_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0918454a1a251904184a053a851a840a1a381a081))).map Grid.toRows)
private def box17503_10_gram1181_run0 : Option (Grid 11) := box17503_10_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1181_run0_eq : (box17503_10_gram1177_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0918454a1a251904184a053a851a840a1a381a081)) = box17503_10_gram1181_run0 := by decide +kernel

private def box17503_10_gram1181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1181_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0918454a1))).map Grid.toRows)
private def box17503_10_gram1181_run8 : Option (Grid 11) := box17503_10_gram1181_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1181_run8_eq : (box17503_10_gram1181_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0918454a1)) = box17503_10_gram1181_run8 := by decide +kernel

private theorem box17503_10_gram1181_run : box17503_10_gram1177_right.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a0918454a1a251904184a053a851a840a1a381a081) = box17503_10_gram1181_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0918454a1a251904184a053a851a840a1a381a081 box17503_10_gram1181_run0_eq (box17503_10_gram1181_run8_eq)

private def box17503_10_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1181_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1181_left : Option (Grid 11) := box17503_10_gram1181_leftRows.map Grid.ofRows
private theorem box17503_10_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1181_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1181_left := by decide +kernel

private def box17503_10_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1181_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1181_right : Option (Grid 11) := box17503_10_gram1181_rightRows.map Grid.ofRows
private theorem box17503_10_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1181_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1181_right := by decide +kernel

private def box17503_10_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1181_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1182_run0 : Option (Grid 11) := box17503_10_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1182_run0_eq : (box17503_10_gram1181_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031)) = box17503_10_gram1182_run0 := by decide +kernel

private def box17503_10_gram1182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1182_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a021a0))).map Grid.toRows)
private def box17503_10_gram1182_run8 : Option (Grid 11) := box17503_10_gram1182_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1182_run8_eq : (box17503_10_gram1182_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a021a0)) = box17503_10_gram1182_run8 := by decide +kernel

private theorem box17503_10_gram1182_run : box17503_10_gram1181_left.bind (run row17503Orientation.signs 15 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031) = box17503_10_gram1182_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031 box17503_10_gram1182_run0_eq (box17503_10_gram1182_run8_eq)

def box17503_10_gram1182 : Tree 11 := .close 15 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031
private theorem box17503_10_gram1182_checked : box17503_10_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1181_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1182_run (by decide +kernel)

private def box17503_10_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1181_right.bind (run row17503Orientation.signs 8 0x84104098905292a1a98121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1183_run0 : Option (Grid 11) := box17503_10_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1183_run0_eq : (box17503_10_gram1181_right.bind (run row17503Orientation.signs 8 0x84104098905292a1a98121a050a89184954384a193814381a0818031)) = box17503_10_gram1183_run0 := by decide +kernel

private def box17503_10_gram1183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1183_run0.bind (run row17503Orientation.signs 6 0x84104098905292a1a98121a0))).map Grid.toRows)
private def box17503_10_gram1183_run8 : Option (Grid 11) := box17503_10_gram1183_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1183_run8_eq : (box17503_10_gram1183_run0.bind (run row17503Orientation.signs 6 0x84104098905292a1a98121a0)) = box17503_10_gram1183_run8 := by decide +kernel

private theorem box17503_10_gram1183_run : box17503_10_gram1181_right.bind (run row17503Orientation.signs 14 0x84104098905292a1a98121a050a89184954384a193814381a0818031) = box17503_10_gram1183_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84104098905292a1a98121a050a89184954384a193814381a0818031 box17503_10_gram1183_run0_eq (box17503_10_gram1183_run8_eq)

def box17503_10_gram1183 : Tree 11 := .close 14 0x84104098905292a1a98121a050a89184954384a193814381a0818031
private theorem box17503_10_gram1183_checked : box17503_10_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1181_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1183_run (by decide +kernel)

def box17503_10_gram1181 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a0918454a1a251904184a053a851a840a1a381a081 1 8 (138186364133098) box17503_10_gram1182 box17503_10_gram1183
private theorem box17503_10_gram1181_checked : box17503_10_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1177_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1181_run box17503_10_gram1181_left_eq box17503_10_gram1181_right_eq box17503_10_gram1182_checked box17503_10_gram1183_checked

def box17503_10_gram1177 : Tree 11 := .split 6 0x82a0a25151a891a451a4a041 8 10 (-61167687849078) box17503_10_gram1178 box17503_10_gram1181
private theorem box17503_10_gram1177_checked : box17503_10_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1171_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1177_run box17503_10_gram1177_left_eq box17503_10_gram1177_right_eq box17503_10_gram1178_checked box17503_10_gram1181_checked

def box17503_10_gram1171 : Tree 11 := .split 3 0xa081a0838031 1 10 (136319630653016) box17503_10_gram1172 box17503_10_gram1177
private theorem box17503_10_gram1171_checked : box17503_10_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1167_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1171_run box17503_10_gram1171_left_eq box17503_10_gram1171_right_eq box17503_10_gram1172_checked box17503_10_gram1177_checked

def box17503_10_gram1167 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1168 box17503_10_gram1171
private theorem box17503_10_gram1167_checked : box17503_10_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1145_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1167_run box17503_10_gram1167_left_eq box17503_10_gram1167_right_eq box17503_10_gram1168_checked box17503_10_gram1171_checked

def box17503_10_gram1145 : Tree 11 := .split 2 0x51a4a041 8 10 (-73693011649734) box17503_10_gram1146 box17503_10_gram1167
theorem box17503_10_gram1145_checked : box17503_10_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1123_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1145_run box17503_10_gram1145_left_eq box17503_10_gram1145_right_eq box17503_10_gram1146_checked box17503_10_gram1167_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
