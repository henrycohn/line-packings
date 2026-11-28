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
private theorem box17503_15_gram1454_run : box17503_15_gram1453_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1453_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1453_left

private def box17503_15_gram1454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1453_left 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram1454_left : Option (Grid 11) := box17503_15_gram1454_leftRows.map Grid.ofRows
private theorem box17503_15_gram1454_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1453_left 0 0 8 10 (-78309170554478) false = box17503_15_gram1454_left := by decide +kernel

private def box17503_15_gram1454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1453_left 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram1454_right : Option (Grid 11) := box17503_15_gram1454_rightRows.map Grid.ofRows
private theorem box17503_15_gram1454_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1453_left 0 0 8 10 (-78309170554478) true = box17503_15_gram1454_right := by decide +kernel

private theorem box17503_15_gram1455_run : box17503_15_gram1454_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1454_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1454_left

private def box17503_15_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1454_left 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1455_left : Option (Grid 11) := box17503_15_gram1455_leftRows.map Grid.ofRows
private theorem box17503_15_gram1455_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1454_left 0 0 1 8 (129488755795221) false = box17503_15_gram1455_left := by decide +kernel

private def box17503_15_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1454_left 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1455_right : Option (Grid 11) := box17503_15_gram1455_rightRows.map Grid.ofRows
private theorem box17503_15_gram1455_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1454_left 0 0 1 8 (129488755795221) true = box17503_15_gram1455_right := by decide +kernel

private def box17503_15_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1455_left.bind (run row17503Orientation.signs 8 0x9041918484a05183a081408153a8a08384a1a38187318031))).map Grid.toRows)
private def box17503_15_gram1456_run0 : Option (Grid 11) := box17503_15_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1456_run0_eq : (box17503_15_gram1455_left.bind (run row17503Orientation.signs 8 0x9041918484a05183a081408153a8a08384a1a38187318031)) = box17503_15_gram1456_run0 := by decide +kernel

private def box17503_15_gram1456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1456_run0.bind (run row17503Orientation.signs 4 0x9041918484a05183))).map Grid.toRows)
private def box17503_15_gram1456_run8 : Option (Grid 11) := box17503_15_gram1456_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1456_run8_eq : (box17503_15_gram1456_run0.bind (run row17503Orientation.signs 4 0x9041918484a05183)) = box17503_15_gram1456_run8 := by decide +kernel

private theorem box17503_15_gram1456_run : box17503_15_gram1455_left.bind (run row17503Orientation.signs 12 0x9041918484a05183a081408153a8a08384a1a38187318031) = box17503_15_gram1456_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9041918484a05183a081408153a8a08384a1a38187318031 box17503_15_gram1456_run0_eq (box17503_15_gram1456_run8_eq)

private def box17503_15_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1456_run8 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1456_left : Option (Grid 11) := box17503_15_gram1456_leftRows.map Grid.ofRows
private theorem box17503_15_gram1456_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1456_run8 0 0 1 10 (115145091884018) false = box17503_15_gram1456_left := by decide +kernel

private def box17503_15_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1456_run8 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1456_right : Option (Grid 11) := box17503_15_gram1456_rightRows.map Grid.ofRows
private theorem box17503_15_gram1456_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1456_run8 0 0 1 10 (115145091884018) true = box17503_15_gram1456_right := by decide +kernel

private def box17503_15_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1456_left.bind (run row17503Orientation.signs 7 0x4081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1457_run0 : Option (Grid 11) := box17503_15_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1457_run0_eq : (box17503_15_gram1456_left.bind (run row17503Orientation.signs 7 0x4081a25151a887a384a1a381a081)) = box17503_15_gram1457_run0 := by decide +kernel

private theorem box17503_15_gram1457_run : box17503_15_gram1456_left.bind (run row17503Orientation.signs 7 0x4081a25151a887a384a1a381a081) = box17503_15_gram1457_run0 :=
  box17503_15_gram1457_run0_eq

private def box17503_15_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1457_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1457_left : Option (Grid 11) := box17503_15_gram1457_leftRows.map Grid.ofRows
private theorem box17503_15_gram1457_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1457_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1457_left := by decide +kernel

private def box17503_15_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1457_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1457_right : Option (Grid 11) := box17503_15_gram1457_rightRows.map Grid.ofRows
private theorem box17503_15_gram1457_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1457_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1457_right := by decide +kernel

private def box17503_15_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1457_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a0958050a8a0879276a28591849084978140817251873184a082a075a851a8a08791847183708387a1408184a0))).map Grid.toRows)
private def box17503_15_gram1458_run0 : Option (Grid 11) := box17503_15_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1458_run0_eq : (box17503_15_gram1457_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a0958050a8a0879276a28591849084978140817251873184a082a075a851a8a08791847183708387a1408184a0)) = box17503_15_gram1458_run0 := by decide +kernel

private def box17503_15_gram1458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1458_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a0958050a8a0879276a28591849084978140817251873184a082a075a8))).map Grid.toRows)
private def box17503_15_gram1458_run8 : Option (Grid 11) := box17503_15_gram1458_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1458_run8_eq : (box17503_15_gram1458_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a0958050a8a0879276a28591849084978140817251873184a082a075a8)) = box17503_15_gram1458_run8 := by decide +kernel

private def box17503_15_gram1458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1458_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a0958050a8a0879276a2859184))).map Grid.toRows)
private def box17503_15_gram1458_run16 : Option (Grid 11) := box17503_15_gram1458_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1458_run16_eq : (box17503_15_gram1458_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a0958050a8a0879276a2859184)) = box17503_15_gram1458_run16 := by decide +kernel

private def box17503_15_gram1458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1458_run16.bind (run row17503Orientation.signs 4 0x8094905292a1a981))).map Grid.toRows)
private def box17503_15_gram1458_run24 : Option (Grid 11) := box17503_15_gram1458_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1458_run24_eq : (box17503_15_gram1458_run16.bind (run row17503Orientation.signs 4 0x8094905292a1a981)) = box17503_15_gram1458_run24 := by decide +kernel

private theorem box17503_15_gram1458_run : box17503_15_gram1457_left.bind (run row17503Orientation.signs 28 0x8094905292a1a981408184a0958050a8a0879276a28591849084978140817251873184a082a075a851a8a08791847183708387a1408184a0) = box17503_15_gram1458_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094905292a1a981408184a0958050a8a0879276a28591849084978140817251873184a082a075a851a8a08791847183708387a1408184a0 box17503_15_gram1458_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905292a1a981408184a0958050a8a0879276a28591849084978140817251873184a082a075a8 box17503_15_gram1458_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a1a981408184a0958050a8a0879276a2859184 box17503_15_gram1458_run16_eq (box17503_15_gram1458_run24_eq)))

def box17503_15_gram1458 : Tree 11 := .close 28 0x8094905292a1a981408184a0958050a8a0879276a28591849084978140817251873184a082a075a851a8a08791847183708387a1408184a0
private theorem box17503_15_gram1458_checked : box17503_15_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1457_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1458_run (by decide +kernel)

private def box17503_15_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1457_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285918475a19781873184a082a0958050a8a087a2859084718387a182a14081a25184a075a851a870a8918487a3))).map Grid.toRows)
private def box17503_15_gram1459_run0 : Option (Grid 11) := box17503_15_gram1459_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1459_run0_eq : (box17503_15_gram1457_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285918475a19781873184a082a0958050a8a087a2859084718387a182a14081a25184a075a851a870a8918487a3)) = box17503_15_gram1459_run0 := by decide +kernel

private def box17503_15_gram1459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1459_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285918475a19781873184a082a0958050a8a087a2859084718387a182a1))).map Grid.toRows)
private def box17503_15_gram1459_run8 : Option (Grid 11) := box17503_15_gram1459_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1459_run8_eq : (box17503_15_gram1459_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285918475a19781873184a082a0958050a8a087a2859084718387a182a1)) = box17503_15_gram1459_run8 := by decide +kernel

private def box17503_15_gram1459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1459_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285918475a19781873184a082a0))).map Grid.toRows)
private def box17503_15_gram1459_run16 : Option (Grid 11) := box17503_15_gram1459_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1459_run16_eq : (box17503_15_gram1459_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285918475a19781873184a082a0)) = box17503_15_gram1459_run16 := by decide +kernel

private def box17503_15_gram1459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1459_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_15_gram1459_run24 : Option (Grid 11) := box17503_15_gram1459_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1459_run24_eq : (box17503_15_gram1459_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_15_gram1459_run24 := by decide +kernel

private theorem box17503_15_gram1459_run : box17503_15_gram1457_right.bind (run row17503Orientation.signs 29 0x21a7219772969276a28592857285918475a19781873184a082a0958050a8a087a2859084718387a182a14081a25184a075a851a870a8918487a3) = box17503_15_gram1459_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a28592857285918475a19781873184a082a0958050a8a087a2859084718387a182a14081a25184a075a851a870a8918487a3 box17503_15_gram1459_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a28592857285918475a19781873184a082a0958050a8a087a2859084718387a182a1 box17503_15_gram1459_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a28592857285918475a19781873184a082a0 box17503_15_gram1459_run16_eq (box17503_15_gram1459_run24_eq)))

def box17503_15_gram1459 : Tree 11 := .close 29 0x21a7219772969276a28592857285918475a19781873184a082a0958050a8a087a2859084718387a182a14081a25184a075a851a870a8918487a3
private theorem box17503_15_gram1459_checked : box17503_15_gram1459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1457_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1459_run (by decide +kernel)

def box17503_15_gram1457 : Tree 11 := .split 7 0x4081a25151a887a384a1a381a081 8 10 (-90587810997658) box17503_15_gram1458 box17503_15_gram1459
private theorem box17503_15_gram1457_checked : box17503_15_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1456_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1457_run box17503_15_gram1457_left_eq box17503_15_gram1457_right_eq box17503_15_gram1458_checked box17503_15_gram1459_checked

private def box17503_15_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1456_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram1460_run0 : Option (Grid 11) := box17503_15_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1460_run0_eq : (box17503_15_gram1456_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram1460_run0 := by decide +kernel

private theorem box17503_15_gram1460_run : box17503_15_gram1456_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram1460_run0 :=
  box17503_15_gram1460_run0_eq

private def box17503_15_gram1460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1460_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1460_left : Option (Grid 11) := box17503_15_gram1460_leftRows.map Grid.ofRows
private theorem box17503_15_gram1460_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1460_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1460_left := by decide +kernel

private def box17503_15_gram1460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1460_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1460_right : Option (Grid 11) := box17503_15_gram1460_rightRows.map Grid.ofRows
private theorem box17503_15_gram1460_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1460_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1460_right := by decide +kernel

private def box17503_15_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1460_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084978184a082a082a59184718387a14081a25184a051a850a887a3a381408184a0))).map Grid.toRows)
private def box17503_15_gram1461_run0 : Option (Grid 11) := box17503_15_gram1461_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1461_run0_eq : (box17503_15_gram1460_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084978184a082a082a59184718387a14081a25184a051a850a887a3a381408184a0)) = box17503_15_gram1461_run0 := by decide +kernel

private def box17503_15_gram1461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1461_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084978184a082a082a59184718387a14081))).map Grid.toRows)
private def box17503_15_gram1461_run8 : Option (Grid 11) := box17503_15_gram1461_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1461_run8_eq : (box17503_15_gram1461_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084978184a082a082a59184718387a14081)) = box17503_15_gram1461_run8 := by decide +kernel

private def box17503_15_gram1461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1461_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084))).map Grid.toRows)
private def box17503_15_gram1461_run16 : Option (Grid 11) := box17503_15_gram1461_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1461_run16_eq : (box17503_15_gram1461_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084)) = box17503_15_gram1461_run16 := by decide +kernel

private def box17503_15_gram1461_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1461_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a0))).map Grid.toRows)
private def box17503_15_gram1461_run24 : Option (Grid 11) := box17503_15_gram1461_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1461_run24_eq : (box17503_15_gram1461_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a981978182a021a0)) = box17503_15_gram1461_run24 := by decide +kernel

private def box17503_15_gram1461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1461_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_15_gram1461_run32 : Option (Grid 11) := box17503_15_gram1461_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1461_run32_eq : (box17503_15_gram1461_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_15_gram1461_run32 := by decide +kernel

private theorem box17503_15_gram1461_run : box17503_15_gram1460_left.bind (run row17503Orientation.signs 36 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084978184a082a082a59184718387a14081a25184a051a850a887a3a381408184a0) = box17503_15_gram1461_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084978184a082a082a59184718387a14081a25184a051a850a887a3a381408184a0 box17503_15_gram1461_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084978184a082a082a59184718387a14081 box17503_15_gram1461_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084 box17503_15_gram1461_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a285976292a172a1a981978182a021a0 box17503_15_gram1461_run24_eq (box17503_15_gram1461_run32_eq))))

def box17503_15_gram1461 : Tree 11 := .close 36 0x21a7219772969276a285976292a172a1a981978182a021a07296a285928582a09580a28591849084978184a082a082a59184718387a14081a25184a051a850a887a3a381408184a0
private theorem box17503_15_gram1461_checked : box17503_15_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1460_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1461_run (by decide +kernel)

private def box17503_15_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1460_right.bind (run row17503Orientation.signs 8 0x905292a1a92195802130321021a99276a28572859184908475a1a9819781873184a082a09184718387a14081a25184a075a851a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_15_gram1462_run0 : Option (Grid 11) := box17503_15_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1462_run0_eq : (box17503_15_gram1460_right.bind (run row17503Orientation.signs 8 0x905292a1a92195802130321021a99276a28572859184908475a1a9819781873184a082a09184718387a14081a25184a075a851a850a887a3a381a081408184a0)) = box17503_15_gram1462_run0 := by decide +kernel

private def box17503_15_gram1462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1462_run0.bind (run row17503Orientation.signs 8 0x905292a1a92195802130321021a99276a28572859184908475a1a9819781873184a082a09184718387a14081a25184a0))).map Grid.toRows)
private def box17503_15_gram1462_run8 : Option (Grid 11) := box17503_15_gram1462_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1462_run8_eq : (box17503_15_gram1462_run0.bind (run row17503Orientation.signs 8 0x905292a1a92195802130321021a99276a28572859184908475a1a9819781873184a082a09184718387a14081a25184a0)) = box17503_15_gram1462_run8 := by decide +kernel

private def box17503_15_gram1462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1462_run8.bind (run row17503Orientation.signs 8 0x905292a1a92195802130321021a99276a28572859184908475a1a98197818731))).map Grid.toRows)
private def box17503_15_gram1462_run16 : Option (Grid 11) := box17503_15_gram1462_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1462_run16_eq : (box17503_15_gram1462_run8.bind (run row17503Orientation.signs 8 0x905292a1a92195802130321021a99276a28572859184908475a1a98197818731)) = box17503_15_gram1462_run16 := by decide +kernel

private def box17503_15_gram1462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1462_run16.bind (run row17503Orientation.signs 8 0x905292a1a92195802130321021a99276))).map Grid.toRows)
private def box17503_15_gram1462_run24 : Option (Grid 11) := box17503_15_gram1462_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1462_run24_eq : (box17503_15_gram1462_run16.bind (run row17503Orientation.signs 8 0x905292a1a92195802130321021a99276)) = box17503_15_gram1462_run24 := by decide +kernel

private theorem box17503_15_gram1462_run : box17503_15_gram1460_right.bind (run row17503Orientation.signs 32 0x905292a1a92195802130321021a99276a28572859184908475a1a9819781873184a082a09184718387a14081a25184a075a851a850a887a3a381a081408184a0) = box17503_15_gram1462_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905292a1a92195802130321021a99276a28572859184908475a1a9819781873184a082a09184718387a14081a25184a075a851a850a887a3a381a081408184a0 box17503_15_gram1462_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a1a92195802130321021a99276a28572859184908475a1a9819781873184a082a09184718387a14081a25184a0 box17503_15_gram1462_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a1a92195802130321021a99276a28572859184908475a1a98197818731 box17503_15_gram1462_run16_eq (box17503_15_gram1462_run24_eq)))

def box17503_15_gram1462 : Tree 11 := .close 32 0x905292a1a92195802130321021a99276a28572859184908475a1a9819781873184a082a09184718387a14081a25184a075a851a850a887a3a381a081408184a0
private theorem box17503_15_gram1462_checked : box17503_15_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1460_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1462_run (by decide +kernel)

def box17503_15_gram1460 : Tree 11 := .split 1 0xa041 8 10 (-90587810997658) box17503_15_gram1461 box17503_15_gram1462
private theorem box17503_15_gram1460_checked : box17503_15_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1456_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1460_run box17503_15_gram1460_left_eq box17503_15_gram1460_right_eq box17503_15_gram1461_checked box17503_15_gram1462_checked

def box17503_15_gram1456 : Tree 11 := .split 12 0x9041918484a05183a081408153a8a08384a1a38187318031 1 10 (115145091884018) box17503_15_gram1457 box17503_15_gram1460
private theorem box17503_15_gram1456_checked : box17503_15_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1455_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1456_run box17503_15_gram1456_left_eq box17503_15_gram1456_right_eq box17503_15_gram1457_checked box17503_15_gram1460_checked

private def box17503_15_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1455_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_15_gram1463_run0 : Option (Grid 11) := box17503_15_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1463_run0_eq : (box17503_15_gram1455_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_15_gram1463_run0 := by decide +kernel

private theorem box17503_15_gram1463_run : box17503_15_gram1455_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_15_gram1463_run0 :=
  box17503_15_gram1463_run0_eq

private def box17503_15_gram1463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1463_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1463_left : Option (Grid 11) := box17503_15_gram1463_leftRows.map Grid.ofRows
private theorem box17503_15_gram1463_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1463_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1463_left := by decide +kernel

private def box17503_15_gram1463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1463_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1463_right : Option (Grid 11) := box17503_15_gram1463_rightRows.map Grid.ofRows
private theorem box17503_15_gram1463_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1463_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1463_right := by decide +kernel

private theorem box17503_15_gram1464_run : box17503_15_gram1463_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1463_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1463_left

private def box17503_15_gram1464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1463_left 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1464_left : Option (Grid 11) := box17503_15_gram1464_leftRows.map Grid.ofRows
private theorem box17503_15_gram1464_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1463_left 0 0 8 10 (-90587810997658) false = box17503_15_gram1464_left := by decide +kernel

private def box17503_15_gram1464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1463_left 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1464_right : Option (Grid 11) := box17503_15_gram1464_rightRows.map Grid.ofRows
private theorem box17503_15_gram1464_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1463_left 0 0 8 10 (-90587810997658) true = box17503_15_gram1464_right := by decide +kernel

private def box17503_15_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1464_left.bind (run row17503Orientation.signs 8 0xa28582a087a575a175a272a1a285904182a0a285918482a0a28582a082a54081a25151a884a1a081))).map Grid.toRows)
private def box17503_15_gram1465_run0 : Option (Grid 11) := box17503_15_gram1465_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1465_run0_eq : (box17503_15_gram1464_left.bind (run row17503Orientation.signs 8 0xa28582a087a575a175a272a1a285904182a0a285918482a0a28582a082a54081a25151a884a1a081)) = box17503_15_gram1465_run0 := by decide +kernel

private def box17503_15_gram1465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1465_run0.bind (run row17503Orientation.signs 8 0xa28582a087a575a175a272a1a285904182a0a285918482a0))).map Grid.toRows)
private def box17503_15_gram1465_run8 : Option (Grid 11) := box17503_15_gram1465_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1465_run8_eq : (box17503_15_gram1465_run0.bind (run row17503Orientation.signs 8 0xa28582a087a575a175a272a1a285904182a0a285918482a0)) = box17503_15_gram1465_run8 := by decide +kernel

private def box17503_15_gram1465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1465_run8.bind (run row17503Orientation.signs 4 0xa28582a087a575a1))).map Grid.toRows)
private def box17503_15_gram1465_run16 : Option (Grid 11) := box17503_15_gram1465_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1465_run16_eq : (box17503_15_gram1465_run8.bind (run row17503Orientation.signs 4 0xa28582a087a575a1)) = box17503_15_gram1465_run16 := by decide +kernel

private theorem box17503_15_gram1465_run : box17503_15_gram1464_left.bind (run row17503Orientation.signs 20 0xa28582a087a575a175a272a1a285904182a0a285918482a0a28582a082a54081a25151a884a1a081) = box17503_15_gram1465_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a087a575a175a272a1a285904182a0a285918482a0a28582a082a54081a25151a884a1a081 box17503_15_gram1465_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a087a575a175a272a1a285904182a0a285918482a0 box17503_15_gram1465_run8_eq (box17503_15_gram1465_run16_eq))

private def box17503_15_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1465_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1465_left : Option (Grid 11) := box17503_15_gram1465_leftRows.map Grid.ofRows
private theorem box17503_15_gram1465_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1465_run16 0 0 1 8 (141423225660397) false = box17503_15_gram1465_left := by decide +kernel

private def box17503_15_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1465_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1465_right : Option (Grid 11) := box17503_15_gram1465_rightRows.map Grid.ofRows
private theorem box17503_15_gram1465_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1465_run16 0 0 1 8 (141423225660397) true = box17503_15_gram1465_right := by decide +kernel

private def box17503_15_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1465_left.bind (run row17503Orientation.signs 8 0x927692a172a1a9819781873121a09184718387a184a1))).map Grid.toRows)
private def box17503_15_gram1466_run0 : Option (Grid 11) := box17503_15_gram1466_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1466_run0_eq : (box17503_15_gram1465_left.bind (run row17503Orientation.signs 8 0x927692a172a1a9819781873121a09184718387a184a1)) = box17503_15_gram1466_run0 := by decide +kernel

private def box17503_15_gram1466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1466_run0.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_15_gram1466_run8 : Option (Grid 11) := box17503_15_gram1466_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1466_run8_eq : (box17503_15_gram1466_run0.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_15_gram1466_run8 := by decide +kernel

private theorem box17503_15_gram1466_run : box17503_15_gram1465_left.bind (run row17503Orientation.signs 11 0x927692a172a1a9819781873121a09184718387a184a1) = box17503_15_gram1466_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927692a172a1a9819781873121a09184718387a184a1 box17503_15_gram1466_run0_eq (box17503_15_gram1466_run8_eq)

def box17503_15_gram1466 : Tree 11 := .close 11 0x927692a172a1a9819781873121a09184718387a184a1
private theorem box17503_15_gram1466_checked : box17503_15_gram1466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1465_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1466_run (by decide +kernel)

private def box17503_15_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1465_right.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a981408121a0958050a89184908484a1a0818031))).map Grid.toRows)
private def box17503_15_gram1467_run0 : Option (Grid 11) := box17503_15_gram1467_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1467_run0_eq : (box17503_15_gram1465_right.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a981408121a0958050a89184908484a1a0818031)) = box17503_15_gram1467_run0 := by decide +kernel

private def box17503_15_gram1467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1467_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a9814081))).map Grid.toRows)
private def box17503_15_gram1467_run8 : Option (Grid 11) := box17503_15_gram1467_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1467_run8_eq : (box17503_15_gram1467_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a9814081)) = box17503_15_gram1467_run8 := by decide +kernel

private theorem box17503_15_gram1467_run : box17503_15_gram1465_right.bind (run row17503Orientation.signs 16 0xa8408410409890a2905292a1a981408121a0958050a89184908484a1a0818031) = box17503_15_gram1467_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa8408410409890a2905292a1a981408121a0958050a89184908484a1a0818031 box17503_15_gram1467_run0_eq (box17503_15_gram1467_run8_eq)

def box17503_15_gram1467 : Tree 11 := .close 16 0xa8408410409890a2905292a1a981408121a0958050a89184908484a1a0818031
private theorem box17503_15_gram1467_checked : box17503_15_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1465_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1467_run (by decide +kernel)

def box17503_15_gram1465 : Tree 11 := .split 20 0xa28582a087a575a175a272a1a285904182a0a285918482a0a28582a082a54081a25151a884a1a081 1 8 (141423225660397) box17503_15_gram1466 box17503_15_gram1467
private theorem box17503_15_gram1465_checked : box17503_15_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1464_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1465_run box17503_15_gram1465_left_eq box17503_15_gram1465_right_eq box17503_15_gram1466_checked box17503_15_gram1467_checked

private def box17503_15_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1464_right.bind (run row17503Orientation.signs 8 0xa285918482a0a28582a0a28587a182a087a575a1a25175a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1468_run0 : Option (Grid 11) := box17503_15_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1468_run0_eq : (box17503_15_gram1464_right.bind (run row17503Orientation.signs 8 0xa285918482a0a28582a0a28587a182a087a575a1a25175a851a887a384a1a381a081)) = box17503_15_gram1468_run0 := by decide +kernel

private def box17503_15_gram1468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1468_run0.bind (run row17503Orientation.signs 8 0xa285918482a0a28582a0a28587a182a087a5))).map Grid.toRows)
private def box17503_15_gram1468_run8 : Option (Grid 11) := box17503_15_gram1468_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1468_run8_eq : (box17503_15_gram1468_run0.bind (run row17503Orientation.signs 8 0xa285918482a0a28582a0a28587a182a087a5)) = box17503_15_gram1468_run8 := by decide +kernel

private def box17503_15_gram1468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1468_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram1468_run16 : Option (Grid 11) := box17503_15_gram1468_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1468_run16_eq : (box17503_15_gram1468_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram1468_run16 := by decide +kernel

private theorem box17503_15_gram1468_run : box17503_15_gram1464_right.bind (run row17503Orientation.signs 17 0xa285918482a0a28582a0a28587a182a087a575a1a25175a851a887a384a1a381a081) = box17503_15_gram1468_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285918482a0a28582a0a28587a182a087a575a1a25175a851a887a384a1a381a081 box17503_15_gram1468_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285918482a0a28582a0a28587a182a087a5 box17503_15_gram1468_run8_eq (box17503_15_gram1468_run16_eq))

private def box17503_15_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1468_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1468_left : Option (Grid 11) := box17503_15_gram1468_leftRows.map Grid.ofRows
private theorem box17503_15_gram1468_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1468_run16 0 0 1 8 (141423225660397) false = box17503_15_gram1468_left := by decide +kernel

private def box17503_15_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1468_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1468_right : Option (Grid 11) := box17503_15_gram1468_rightRows.map Grid.ofRows
private theorem box17503_15_gram1468_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1468_run16 0 0 1 8 (141423225660397) true = box17503_15_gram1468_right := by decide +kernel

private def box17503_15_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1468_left.bind (run row17503Orientation.signs 8 0x92a1a981a92121a021a99276a28591a4918484a192a172a1a9819781a081803182a021a0))).map Grid.toRows)
private def box17503_15_gram1469_run0 : Option (Grid 11) := box17503_15_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1469_run0_eq : (box17503_15_gram1468_left.bind (run row17503Orientation.signs 8 0x92a1a981a92121a021a99276a28591a4918484a192a172a1a9819781a081803182a021a0)) = box17503_15_gram1469_run0 := by decide +kernel

private def box17503_15_gram1469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1469_run0.bind (run row17503Orientation.signs 8 0x92a1a981a92121a021a99276a28591a4918484a1))).map Grid.toRows)
private def box17503_15_gram1469_run8 : Option (Grid 11) := box17503_15_gram1469_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1469_run8_eq : (box17503_15_gram1469_run0.bind (run row17503Orientation.signs 8 0x92a1a981a92121a021a99276a28591a4918484a1)) = box17503_15_gram1469_run8 := by decide +kernel

private def box17503_15_gram1469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1469_run8.bind (run row17503Orientation.signs 2 0x92a1a981))).map Grid.toRows)
private def box17503_15_gram1469_run16 : Option (Grid 11) := box17503_15_gram1469_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1469_run16_eq : (box17503_15_gram1469_run8.bind (run row17503Orientation.signs 2 0x92a1a981)) = box17503_15_gram1469_run16 := by decide +kernel

private theorem box17503_15_gram1469_run : box17503_15_gram1468_left.bind (run row17503Orientation.signs 18 0x92a1a981a92121a021a99276a28591a4918484a192a172a1a9819781a081803182a021a0) = box17503_15_gram1469_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92a1a981a92121a021a99276a28591a4918484a192a172a1a9819781a081803182a021a0 box17503_15_gram1469_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92a1a981a92121a021a99276a28591a4918484a1 box17503_15_gram1469_run8_eq (box17503_15_gram1469_run16_eq))

def box17503_15_gram1469 : Tree 11 := .close 18 0x92a1a981a92121a021a99276a28591a4918484a192a172a1a9819781a081803182a021a0
private theorem box17503_15_gram1469_checked : box17503_15_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1468_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1469_run (by decide +kernel)

private def box17503_15_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1468_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89276a285918484a172a19781a081803182a021a0))).map Grid.toRows)
private def box17503_15_gram1470_run0 : Option (Grid 11) := box17503_15_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1470_run0_eq : (box17503_15_gram1468_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89276a285918484a172a19781a081803182a021a0)) = box17503_15_gram1470_run0 := by decide +kernel

private def box17503_15_gram1470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1470_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89276a285))).map Grid.toRows)
private def box17503_15_gram1470_run8 : Option (Grid 11) := box17503_15_gram1470_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1470_run8_eq : (box17503_15_gram1470_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89276a285)) = box17503_15_gram1470_run8 := by decide +kernel

private def box17503_15_gram1470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1470_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_15_gram1470_run16 : Option (Grid 11) := box17503_15_gram1470_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1470_run16_eq : (box17503_15_gram1470_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_15_gram1470_run16 := by decide +kernel

private theorem box17503_15_gram1470_run : box17503_15_gram1468_right.bind (run row17503Orientation.signs 18 0x809490a2905292a1a981408121a050a89276a285918484a172a19781a081803182a021a0) = box17503_15_gram1470_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1a981408121a050a89276a285918484a172a19781a081803182a021a0 box17503_15_gram1470_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1a981408121a050a89276a285 box17503_15_gram1470_run8_eq (box17503_15_gram1470_run16_eq))

def box17503_15_gram1470 : Tree 11 := .close 18 0x809490a2905292a1a981408121a050a89276a285918484a172a19781a081803182a021a0
private theorem box17503_15_gram1470_checked : box17503_15_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1468_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1470_run (by decide +kernel)

def box17503_15_gram1468 : Tree 11 := .split 17 0xa285918482a0a28582a0a28587a182a087a575a1a25175a851a887a384a1a381a081 1 8 (141423225660397) box17503_15_gram1469 box17503_15_gram1470
private theorem box17503_15_gram1468_checked : box17503_15_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1464_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1468_run box17503_15_gram1468_left_eq box17503_15_gram1468_right_eq box17503_15_gram1469_checked box17503_15_gram1470_checked

def box17503_15_gram1464 : Tree 11 := .split 0 0x0 8 10 (-90587810997658) box17503_15_gram1465 box17503_15_gram1468
private theorem box17503_15_gram1464_checked : box17503_15_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1463_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1464_run box17503_15_gram1464_left_eq box17503_15_gram1464_right_eq box17503_15_gram1465_checked box17503_15_gram1468_checked

private def box17503_15_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1463_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_15_gram1471_run0 : Option (Grid 11) := box17503_15_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1471_run0_eq : (box17503_15_gram1463_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram1471_run0 := by decide +kernel

private theorem box17503_15_gram1471_run : box17503_15_gram1463_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram1471_run0 :=
  box17503_15_gram1471_run0_eq

private def box17503_15_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1471_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1471_left : Option (Grid 11) := box17503_15_gram1471_leftRows.map Grid.ofRows
private theorem box17503_15_gram1471_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1471_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1471_left := by decide +kernel

private def box17503_15_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1471_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1471_right : Option (Grid 11) := box17503_15_gram1471_rightRows.map Grid.ofRows
private theorem box17503_15_gram1471_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1471_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1471_right := by decide +kernel

private def box17503_15_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1471_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1472_run0 : Option (Grid 11) := box17503_15_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1472_run0_eq : (box17503_15_gram1471_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_15_gram1472_run0 := by decide +kernel

private def box17503_15_gram1472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1472_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram1472_run8 : Option (Grid 11) := box17503_15_gram1472_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1472_run8_eq : (box17503_15_gram1472_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_15_gram1472_run8 := by decide +kernel

private def box17503_15_gram1472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1472_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram1472_run16 : Option (Grid 11) := box17503_15_gram1472_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1472_run16_eq : (box17503_15_gram1472_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram1472_run16 := by decide +kernel

private theorem box17503_15_gram1472_run : box17503_15_gram1471_left.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_15_gram1472_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a884a1a381a081 box17503_15_gram1472_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_15_gram1472_run8_eq (box17503_15_gram1472_run16_eq))

private def box17503_15_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1472_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1472_left : Option (Grid 11) := box17503_15_gram1472_leftRows.map Grid.ofRows
private theorem box17503_15_gram1472_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1472_run16 0 0 1 8 (141423225660397) false = box17503_15_gram1472_left := by decide +kernel

private def box17503_15_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1472_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1472_right : Option (Grid 11) := box17503_15_gram1472_rightRows.map Grid.ofRows
private theorem box17503_15_gram1472_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1472_run16 0 0 1 8 (141423225660397) true = box17503_15_gram1472_right := by decide +kernel

private def box17503_15_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1472_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a050a891849083954384a193814381a08140818031))).map Grid.toRows)
private def box17503_15_gram1473_run0 : Option (Grid 11) := box17503_15_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1473_run0_eq : (box17503_15_gram1472_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a050a891849083954384a193814381a08140818031)) = box17503_15_gram1473_run0 := by decide +kernel

private def box17503_15_gram1473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1473_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a050a89184))).map Grid.toRows)
private def box17503_15_gram1473_run8 : Option (Grid 11) := box17503_15_gram1473_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1473_run8_eq : (box17503_15_gram1473_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a050a89184)) = box17503_15_gram1473_run8 := by decide +kernel

private def box17503_15_gram1473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1473_run8.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_15_gram1473_run16 : Option (Grid 11) := box17503_15_gram1473_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1473_run16_eq : (box17503_15_gram1473_run8.bind (run row17503Orientation.signs 1 0x8410)) = box17503_15_gram1473_run16 := by decide +kernel

private theorem box17503_15_gram1473_run : box17503_15_gram1472_left.bind (run row17503Orientation.signs 17 0x8410409890a2905292a1a98121a050a891849083954384a193814381a08140818031) = box17503_15_gram1473_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8410409890a2905292a1a98121a050a891849083954384a193814381a08140818031 box17503_15_gram1473_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8410409890a2905292a1a98121a050a89184 box17503_15_gram1473_run8_eq (box17503_15_gram1473_run16_eq))

def box17503_15_gram1473 : Tree 11 := .close 17 0x8410409890a2905292a1a98121a050a891849083954384a193814381a08140818031
private theorem box17503_15_gram1473_checked : box17503_15_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1472_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1473_run (by decide +kernel)

private def box17503_15_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1472_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285908491a2905292a1a9814081903182a021a091a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_15_gram1474_run0 : Option (Grid 11) := box17503_15_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1474_run0_eq : (box17503_15_gram1472_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285908491a2905292a1a9814081903182a021a091a850a89184954384a193814381a0818031)) = box17503_15_gram1474_run0 := by decide +kernel

private def box17503_15_gram1474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1474_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285908491a2905292a1a9814081903182a021a091a8))).map Grid.toRows)
private def box17503_15_gram1474_run8 : Option (Grid 11) := box17503_15_gram1474_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1474_run8_eq : (box17503_15_gram1474_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285908491a2905292a1a9814081903182a021a091a8)) = box17503_15_gram1474_run8 := by decide +kernel

private def box17503_15_gram1474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1474_run8.bind (run row17503Orientation.signs 7 0x809490a2a9419180a285908491a2))).map Grid.toRows)
private def box17503_15_gram1474_run16 : Option (Grid 11) := box17503_15_gram1474_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1474_run16_eq : (box17503_15_gram1474_run8.bind (run row17503Orientation.signs 7 0x809490a2a9419180a285908491a2)) = box17503_15_gram1474_run16 := by decide +kernel

private theorem box17503_15_gram1474_run : box17503_15_gram1472_right.bind (run row17503Orientation.signs 23 0x809490a2a9419180a285908491a2905292a1a9814081903182a021a091a850a89184954384a193814381a0818031) = box17503_15_gram1474_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2a9419180a285908491a2905292a1a9814081903182a021a091a850a89184954384a193814381a0818031 box17503_15_gram1474_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2a9419180a285908491a2905292a1a9814081903182a021a091a8 box17503_15_gram1474_run8_eq (box17503_15_gram1474_run16_eq))

def box17503_15_gram1474 : Tree 11 := .close 23 0x809490a2a9419180a285908491a2905292a1a9814081903182a021a091a850a89184954384a193814381a0818031
private theorem box17503_15_gram1474_checked : box17503_15_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1472_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1474_run (by decide +kernel)

def box17503_15_gram1472 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (141423225660397) box17503_15_gram1473 box17503_15_gram1474
private theorem box17503_15_gram1472_checked : box17503_15_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1471_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1472_run box17503_15_gram1472_left_eq box17503_15_gram1472_right_eq box17503_15_gram1473_checked box17503_15_gram1474_checked

private def box17503_15_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1471_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a04081a25151a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram1475_run0 : Option (Grid 11) := box17503_15_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1475_run0_eq : (box17503_15_gram1471_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a04081a25151a8918484a1a081)) = box17503_15_gram1475_run0 := by decide +kernel

private def box17503_15_gram1475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1475_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram1475_run8 : Option (Grid 11) := box17503_15_gram1475_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1475_run8_eq : (box17503_15_gram1475_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_15_gram1475_run8 := by decide +kernel

private theorem box17503_15_gram1475_run : box17503_15_gram1471_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a285904182a04081a25151a8918484a1a081) = box17503_15_gram1475_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a285904182a04081a25151a8918484a1a081 box17503_15_gram1475_run0_eq (box17503_15_gram1475_run8_eq)

private def box17503_15_gram1475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1475_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1475_left : Option (Grid 11) := box17503_15_gram1475_leftRows.map Grid.ofRows
private theorem box17503_15_gram1475_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1475_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1475_left := by decide +kernel

private def box17503_15_gram1475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1475_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1475_right : Option (Grid 11) := box17503_15_gram1475_rightRows.map Grid.ofRows
private theorem box17503_15_gram1475_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1475_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1475_right := by decide +kernel

private def box17503_15_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1475_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1476_run0 : Option (Grid 11) := box17503_15_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1476_run0_eq : (box17503_15_gram1475_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a0814081803182a0)) = box17503_15_gram1476_run0 := by decide +kernel

private def box17503_15_gram1476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1476_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a0958050a8))).map Grid.toRows)
private def box17503_15_gram1476_run8 : Option (Grid 11) := box17503_15_gram1476_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1476_run8_eq : (box17503_15_gram1476_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a0958050a8)) = box17503_15_gram1476_run8 := by decide +kernel

private def box17503_15_gram1476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1476_run8.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_15_gram1476_run16 : Option (Grid 11) := box17503_15_gram1476_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1476_run16_eq : (box17503_15_gram1476_run8.bind (run row17503Orientation.signs 1 0x8410)) = box17503_15_gram1476_run16 := by decide +kernel

private theorem box17503_15_gram1476_run : box17503_15_gram1475_left.bind (run row17503Orientation.signs 17 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a0814081803182a0) = box17503_15_gram1476_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a0814081803182a0 box17503_15_gram1476_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8410409890a2905292a1a98121a0958050a8 box17503_15_gram1476_run8_eq (box17503_15_gram1476_run16_eq))

def box17503_15_gram1476 : Tree 11 := .close 17 0x8410409890a2905292a1a98121a0958050a8a2859184908484a1a0814081803182a0
private theorem box17503_15_gram1476_checked : box17503_15_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1475_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1476_run (by decide +kernel)

private def box17503_15_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1475_right.bind (run row17503Orientation.signs 8 0xa09292a19081a941a0419180409891a2905292a1a98121a0958091a850a8a2859184908484a1a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1477_run0 : Option (Grid 11) := box17503_15_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1477_run0_eq : (box17503_15_gram1475_right.bind (run row17503Orientation.signs 8 0xa09292a19081a941a0419180409891a2905292a1a98121a0958091a850a8a2859184908484a1a0814081803182a0)) = box17503_15_gram1477_run0 := by decide +kernel

private def box17503_15_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1477_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a941a0419180409891a2905292a1a98121a0958091a850a8))).map Grid.toRows)
private def box17503_15_gram1477_run8 : Option (Grid 11) := box17503_15_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1477_run8_eq : (box17503_15_gram1477_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a941a0419180409891a2905292a1a98121a0958091a850a8)) = box17503_15_gram1477_run8 := by decide +kernel

private def box17503_15_gram1477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1477_run8.bind (run row17503Orientation.signs 7 0xa09292a19081a941a04191804098))).map Grid.toRows)
private def box17503_15_gram1477_run16 : Option (Grid 11) := box17503_15_gram1477_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1477_run16_eq : (box17503_15_gram1477_run8.bind (run row17503Orientation.signs 7 0xa09292a19081a941a04191804098)) = box17503_15_gram1477_run16 := by decide +kernel

private theorem box17503_15_gram1477_run : box17503_15_gram1475_right.bind (run row17503Orientation.signs 23 0xa09292a19081a941a0419180409891a2905292a1a98121a0958091a850a8a2859184908484a1a0814081803182a0) = box17503_15_gram1477_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa09292a19081a941a0419180409891a2905292a1a98121a0958091a850a8a2859184908484a1a0814081803182a0 box17503_15_gram1477_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa09292a19081a941a0419180409891a2905292a1a98121a0958091a850a8 box17503_15_gram1477_run8_eq (box17503_15_gram1477_run16_eq))

def box17503_15_gram1477 : Tree 11 := .close 23 0xa09292a19081a941a0419180409891a2905292a1a98121a0958091a850a8a2859184908484a1a0814081803182a0
private theorem box17503_15_gram1477_checked : box17503_15_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1475_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1477_run (by decide +kernel)

def box17503_15_gram1475 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a285904182a04081a25151a8918484a1a081 1 8 (141423225660397) box17503_15_gram1476 box17503_15_gram1477
private theorem box17503_15_gram1475_checked : box17503_15_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1471_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1475_run box17503_15_gram1475_left_eq box17503_15_gram1475_right_eq box17503_15_gram1476_checked box17503_15_gram1477_checked

def box17503_15_gram1471 : Tree 11 := .split 2 0x91a451a4 8 10 (-90587810997658) box17503_15_gram1472 box17503_15_gram1475
private theorem box17503_15_gram1471_checked : box17503_15_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1463_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1471_run box17503_15_gram1471_left_eq box17503_15_gram1471_right_eq box17503_15_gram1472_checked box17503_15_gram1475_checked

def box17503_15_gram1463 : Tree 11 := .split 3 0xa083a3818031 1 10 (115145091884018) box17503_15_gram1464 box17503_15_gram1471
private theorem box17503_15_gram1463_checked : box17503_15_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1455_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1463_run box17503_15_gram1463_left_eq box17503_15_gram1463_right_eq box17503_15_gram1464_checked box17503_15_gram1471_checked

def box17503_15_gram1455 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram1456 box17503_15_gram1463
private theorem box17503_15_gram1455_checked : box17503_15_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1454_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1455_run box17503_15_gram1455_left_eq box17503_15_gram1455_right_eq box17503_15_gram1456_checked box17503_15_gram1463_checked

private theorem box17503_15_gram1478_run : box17503_15_gram1454_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1454_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1454_right

private def box17503_15_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1454_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1478_left : Option (Grid 11) := box17503_15_gram1478_leftRows.map Grid.ofRows
private theorem box17503_15_gram1478_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1454_right 0 0 1 8 (129488755795221) false = box17503_15_gram1478_left := by decide +kernel

private def box17503_15_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1454_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1478_right : Option (Grid 11) := box17503_15_gram1478_rightRows.map Grid.ofRows
private theorem box17503_15_gram1478_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1454_right 0 0 1 8 (129488755795221) true = box17503_15_gram1478_right := by decide +kernel

private def box17503_15_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1478_left.bind (run row17503Orientation.signs 8 0x904191845183408153a884a1a381a08187318031))).map Grid.toRows)
private def box17503_15_gram1479_run0 : Option (Grid 11) := box17503_15_gram1479_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1479_run0_eq : (box17503_15_gram1478_left.bind (run row17503Orientation.signs 8 0x904191845183408153a884a1a381a08187318031)) = box17503_15_gram1479_run0 := by decide +kernel

private def box17503_15_gram1479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1479_run0.bind (run row17503Orientation.signs 2 0x90419184))).map Grid.toRows)
private def box17503_15_gram1479_run8 : Option (Grid 11) := box17503_15_gram1479_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1479_run8_eq : (box17503_15_gram1479_run0.bind (run row17503Orientation.signs 2 0x90419184)) = box17503_15_gram1479_run8 := by decide +kernel

private theorem box17503_15_gram1479_run : box17503_15_gram1478_left.bind (run row17503Orientation.signs 10 0x904191845183408153a884a1a381a08187318031) = box17503_15_gram1479_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904191845183408153a884a1a381a08187318031 box17503_15_gram1479_run0_eq (box17503_15_gram1479_run8_eq)

private def box17503_15_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1479_run8 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1479_left : Option (Grid 11) := box17503_15_gram1479_leftRows.map Grid.ofRows
private theorem box17503_15_gram1479_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1479_run8 0 0 1 10 (115145091884018) false = box17503_15_gram1479_left := by decide +kernel

private def box17503_15_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1479_run8 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1479_right : Option (Grid 11) := box17503_15_gram1479_rightRows.map Grid.ofRows
private theorem box17503_15_gram1479_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1479_run8 0 0 1 10 (115145091884018) true = box17503_15_gram1479_right := by decide +kernel

private def box17503_15_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1479_left.bind (run row17503Orientation.signs 8 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a310321050a85187a087918471837083817387a175a121a075a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1480_run0 : Option (Grid 11) := box17503_15_gram1480_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1480_run0_eq : (box17503_15_gram1479_left.bind (run row17503Orientation.signs 8 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a310321050a85187a087918471837083817387a175a121a075a851a887a384a1a381a081)) = box17503_15_gram1480_run0 := by decide +kernel

private def box17503_15_gram1480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1480_run0.bind (run row17503Orientation.signs 8 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a310321050a85187a087918471837083817387a1))).map Grid.toRows)
private def box17503_15_gram1480_run8 : Option (Grid 11) := box17503_15_gram1480_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1480_run8_eq : (box17503_15_gram1480_run0.bind (run row17503Orientation.signs 8 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a310321050a85187a087918471837083817387a1)) = box17503_15_gram1480_run8 := by decide +kernel

private def box17503_15_gram1480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1480_run8.bind (run row17503Orientation.signs 8 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a3103210))).map Grid.toRows)
private def box17503_15_gram1480_run16 : Option (Grid 11) := box17503_15_gram1480_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1480_run16_eq : (box17503_15_gram1480_run8.bind (run row17503Orientation.signs 8 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a3103210)) = box17503_15_gram1480_run16 := by decide +kernel

private def box17503_15_gram1480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1480_run16.bind (run row17503Orientation.signs 8 0x92767285924375a192a142a1a981978193814381a2518731))).map Grid.toRows)
private def box17503_15_gram1480_run24 : Option (Grid 11) := box17503_15_gram1480_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1480_run24_eq : (box17503_15_gram1480_run16.bind (run row17503Orientation.signs 8 0x92767285924375a192a142a1a981978193814381a2518731)) = box17503_15_gram1480_run24 := by decide +kernel

private def box17503_15_gram1480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1480_run24.bind (run row17503Orientation.signs 4 0x92767285924375a1))).map Grid.toRows)
private def box17503_15_gram1480_run32 : Option (Grid 11) := box17503_15_gram1480_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1480_run32_eq : (box17503_15_gram1480_run24.bind (run row17503Orientation.signs 4 0x92767285924375a1)) = box17503_15_gram1480_run32 := by decide +kernel

private theorem box17503_15_gram1480_run : box17503_15_gram1479_left.bind (run row17503Orientation.signs 36 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a310321050a85187a087918471837083817387a175a121a075a851a887a384a1a381a081) = box17503_15_gram1480_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a310321050a85187a087918471837083817387a175a121a075a851a887a384a1a381a081 box17503_15_gram1480_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a310321050a85187a087918471837083817387a1 box17503_15_gram1480_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a3103210 box17503_15_gram1480_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x92767285924375a192a142a1a981978193814381a2518731 box17503_15_gram1480_run24_eq (box17503_15_gram1480_run32_eq))))

def box17503_15_gram1480 : Tree 11 := .close 36 0x92767285924375a192a142a1a981978193814381a251873184a082a042a032a0a2502130a310321050a85187a087918471837083817387a175a121a075a851a887a384a1a381a081
private theorem box17503_15_gram1480_checked : box17503_15_gram1480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1479_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1480_run (by decide +kernel)

private def box17503_15_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1479_right.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0a285408184a082a0a2859084408184a082a04081a25184a021a051a850a8a041))).map Grid.toRows)
private def box17503_15_gram1481_run0 : Option (Grid 11) := box17503_15_gram1481_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run0_eq : (box17503_15_gram1479_right.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0a285408184a082a0a2859084408184a082a04081a25184a021a051a850a8a041)) = box17503_15_gram1481_run0 := by decide +kernel

private def box17503_15_gram1481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run0.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0a285408184a082a0a2859084408184a0))).map Grid.toRows)
private def box17503_15_gram1481_run8 : Option (Grid 11) := box17503_15_gram1481_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run8_eq : (box17503_15_gram1481_run0.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0a285408184a082a0a2859084408184a0)) = box17503_15_gram1481_run8 := by decide +kernel

private def box17503_15_gram1481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run8.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0))).map Grid.toRows)
private def box17503_15_gram1481_run16 : Option (Grid 11) := box17503_15_gram1481_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run16_eq : (box17503_15_gram1481_run8.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0)) = box17503_15_gram1481_run16 := by decide +kernel

private def box17503_15_gram1481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run16.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081))).map Grid.toRows)
private def box17503_15_gram1481_run24 : Option (Grid 11) := box17503_15_gram1481_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run24_eq : (box17503_15_gram1481_run16.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081)) = box17503_15_gram1481_run24 := by decide +kernel

private def box17503_15_gram1481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run24.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a095803240))).map Grid.toRows)
private def box17503_15_gram1481_run32 : Option (Grid 11) := box17503_15_gram1481_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run32_eq : (box17503_15_gram1481_run24.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a095803240)) = box17503_15_gram1481_run32 := by decide +kernel

private def box17503_15_gram1481_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run32.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a285918492439052))).map Grid.toRows)
private def box17503_15_gram1481_run40 : Option (Grid 11) := box17503_15_gram1481_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run40_eq : (box17503_15_gram1481_run32.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a285918492439052)) = box17503_15_gram1481_run40 := by decide +kernel

private def box17503_15_gram1481_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run40.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a0))).map Grid.toRows)
private def box17503_15_gram1481_run48 : Option (Grid 11) := box17503_15_gram1481_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run48_eq : (box17503_15_gram1481_run40.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a0)) = box17503_15_gram1481_run48 := by decide +kernel

private def box17503_15_gram1481_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run48.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298))).map Grid.toRows)
private def box17503_15_gram1481_run56 : Option (Grid 11) := box17503_15_gram1481_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run56_eq : (box17503_15_gram1481_run48.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298)) = box17503_15_gram1481_run56 := by decide +kernel

private def box17503_15_gram1481_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run56.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a490626032))).map Grid.toRows)
private def box17503_15_gram1481_run64 : Option (Grid 11) := box17503_15_gram1481_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run64_eq : (box17503_15_gram1481_run56.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a490626032)) = box17503_15_gram1481_run64 := by decide +kernel

private def box17503_15_gram1481_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run64.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940))).map Grid.toRows)
private def box17503_15_gram1481_run72 : Option (Grid 11) := box17503_15_gram1481_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run72_eq : (box17503_15_gram1481_run64.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940)) = box17503_15_gram1481_run72 := by decide +kernel

private def box17503_15_gram1481_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run72.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a4))).map Grid.toRows)
private def box17503_15_gram1481_run80 : Option (Grid 11) := box17503_15_gram1481_run80Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run80_eq : (box17503_15_gram1481_run72.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a4)) = box17503_15_gram1481_run80 := by decide +kernel

private def box17503_15_gram1481_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run80.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a286929762))).map Grid.toRows)
private def box17503_15_gram1481_run88 : Option (Grid 11) := box17503_15_gram1481_run88Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run88_eq : (box17503_15_gram1481_run80.bind (run row17503Orientation.signs 8 0xa9719761a941a9219180213061203210619891a421a4429390a286929762)) = box17503_15_gram1481_run88 := by decide +kernel

private def box17503_15_gram1481_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1481_run88.bind (run row17503Orientation.signs 7 0xa9719761a941a921918021306120))).map Grid.toRows)
private def box17503_15_gram1481_run96 : Option (Grid 11) := box17503_15_gram1481_run96Rows.map Grid.ofRows
private theorem box17503_15_gram1481_run96_eq : (box17503_15_gram1481_run88.bind (run row17503Orientation.signs 7 0xa9719761a941a921918021306120)) = box17503_15_gram1481_run96 := by decide +kernel

private theorem box17503_15_gram1481_run : box17503_15_gram1479_right.bind (run row17503Orientation.signs 103 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0a285408184a082a0a2859084408184a082a04081a25184a021a051a850a8a041) = box17503_15_gram1481_run96 :=
  run_from_eq row17503Orientation.signs 8 95 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0a285408184a082a0a2859084408184a082a04081a25184a021a051a850a8a041 box17503_15_gram1481_run0_eq (run_from_eq row17503Orientation.signs 8 87 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0a285408184a082a0a2859084408184a0 box17503_15_gram1481_run8_eq (run_from_eq row17503Orientation.signs 8 79 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0 box17503_15_gram1481_run16_eq (run_from_eq row17503Orientation.signs 8 71 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081 box17503_15_gram1481_run24_eq (run_from_eq row17503Orientation.signs 8 63 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a095803240 box17503_15_gram1481_run32_eq (run_from_eq row17503Orientation.signs 8 55 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a285918492439052 box17503_15_gram1481_run40_eq (run_from_eq row17503Orientation.signs 8 47 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a0 box17503_15_gram1481_run48_eq (run_from_eq row17503Orientation.signs 8 39 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298 box17503_15_gram1481_run56_eq (run_from_eq row17503Orientation.signs 8 31 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a490626032 box17503_15_gram1481_run64_eq (run_from_eq row17503Orientation.signs 8 23 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940 box17503_15_gram1481_run72_eq (run_from_eq row17503Orientation.signs 8 15 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a4 box17503_15_gram1481_run80_eq (run_from_eq row17503Orientation.signs 8 7 0xa9719761a941a9219180213061203210619891a421a4429390a286929762 box17503_15_gram1481_run88_eq (box17503_15_gram1481_run96_eq))))))))))))

def box17503_15_gram1481 : Tree 11 := .close 103 0xa9719761a941a9219180213061203210619891a421a4429390a28692976292a1938190819180a940a920a28591a490628652603292a1908182a021a0a940a92032107296a28591a421a49062603292a1a981908182a021a03240a9204298a28591a421a49062603292a1908182a021a03240a9204298a28591849243905292a172a184a082a042a021a0958032404298a285958292a1a981938143819081408182a042a021a0a285918484a082a0a285408184a082a0a2859084408184a082a04081a25184a021a051a850a8a041
private theorem box17503_15_gram1481_checked : box17503_15_gram1481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1479_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1481_run (by decide +kernel)

def box17503_15_gram1479 : Tree 11 := .split 10 0x904191845183408153a884a1a381a08187318031 1 10 (115145091884018) box17503_15_gram1480 box17503_15_gram1481
private theorem box17503_15_gram1479_checked : box17503_15_gram1479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1478_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1479_run box17503_15_gram1479_left_eq box17503_15_gram1479_right_eq box17503_15_gram1480_checked box17503_15_gram1481_checked

private def box17503_15_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1478_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_15_gram1482_run0 : Option (Grid 11) := box17503_15_gram1482_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1482_run0_eq : (box17503_15_gram1478_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_15_gram1482_run0 := by decide +kernel

private theorem box17503_15_gram1482_run : box17503_15_gram1478_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_15_gram1482_run0 :=
  box17503_15_gram1482_run0_eq

private def box17503_15_gram1482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1482_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1482_left : Option (Grid 11) := box17503_15_gram1482_leftRows.map Grid.ofRows
private theorem box17503_15_gram1482_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1482_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1482_left := by decide +kernel

private def box17503_15_gram1482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1482_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1482_right : Option (Grid 11) := box17503_15_gram1482_rightRows.map Grid.ofRows
private theorem box17503_15_gram1482_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1482_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1482_right := by decide +kernel

private def box17503_15_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1482_left.bind (run row17503Orientation.signs 3 0x408184a1a081))).map Grid.toRows)
private def box17503_15_gram1483_run0 : Option (Grid 11) := box17503_15_gram1483_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1483_run0_eq : (box17503_15_gram1482_left.bind (run row17503Orientation.signs 3 0x408184a1a081)) = box17503_15_gram1483_run0 := by decide +kernel

private theorem box17503_15_gram1483_run : box17503_15_gram1482_left.bind (run row17503Orientation.signs 3 0x408184a1a081) = box17503_15_gram1483_run0 :=
  box17503_15_gram1483_run0_eq

private def box17503_15_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1483_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1483_left : Option (Grid 11) := box17503_15_gram1483_leftRows.map Grid.ofRows
private theorem box17503_15_gram1483_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1483_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram1483_left := by decide +kernel

private def box17503_15_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1483_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1483_right : Option (Grid 11) := box17503_15_gram1483_rightRows.map Grid.ofRows
private theorem box17503_15_gram1483_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1483_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram1483_right := by decide +kernel

private def box17503_15_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1483_left.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a021a0a28582a075a8a08791847183708387a175a1a25184a075a851a887a3a381))).map Grid.toRows)
private def box17503_15_gram1484_run0 : Option (Grid 11) := box17503_15_gram1484_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1484_run0_eq : (box17503_15_gram1483_left.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a021a0a28582a075a8a08791847183708387a175a1a25184a075a851a887a3a381)) = box17503_15_gram1484_run0 := by decide +kernel

private def box17503_15_gram1484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1484_run0.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a021a0a28582a075a8a087918471837083))).map Grid.toRows)
private def box17503_15_gram1484_run8 : Option (Grid 11) := box17503_15_gram1484_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1484_run8_eq : (box17503_15_gram1484_run0.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a021a0a28582a075a8a087918471837083)) = box17503_15_gram1484_run8 := by decide +kernel

private def box17503_15_gram1484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1484_run8.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a0))).map Grid.toRows)
private def box17503_15_gram1484_run16 : Option (Grid 11) := box17503_15_gram1484_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1484_run16_eq : (box17503_15_gram1484_run8.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a0)) = box17503_15_gram1484_run16 := by decide +kernel

private def box17503_15_gram1484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1484_run16.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a2857285))).map Grid.toRows)
private def box17503_15_gram1484_run24 : Option (Grid 11) := box17503_15_gram1484_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1484_run24_eq : (box17503_15_gram1484_run16.bind (run row17503Orientation.signs 8 0x81949183934242a121a0324042989276a2857285)) = box17503_15_gram1484_run24 := by decide +kernel

private def box17503_15_gram1484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1484_run24.bind (run row17503Orientation.signs 2 0x81949183))).map Grid.toRows)
private def box17503_15_gram1484_run32 : Option (Grid 11) := box17503_15_gram1484_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1484_run32_eq : (box17503_15_gram1484_run24.bind (run row17503Orientation.signs 2 0x81949183)) = box17503_15_gram1484_run32 := by decide +kernel

private theorem box17503_15_gram1484_run : box17503_15_gram1483_left.bind (run row17503Orientation.signs 34 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a021a0a28582a075a8a08791847183708387a175a1a25184a075a851a887a3a381) = box17503_15_gram1484_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a021a0a28582a075a8a08791847183708387a175a1a25184a075a851a887a3a381 box17503_15_gram1484_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a021a0a28582a075a8a087918471837083 box17503_15_gram1484_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a0 box17503_15_gram1484_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x81949183934242a121a0324042989276a2857285 box17503_15_gram1484_run24_eq (box17503_15_gram1484_run32_eq))))

def box17503_15_gram1484 : Tree 11 := .close 34 0x81949183934242a121a0324042989276a285728592a1a98197814381408184a082a042a021a0a28582a075a8a08791847183708387a175a1a25184a075a851a887a3a381
private theorem box17503_15_gram1484_checked : box17503_15_gram1484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1483_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1484_run (by decide +kernel)

private def box17503_15_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1483_right.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a082a0a380a08791847183708387a14081a25184a075a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1485_run0 : Option (Grid 11) := box17503_15_gram1485_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1485_run0_eq : (box17503_15_gram1483_right.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a082a0a380a08791847183708387a14081a25184a075a851a887a384a1a381a081)) = box17503_15_gram1485_run0 := by decide +kernel

private def box17503_15_gram1485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1485_run0.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a082a0a380a08791847183708387a14081))).map Grid.toRows)
private def box17503_15_gram1485_run8 : Option (Grid 11) := box17503_15_gram1485_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1485_run8_eq : (box17503_15_gram1485_run0.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a082a0a380a08791847183708387a14081)) = box17503_15_gram1485_run8 := by decide +kernel

private def box17503_15_gram1485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1485_run8.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a0))).map Grid.toRows)
private def box17503_15_gram1485_run16 : Option (Grid 11) := box17503_15_gram1485_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1485_run16_eq : (box17503_15_gram1485_run8.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a0)) = box17503_15_gram1485_run16 := by decide +kernel

private def box17503_15_gram1485_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1485_run16.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a8))).map Grid.toRows)
private def box17503_15_gram1485_run24 : Option (Grid 11) := box17503_15_gram1485_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1485_run24_eq : (box17503_15_gram1485_run16.bind (run row17503Orientation.signs 8 0x953295a192a132919381a92195212130321021a953a8)) = box17503_15_gram1485_run24 := by decide +kernel

private def box17503_15_gram1485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1485_run24.bind (run row17503Orientation.signs 3 0x953295a192a1))).map Grid.toRows)
private def box17503_15_gram1485_run32 : Option (Grid 11) := box17503_15_gram1485_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1485_run32_eq : (box17503_15_gram1485_run24.bind (run row17503Orientation.signs 3 0x953295a192a1)) = box17503_15_gram1485_run32 := by decide +kernel

private theorem box17503_15_gram1485_run : box17503_15_gram1483_right.bind (run row17503Orientation.signs 35 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a082a0a380a08791847183708387a14081a25184a075a851a887a384a1a381a081) = box17503_15_gram1485_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a082a0a380a08791847183708387a14081a25184a075a851a887a384a1a381a081 box17503_15_gram1485_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a082a0a380a08791847183708387a14081 box17503_15_gram1485_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a0 box17503_15_gram1485_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x953295a192a132919381a92195212130321021a953a8 box17503_15_gram1485_run24_eq (box17503_15_gram1485_run32_eq))))

def box17503_15_gram1485 : Tree 11 := .close 35 0x953295a192a132919381a92195212130321021a953a89276a2857285918475a1a981978184a082a0a380a08791847183708387a14081a25184a075a851a887a384a1a381a081
private theorem box17503_15_gram1485_checked : box17503_15_gram1485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1483_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1485_run (by decide +kernel)

def box17503_15_gram1483 : Tree 11 := .split 3 0x408184a1a081 8 10 (-66030530111298) box17503_15_gram1484 box17503_15_gram1485
private theorem box17503_15_gram1483_checked : box17503_15_gram1483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1482_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1483_run box17503_15_gram1483_left_eq box17503_15_gram1483_right_eq box17503_15_gram1484_checked box17503_15_gram1485_checked

private def box17503_15_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1482_right.bind (run row17503Orientation.signs 6 0x9041408151a4918484a1a041))).map Grid.toRows)
private def box17503_15_gram1486_run0 : Option (Grid 11) := box17503_15_gram1486_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1486_run0_eq : (box17503_15_gram1482_right.bind (run row17503Orientation.signs 6 0x9041408151a4918484a1a041)) = box17503_15_gram1486_run0 := by decide +kernel

private theorem box17503_15_gram1486_run : box17503_15_gram1482_right.bind (run row17503Orientation.signs 6 0x9041408151a4918484a1a041) = box17503_15_gram1486_run0 :=
  box17503_15_gram1486_run0_eq

private def box17503_15_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1486_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1486_left : Option (Grid 11) := box17503_15_gram1486_leftRows.map Grid.ofRows
private theorem box17503_15_gram1486_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1486_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram1486_left := by decide +kernel

private def box17503_15_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1486_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1486_right : Option (Grid 11) := box17503_15_gram1486_rightRows.map Grid.ofRows
private theorem box17503_15_gram1486_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1486_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram1486_right := by decide +kernel

private def box17503_15_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1486_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_15_gram1487_run0 : Option (Grid 11) := box17503_15_gram1487_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1487_run0_eq : (box17503_15_gram1486_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a28582a0a28582a0a25151a8)) = box17503_15_gram1487_run0 := by decide +kernel

private def box17503_15_gram1487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1487_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram1487_run8 : Option (Grid 11) := box17503_15_gram1487_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1487_run8_eq : (box17503_15_gram1487_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram1487_run8 := by decide +kernel

private theorem box17503_15_gram1487_run : box17503_15_gram1486_left.bind (run row17503Orientation.signs 9 0xa28584a082a0a28582a0a28582a0a25151a8) = box17503_15_gram1487_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28584a082a0a28582a0a28582a0a25151a8 box17503_15_gram1487_run0_eq (box17503_15_gram1487_run8_eq)

private def box17503_15_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1487_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1487_left : Option (Grid 11) := box17503_15_gram1487_leftRows.map Grid.ofRows
private theorem box17503_15_gram1487_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1487_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1487_left := by decide +kernel

private def box17503_15_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1487_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1487_right : Option (Grid 11) := box17503_15_gram1487_rightRows.map Grid.ofRows
private theorem box17503_15_gram1487_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1487_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1487_right := by decide +kernel

private def box17503_15_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1487_left.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a981978193814381408184a082a021a0958053a850a8a2859184908487a384a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1488_run0 : Option (Grid 11) := box17503_15_gram1488_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1488_run0_eq : (box17503_15_gram1487_left.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a981978193814381408184a082a021a0958053a850a8a2859184908487a384a1a381a0814081803182a0)) = box17503_15_gram1488_run0 := by decide +kernel

private def box17503_15_gram1488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1488_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a981978193814381408184a082a021a0958053a850a8a2859184))).map Grid.toRows)
private def box17503_15_gram1488_run8 : Option (Grid 11) := box17503_15_gram1488_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1488_run8_eq : (box17503_15_gram1488_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a981978193814381408184a082a021a0958053a850a8a2859184)) = box17503_15_gram1488_run8 := by decide +kernel

private def box17503_15_gram1488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1488_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a9819781938143814081))).map Grid.toRows)
private def box17503_15_gram1488_run16 : Option (Grid 11) := box17503_15_gram1488_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1488_run16_eq : (box17503_15_gram1488_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a9819781938143814081)) = box17503_15_gram1488_run16 := by decide +kernel

private def box17503_15_gram1488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1488_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a2859285918490849543))).map Grid.toRows)
private def box17503_15_gram1488_run24 : Option (Grid 11) := box17503_15_gram1488_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1488_run24_eq : (box17503_15_gram1488_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a121a09180a940a9207296a2859285918490849543)) = box17503_15_gram1488_run24 := by decide +kernel

private def box17503_15_gram1488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1488_run24.bind (run row17503Orientation.signs 6 0x976297a192a172a121a09180))).map Grid.toRows)
private def box17503_15_gram1488_run32 : Option (Grid 11) := box17503_15_gram1488_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1488_run32_eq : (box17503_15_gram1488_run24.bind (run row17503Orientation.signs 6 0x976297a192a172a121a09180)) = box17503_15_gram1488_run32 := by decide +kernel

private theorem box17503_15_gram1488_run : box17503_15_gram1487_left.bind (run row17503Orientation.signs 38 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a981978193814381408184a082a021a0958053a850a8a2859184908487a384a1a381a0814081803182a0) = box17503_15_gram1488_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a981978193814381408184a082a021a0958053a850a8a2859184908487a384a1a381a0814081803182a0 box17503_15_gram1488_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a981978193814381408184a082a021a0958053a850a8a2859184 box17503_15_gram1488_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a9819781938143814081 box17503_15_gram1488_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a172a121a09180a940a9207296a2859285918490849543 box17503_15_gram1488_run24_eq (box17503_15_gram1488_run32_eq))))

def box17503_15_gram1488 : Tree 11 := .close 38 0x976297a192a172a121a09180a940a9207296a2859285918490849543905254a192a1a981978193814381408184a082a021a0958053a850a8a2859184908487a384a1a381a0814081803182a0
private theorem box17503_15_gram1488_checked : box17503_15_gram1488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1487_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1488_run (by decide +kernel)

private def box17503_15_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1487_right.bind (run row17503Orientation.signs 8 0x809490a2905292a0a940a285905292a1a981408182a021a0958050a8a2859184908484a1a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1489_run0 : Option (Grid 11) := box17503_15_gram1489_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1489_run0_eq : (box17503_15_gram1487_right.bind (run row17503Orientation.signs 8 0x809490a2905292a0a940a285905292a1a981408182a021a0958050a8a2859184908484a1a0814081803182a0)) = box17503_15_gram1489_run0 := by decide +kernel

private def box17503_15_gram1489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1489_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a0a940a285905292a1a981408182a021a0958050a8))).map Grid.toRows)
private def box17503_15_gram1489_run8 : Option (Grid 11) := box17503_15_gram1489_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1489_run8_eq : (box17503_15_gram1489_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a0a940a285905292a1a981408182a021a0958050a8)) = box17503_15_gram1489_run8 := by decide +kernel

private def box17503_15_gram1489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1489_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a0a940a285))).map Grid.toRows)
private def box17503_15_gram1489_run16 : Option (Grid 11) := box17503_15_gram1489_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1489_run16_eq : (box17503_15_gram1489_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a0a940a285)) = box17503_15_gram1489_run16 := by decide +kernel

private theorem box17503_15_gram1489_run : box17503_15_gram1487_right.bind (run row17503Orientation.signs 22 0x809490a2905292a0a940a285905292a1a981408182a021a0958050a8a2859184908484a1a0814081803182a0) = box17503_15_gram1489_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a0a940a285905292a1a981408182a021a0958050a8a2859184908484a1a0814081803182a0 box17503_15_gram1489_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a0a940a285905292a1a981408182a021a0958050a8 box17503_15_gram1489_run8_eq (box17503_15_gram1489_run16_eq))

def box17503_15_gram1489 : Tree 11 := .close 22 0x809490a2905292a0a940a285905292a1a981408182a021a0958050a8a2859184908484a1a0814081803182a0
private theorem box17503_15_gram1489_checked : box17503_15_gram1489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1487_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1489_run (by decide +kernel)

def box17503_15_gram1487 : Tree 11 := .split 9 0xa28584a082a0a28582a0a28582a0a25151a8 1 8 (141423225660397) box17503_15_gram1488 box17503_15_gram1489
private theorem box17503_15_gram1487_checked : box17503_15_gram1487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1486_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1487_run box17503_15_gram1487_left_eq box17503_15_gram1487_right_eq box17503_15_gram1488_checked box17503_15_gram1489_checked

private def box17503_15_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1486_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28584a082a0a25151a8a081))).map Grid.toRows)
private def box17503_15_gram1490_run0 : Option (Grid 11) := box17503_15_gram1490_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1490_run0_eq : (box17503_15_gram1486_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28584a082a0a25151a8a081)) = box17503_15_gram1490_run0 := by decide +kernel

private def box17503_15_gram1490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1490_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_15_gram1490_run8 : Option (Grid 11) := box17503_15_gram1490_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1490_run8_eq : (box17503_15_gram1490_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_15_gram1490_run8 := by decide +kernel

private theorem box17503_15_gram1490_run : box17503_15_gram1486_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28584a082a0a25151a8a081) = box17503_15_gram1490_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28584a082a0a25151a8a081 box17503_15_gram1490_run0_eq (box17503_15_gram1490_run8_eq)

private def box17503_15_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1490_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1490_left : Option (Grid 11) := box17503_15_gram1490_leftRows.map Grid.ofRows
private theorem box17503_15_gram1490_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1490_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1490_left := by decide +kernel

private def box17503_15_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1490_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1490_right : Option (Grid 11) := box17503_15_gram1490_rightRows.map Grid.ofRows
private theorem box17503_15_gram1490_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1490_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1490_right := by decide +kernel

private def box17503_15_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1490_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954387a175a174a154a1978174819381438184a082a042a075a853a851a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram1491_run0 : Option (Grid 11) := box17503_15_gram1491_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1491_run0_eq : (box17503_15_gram1490_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954387a175a174a154a1978174819381438184a082a042a075a853a851a8918487a384a1a381a0818031)) = box17503_15_gram1491_run0 := by decide +kernel

private def box17503_15_gram1491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1491_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954387a175a174a154a1978174819381438184a082a042a075a8))).map Grid.toRows)
private def box17503_15_gram1491_run8 : Option (Grid 11) := box17503_15_gram1491_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1491_run8_eq : (box17503_15_gram1491_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954387a175a174a154a1978174819381438184a082a042a075a8)) = box17503_15_gram1491_run8 := by decide +kernel

private def box17503_15_gram1491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1491_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954387a175a174a154a1))).map Grid.toRows)
private def box17503_15_gram1491_run16 : Option (Grid 11) := box17503_15_gram1491_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1491_run16_eq : (box17503_15_gram1491_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954387a175a174a154a1)) = box17503_15_gram1491_run16 := by decide +kernel

private def box17503_15_gram1491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1491_run16.bind (run row17503Orientation.signs 5 0x429882a742a772969276))).map Grid.toRows)
private def box17503_15_gram1491_run24 : Option (Grid 11) := box17503_15_gram1491_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1491_run24_eq : (box17503_15_gram1491_run16.bind (run row17503Orientation.signs 5 0x429882a742a772969276)) = box17503_15_gram1491_run24 := by decide +kernel

private theorem box17503_15_gram1491_run : box17503_15_gram1490_left.bind (run row17503Orientation.signs 29 0x429882a742a772969276a28592857285954387a175a174a154a1978174819381438184a082a042a075a853a851a8918487a384a1a381a0818031) = box17503_15_gram1491_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x429882a742a772969276a28592857285954387a175a174a154a1978174819381438184a082a042a075a853a851a8918487a384a1a381a0818031 box17503_15_gram1491_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a742a772969276a28592857285954387a175a174a154a1978174819381438184a082a042a075a8 box17503_15_gram1491_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a742a772969276a28592857285954387a175a174a154a1 box17503_15_gram1491_run16_eq (box17503_15_gram1491_run24_eq)))

def box17503_15_gram1491 : Tree 11 := .close 29 0x429882a742a772969276a28592857285954387a175a174a154a1978174819381438184a082a042a075a853a851a8918487a384a1a381a0818031
private theorem box17503_15_gram1491_checked : box17503_15_gram1491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1490_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1491_run (by decide +kernel)

private def box17503_15_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1490_right.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a042a021a0958053a851a850a8a2859184908487a384a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1492_run0 : Option (Grid 11) := box17503_15_gram1492_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1492_run0_eq : (box17503_15_gram1490_right.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a042a021a0958053a851a850a8a2859184908487a384a1a381a0814081803182a0)) = box17503_15_gram1492_run0 := by decide +kernel

private def box17503_15_gram1492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1492_run0.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a042a021a0958053a851a850a8a2859184))).map Grid.toRows)
private def box17503_15_gram1492_run8 : Option (Grid 11) := box17503_15_gram1492_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1492_run8_eq : (box17503_15_gram1492_run0.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a042a021a0958053a851a850a8a2859184)) = box17503_15_gram1492_run8 := by decide +kernel

private def box17503_15_gram1492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1492_run8.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a0))).map Grid.toRows)
private def box17503_15_gram1492_run16 : Option (Grid 11) := box17503_15_gram1492_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1492_run16_eq : (box17503_15_gram1492_run8.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a0)) = box17503_15_gram1492_run16 := by decide +kernel

private def box17503_15_gram1492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1492_run16.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a1))).map Grid.toRows)
private def box17503_15_gram1492_run24 : Option (Grid 11) := box17503_15_gram1492_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1492_run24_eq : (box17503_15_gram1492_run16.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a1)) = box17503_15_gram1492_run24 := by decide +kernel

private def box17503_15_gram1492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1492_run24.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298))).map Grid.toRows)
private def box17503_15_gram1492_run32 : Option (Grid 11) := box17503_15_gram1492_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1492_run32_eq : (box17503_15_gram1492_run24.bind (run row17503Orientation.signs 8 0x21a77296927697a421a4429372a193813240a9204298)) = box17503_15_gram1492_run32 := by decide +kernel

private def box17503_15_gram1492_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1492_run32.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_15_gram1492_run40 : Option (Grid 11) := box17503_15_gram1492_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1492_run40_eq : (box17503_15_gram1492_run32.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_15_gram1492_run40 := by decide +kernel

private theorem box17503_15_gram1492_run : box17503_15_gram1490_right.bind (run row17503Orientation.signs 43 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a042a021a0958053a851a850a8a2859184908487a384a1a381a0814081803182a0) = box17503_15_gram1492_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a042a021a0958053a851a850a8a2859184908487a384a1a381a0814081803182a0 box17503_15_gram1492_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a042a021a0958053a851a850a8a2859184 box17503_15_gram1492_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a0 box17503_15_gram1492_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a1 box17503_15_gram1492_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296927697a421a4429372a193813240a9204298 box17503_15_gram1492_run32_eq (box17503_15_gram1492_run40_eq)))))

def box17503_15_gram1492 : Tree 11 := .close 43 0x21a77296927697a421a4429372a193813240a9204298a2859285918490849543905274a154a192a1a981748193814381408184a082a042a021a0958053a851a850a8a2859184908487a384a1a381a0814081803182a0
private theorem box17503_15_gram1492_checked : box17503_15_gram1492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1490_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1492_run (by decide +kernel)

def box17503_15_gram1490 : Tree 11 := .split 10 0xa28582a0a28582a0a28584a082a0a25151a8a081 1 8 (141423225660397) box17503_15_gram1491 box17503_15_gram1492
private theorem box17503_15_gram1490_checked : box17503_15_gram1490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1486_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1490_run box17503_15_gram1490_left_eq box17503_15_gram1490_right_eq box17503_15_gram1491_checked box17503_15_gram1492_checked

def box17503_15_gram1486 : Tree 11 := .split 6 0x9041408151a4918484a1a041 8 10 (-66030530111298) box17503_15_gram1487 box17503_15_gram1490
private theorem box17503_15_gram1486_checked : box17503_15_gram1486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1482_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1486_run box17503_15_gram1486_left_eq box17503_15_gram1486_right_eq box17503_15_gram1487_checked box17503_15_gram1490_checked

def box17503_15_gram1482 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (115145091884018) box17503_15_gram1483 box17503_15_gram1486
private theorem box17503_15_gram1482_checked : box17503_15_gram1482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1478_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1482_run box17503_15_gram1482_left_eq box17503_15_gram1482_right_eq box17503_15_gram1483_checked box17503_15_gram1486_checked

def box17503_15_gram1478 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram1479 box17503_15_gram1482
private theorem box17503_15_gram1478_checked : box17503_15_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1454_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1478_run box17503_15_gram1478_left_eq box17503_15_gram1478_right_eq box17503_15_gram1479_checked box17503_15_gram1482_checked

def box17503_15_gram1454 : Tree 11 := .split 0 0x0 8 10 (-78309170554478) box17503_15_gram1455 box17503_15_gram1478
theorem box17503_15_gram1454_checked : box17503_15_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1453_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1454_run box17503_15_gram1454_left_eq box17503_15_gram1454_right_eq box17503_15_gram1455_checked box17503_15_gram1478_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
