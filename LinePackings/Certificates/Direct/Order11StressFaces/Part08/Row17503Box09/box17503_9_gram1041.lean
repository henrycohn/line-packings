module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1023_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_9_gram1041_run0 : Option (Grid 11) := box17503_9_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1041_run0_eq : (box17503_9_gram1023_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_9_gram1041_run0 := by decide +kernel

private theorem box17503_9_gram1041_run : box17503_9_gram1023_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_9_gram1041_run0 :=
  box17503_9_gram1041_run0_eq

private def box17503_9_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1041_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram1041_left : Option (Grid 11) := box17503_9_gram1041_leftRows.map Grid.ofRows
private theorem box17503_9_gram1041_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1041_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram1041_left := by decide +kernel

private def box17503_9_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1041_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram1041_right : Option (Grid 11) := box17503_9_gram1041_rightRows.map Grid.ofRows
private theorem box17503_9_gram1041_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1041_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram1041_right := by decide +kernel

private theorem box17503_9_gram1042_run : box17503_9_gram1041_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1041_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1041_left

private def box17503_9_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1041_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1042_left : Option (Grid 11) := box17503_9_gram1042_leftRows.map Grid.ofRows
private theorem box17503_9_gram1042_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1041_left 0 0 1 8 (125347651575098) false = box17503_9_gram1042_left := by decide +kernel

private def box17503_9_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1041_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1042_right : Option (Grid 11) := box17503_9_gram1042_rightRows.map Grid.ofRows
private theorem box17503_9_gram1042_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1041_left 0 0 1 8 (125347651575098) true = box17503_9_gram1042_right := by decide +kernel

private def box17503_9_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1042_left.bind (run row17503Orientation.signs 8 0x9041918484a0a0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_9_gram1043_run0 : Option (Grid 11) := box17503_9_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1043_run0_eq : (box17503_9_gram1042_left.bind (run row17503Orientation.signs 8 0x9041918484a0a0814081a08384a1a3818031)) = box17503_9_gram1043_run0 := by decide +kernel

private def box17503_9_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1043_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_9_gram1043_run8 : Option (Grid 11) := box17503_9_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1043_run8_eq : (box17503_9_gram1043_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_9_gram1043_run8 := by decide +kernel

private theorem box17503_9_gram1043_run : box17503_9_gram1042_left.bind (run row17503Orientation.signs 9 0x9041918484a0a0814081a08384a1a3818031) = box17503_9_gram1043_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9041918484a0a0814081a08384a1a3818031 box17503_9_gram1043_run0_eq (box17503_9_gram1043_run8_eq)

private def box17503_9_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1043_run8 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1043_left : Option (Grid 11) := box17503_9_gram1043_leftRows.map Grid.ofRows
private theorem box17503_9_gram1043_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1043_run8 0 0 1 10 (135645544046627) false = box17503_9_gram1043_left := by decide +kernel

private def box17503_9_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1043_run8 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1043_right : Option (Grid 11) := box17503_9_gram1043_rightRows.map Grid.ofRows
private theorem box17503_9_gram1043_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1043_run8 0 0 1 10 (135645544046627) true = box17503_9_gram1043_right := by decide +kernel

private def box17503_9_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1043_left.bind (run row17503Orientation.signs 3 0xa25151a8a081))).map Grid.toRows)
private def box17503_9_gram1044_run0 : Option (Grid 11) := box17503_9_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1044_run0_eq : (box17503_9_gram1043_left.bind (run row17503Orientation.signs 3 0xa25151a8a081)) = box17503_9_gram1044_run0 := by decide +kernel

private theorem box17503_9_gram1044_run : box17503_9_gram1043_left.bind (run row17503Orientation.signs 3 0xa25151a8a081) = box17503_9_gram1044_run0 :=
  box17503_9_gram1044_run0_eq

private def box17503_9_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1044_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1044_left : Option (Grid 11) := box17503_9_gram1044_leftRows.map Grid.ofRows
private theorem box17503_9_gram1044_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1044_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1044_left := by decide +kernel

private def box17503_9_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1044_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1044_right : Option (Grid 11) := box17503_9_gram1044_rightRows.map Grid.ofRows
private theorem box17503_9_gram1044_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1044_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1044_right := by decide +kernel

private def box17503_9_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1044_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a19781748193814381873182a042a075a882a59184718387a154a1a25184a053a851a887a3a381408184a0))).map Grid.toRows)
private def box17503_9_gram1045_run0 : Option (Grid 11) := box17503_9_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1045_run0_eq : (box17503_9_gram1044_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a19781748193814381873182a042a075a882a59184718387a154a1a25184a053a851a887a3a381408184a0)) = box17503_9_gram1045_run0 := by decide +kernel

private def box17503_9_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1045_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a19781748193814381873182a042a075a882a59184718387a154a1))).map Grid.toRows)
private def box17503_9_gram1045_run8 : Option (Grid 11) := box17503_9_gram1045_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1045_run8_eq : (box17503_9_gram1045_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a19781748193814381873182a042a075a882a59184718387a154a1)) = box17503_9_gram1045_run8 := by decide +kernel

private def box17503_9_gram1045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1045_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a197817481938143818731))).map Grid.toRows)
private def box17503_9_gram1045_run16 : Option (Grid 11) := box17503_9_gram1045_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1045_run16_eq : (box17503_9_gram1045_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a197817481938143818731)) = box17503_9_gram1045_run16 := by decide +kernel

private def box17503_9_gram1045_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1045_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285))).map Grid.toRows)
private def box17503_9_gram1045_run24 : Option (Grid 11) := box17503_9_gram1045_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1045_run24_eq : (box17503_9_gram1045_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285)) = box17503_9_gram1045_run24 := by decide +kernel

private theorem box17503_9_gram1045_run : box17503_9_gram1044_left.bind (run row17503Orientation.signs 31 0x429882a742a772969276a28592857285954374a19781748193814381873182a042a075a882a59184718387a154a1a25184a053a851a887a3a381408184a0) = box17503_9_gram1045_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a28592857285954374a19781748193814381873182a042a075a882a59184718387a154a1a25184a053a851a887a3a381408184a0 box17503_9_gram1045_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a28592857285954374a19781748193814381873182a042a075a882a59184718387a154a1 box17503_9_gram1045_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a28592857285954374a197817481938143818731 box17503_9_gram1045_run16_eq (box17503_9_gram1045_run24_eq)))

def box17503_9_gram1045 : Tree 11 := .close 31 0x429882a742a772969276a28592857285954374a19781748193814381873182a042a075a882a59184718387a154a1a25184a053a851a887a3a381408184a0
private theorem box17503_9_gram1045_checked : box17503_9_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1044_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1045_run (by decide +kernel)

private def box17503_9_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1044_right.bind (run row17503Orientation.signs 8 0x905292a1a98121a09580a28591849084408184a082a050a8a285a081408182a0))).map Grid.toRows)
private def box17503_9_gram1046_run0 : Option (Grid 11) := box17503_9_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1046_run0_eq : (box17503_9_gram1044_right.bind (run row17503Orientation.signs 8 0x905292a1a98121a09580a28591849084408184a082a050a8a285a081408182a0)) = box17503_9_gram1046_run0 := by decide +kernel

private def box17503_9_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1046_run0.bind (run row17503Orientation.signs 8 0x905292a1a98121a09580a28591849084))).map Grid.toRows)
private def box17503_9_gram1046_run8 : Option (Grid 11) := box17503_9_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1046_run8_eq : (box17503_9_gram1046_run0.bind (run row17503Orientation.signs 8 0x905292a1a98121a09580a28591849084)) = box17503_9_gram1046_run8 := by decide +kernel

private theorem box17503_9_gram1046_run : box17503_9_gram1044_right.bind (run row17503Orientation.signs 16 0x905292a1a98121a09580a28591849084408184a082a050a8a285a081408182a0) = box17503_9_gram1046_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292a1a98121a09580a28591849084408184a082a050a8a285a081408182a0 box17503_9_gram1046_run0_eq (box17503_9_gram1046_run8_eq)

def box17503_9_gram1046 : Tree 11 := .close 16 0x905292a1a98121a09580a28591849084408184a082a050a8a285a081408182a0
private theorem box17503_9_gram1046_checked : box17503_9_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1044_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1046_run (by decide +kernel)

def box17503_9_gram1044 : Tree 11 := .split 3 0xa25151a8a081 8 10 (-85348871611687) box17503_9_gram1045 box17503_9_gram1046
private theorem box17503_9_gram1044_checked : box17503_9_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1043_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1044_run box17503_9_gram1044_left_eq box17503_9_gram1044_right_eq box17503_9_gram1045_checked box17503_9_gram1046_checked

private def box17503_9_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1043_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram1047_run0 : Option (Grid 11) := box17503_9_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1047_run0_eq : (box17503_9_gram1043_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram1047_run0 := by decide +kernel

private theorem box17503_9_gram1047_run : box17503_9_gram1043_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram1047_run0 :=
  box17503_9_gram1047_run0_eq

private def box17503_9_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1047_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1047_left : Option (Grid 11) := box17503_9_gram1047_leftRows.map Grid.ofRows
private theorem box17503_9_gram1047_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1047_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1047_left := by decide +kernel

private def box17503_9_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1047_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1047_right : Option (Grid 11) := box17503_9_gram1047_rightRows.map Grid.ofRows
private theorem box17503_9_gram1047_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1047_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1047_right := by decide +kernel

private def box17503_9_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1047_left.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a98182a021a0a28591849084408184a082a04081a25184a0958051a850a882a590844081))).map Grid.toRows)
private def box17503_9_gram1048_run0 : Option (Grid 11) := box17503_9_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1048_run0_eq : (box17503_9_gram1047_left.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a98182a021a0a28591849084408184a082a04081a25184a0958051a850a882a590844081)) = box17503_9_gram1048_run0 := by decide +kernel

private def box17503_9_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1048_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a98182a021a0a28591849084408184a082a04081))).map Grid.toRows)
private def box17503_9_gram1048_run8 : Option (Grid 11) := box17503_9_gram1048_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1048_run8_eq : (box17503_9_gram1048_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a98182a021a0a28591849084408184a082a04081)) = box17503_9_gram1048_run8 := by decide +kernel

private def box17503_9_gram1048_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1048_run8.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a98182a0))).map Grid.toRows)
private def box17503_9_gram1048_run16 : Option (Grid 11) := box17503_9_gram1048_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1048_run16_eq : (box17503_9_gram1048_run8.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a98182a0)) = box17503_9_gram1048_run16 := by decide +kernel

private theorem box17503_9_gram1048_run : box17503_9_gram1047_left.bind (run row17503Orientation.signs 24 0xa940a9204098a285905292a1a98182a021a0a28591849084408184a082a04081a25184a0958051a850a882a590844081) = box17503_9_gram1048_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa940a9204098a285905292a1a98182a021a0a28591849084408184a082a04081a25184a0958051a850a882a590844081 box17503_9_gram1048_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa940a9204098a285905292a1a98182a021a0a28591849084408184a082a04081 box17503_9_gram1048_run8_eq (box17503_9_gram1048_run16_eq))

def box17503_9_gram1048 : Tree 11 := .close 24 0xa940a9204098a285905292a1a98182a021a0a28591849084408184a082a04081a25184a0958051a850a882a590844081
private theorem box17503_9_gram1048_checked : box17503_9_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1047_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1048_run (by decide +kernel)

private def box17503_9_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1047_right.bind (run row17503Orientation.signs 8 0x8094905292a121a0a2859184408184a082a0a251a980958051a850a89084a0814081))).map Grid.toRows)
private def box17503_9_gram1049_run0 : Option (Grid 11) := box17503_9_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1049_run0_eq : (box17503_9_gram1047_right.bind (run row17503Orientation.signs 8 0x8094905292a121a0a2859184408184a082a0a251a980958051a850a89084a0814081)) = box17503_9_gram1049_run0 := by decide +kernel

private def box17503_9_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1049_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a0a2859184408184a082a0))).map Grid.toRows)
private def box17503_9_gram1049_run8 : Option (Grid 11) := box17503_9_gram1049_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1049_run8_eq : (box17503_9_gram1049_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a0a2859184408184a082a0)) = box17503_9_gram1049_run8 := by decide +kernel

private def box17503_9_gram1049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1049_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1049_run16 : Option (Grid 11) := box17503_9_gram1049_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1049_run16_eq : (box17503_9_gram1049_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1049_run16 := by decide +kernel

private theorem box17503_9_gram1049_run : box17503_9_gram1047_right.bind (run row17503Orientation.signs 17 0x8094905292a121a0a2859184408184a082a0a251a980958051a850a89084a0814081) = box17503_9_gram1049_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a121a0a2859184408184a082a0a251a980958051a850a89084a0814081 box17503_9_gram1049_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a121a0a2859184408184a082a0 box17503_9_gram1049_run8_eq (box17503_9_gram1049_run16_eq))

def box17503_9_gram1049 : Tree 11 := .close 17 0x8094905292a121a0a2859184408184a082a0a251a980958051a850a89084a0814081
private theorem box17503_9_gram1049_checked : box17503_9_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1047_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1049_run (by decide +kernel)

def box17503_9_gram1047 : Tree 11 := .split 1 0xa041 8 10 (-85348871611687) box17503_9_gram1048 box17503_9_gram1049
private theorem box17503_9_gram1047_checked : box17503_9_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1043_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1047_run box17503_9_gram1047_left_eq box17503_9_gram1047_right_eq box17503_9_gram1048_checked box17503_9_gram1049_checked

def box17503_9_gram1043 : Tree 11 := .split 9 0x9041918484a0a0814081a08384a1a3818031 1 10 (135645544046627) box17503_9_gram1044 box17503_9_gram1047
private theorem box17503_9_gram1043_checked : box17503_9_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1042_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1043_run box17503_9_gram1043_left_eq box17503_9_gram1043_right_eq box17503_9_gram1044_checked box17503_9_gram1047_checked

private def box17503_9_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1042_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram1050_run0 : Option (Grid 11) := box17503_9_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1050_run0_eq : (box17503_9_gram1042_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram1050_run0 := by decide +kernel

private theorem box17503_9_gram1050_run : box17503_9_gram1042_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram1050_run0 :=
  box17503_9_gram1050_run0_eq

private def box17503_9_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1050_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1050_left : Option (Grid 11) := box17503_9_gram1050_leftRows.map Grid.ofRows
private theorem box17503_9_gram1050_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1050_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1050_left := by decide +kernel

private def box17503_9_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1050_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1050_right : Option (Grid 11) := box17503_9_gram1050_rightRows.map Grid.ofRows
private theorem box17503_9_gram1050_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1050_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1050_right := by decide +kernel

private def box17503_9_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1050_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_9_gram1051_run0 : Option (Grid 11) := box17503_9_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1051_run0_eq : (box17503_9_gram1050_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_9_gram1051_run0 := by decide +kernel

private theorem box17503_9_gram1051_run : box17503_9_gram1050_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_9_gram1051_run0 :=
  box17503_9_gram1051_run0_eq

private def box17503_9_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1051_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1051_left : Option (Grid 11) := box17503_9_gram1051_leftRows.map Grid.ofRows
private theorem box17503_9_gram1051_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1051_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1051_left := by decide +kernel

private def box17503_9_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1051_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1051_right : Option (Grid 11) := box17503_9_gram1051_rightRows.map Grid.ofRows
private theorem box17503_9_gram1051_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1051_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1051_right := by decide +kernel

private def box17503_9_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1051_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a054a14081a25153a851a884a1a081))).map Grid.toRows)
private def box17503_9_gram1052_run0 : Option (Grid 11) := box17503_9_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1052_run0_eq : (box17503_9_gram1051_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a054a14081a25153a851a884a1a081)) = box17503_9_gram1052_run0 := by decide +kernel

private def box17503_9_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1052_run0.bind (run row17503Orientation.signs 4 0xa28582a0a2859041))).map Grid.toRows)
private def box17503_9_gram1052_run8 : Option (Grid 11) := box17503_9_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1052_run8_eq : (box17503_9_gram1052_run0.bind (run row17503Orientation.signs 4 0xa28582a0a2859041)) = box17503_9_gram1052_run8 := by decide +kernel

private theorem box17503_9_gram1052_run : box17503_9_gram1051_left.bind (run row17503Orientation.signs 12 0xa28582a0a285904182a054a14081a25153a851a884a1a081) = box17503_9_gram1052_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a285904182a054a14081a25153a851a884a1a081 box17503_9_gram1052_run0_eq (box17503_9_gram1052_run8_eq)

private def box17503_9_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1052_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1052_left : Option (Grid 11) := box17503_9_gram1052_leftRows.map Grid.ofRows
private theorem box17503_9_gram1052_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1052_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1052_left := by decide +kernel

private def box17503_9_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1052_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1052_right : Option (Grid 11) := box17503_9_gram1052_rightRows.map Grid.ofRows
private theorem box17503_9_gram1052_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1052_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1052_right := by decide +kernel

private def box17503_9_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1052_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a0814081))).map Grid.toRows)
private def box17503_9_gram1053_run0 : Option (Grid 11) := box17503_9_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1053_run0_eq : (box17503_9_gram1052_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a0814081)) = box17503_9_gram1053_run0 := by decide +kernel

private def box17503_9_gram1053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1053_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0))).map Grid.toRows)
private def box17503_9_gram1053_run8 : Option (Grid 11) := box17503_9_gram1053_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1053_run8_eq : (box17503_9_gram1053_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0)) = box17503_9_gram1053_run8 := by decide +kernel

private theorem box17503_9_gram1053_run : box17503_9_gram1052_left.bind (run row17503Orientation.signs 14 0x809490a2905292a1a98121a050a89184954384a193814381a0814081) = box17503_9_gram1053_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a98121a050a89184954384a193814381a0814081 box17503_9_gram1053_run0_eq (box17503_9_gram1053_run8_eq)

def box17503_9_gram1053 : Tree 11 := .close 14 0x809490a2905292a1a98121a050a89184954384a193814381a0814081
private theorem box17503_9_gram1053_checked : box17503_9_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1052_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1053_run (by decide +kernel)

private def box17503_9_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1052_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1054_run0 : Option (Grid 11) := box17503_9_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1054_run0_eq : (box17503_9_gram1052_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_9_gram1054_run0 := by decide +kernel

private def box17503_9_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1054_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0))).map Grid.toRows)
private def box17503_9_gram1054_run8 : Option (Grid 11) := box17503_9_gram1054_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1054_run8_eq : (box17503_9_gram1054_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0)) = box17503_9_gram1054_run8 := by decide +kernel

private theorem box17503_9_gram1054_run : box17503_9_gram1052_right.bind (run row17503Orientation.signs 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031) = box17503_9_gram1054_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031 box17503_9_gram1054_run0_eq (box17503_9_gram1054_run8_eq)

def box17503_9_gram1054 : Tree 11 := .close 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_9_gram1054_checked : box17503_9_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1052_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1054_run (by decide +kernel)

def box17503_9_gram1052 : Tree 11 := .split 12 0xa28582a0a285904182a054a14081a25153a851a884a1a081 1 8 (137542440410966) box17503_9_gram1053 box17503_9_gram1054
private theorem box17503_9_gram1052_checked : box17503_9_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1051_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1052_run box17503_9_gram1052_left_eq box17503_9_gram1052_right_eq box17503_9_gram1053_checked box17503_9_gram1054_checked

private def box17503_9_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1051_right.bind (run row17503Orientation.signs 8 0xa285918484a082a0a285904182a0a285408182a054a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_9_gram1055_run0 : Option (Grid 11) := box17503_9_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1055_run0_eq : (box17503_9_gram1051_right.bind (run row17503Orientation.signs 8 0xa285918484a082a0a285904182a0a285408182a054a1a25153a851a884a1a081)) = box17503_9_gram1055_run0 := by decide +kernel

private def box17503_9_gram1055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1055_run0.bind (run row17503Orientation.signs 8 0xa285918484a082a0a285904182a0a285))).map Grid.toRows)
private def box17503_9_gram1055_run8 : Option (Grid 11) := box17503_9_gram1055_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1055_run8_eq : (box17503_9_gram1055_run0.bind (run row17503Orientation.signs 8 0xa285918484a082a0a285904182a0a285)) = box17503_9_gram1055_run8 := by decide +kernel

private theorem box17503_9_gram1055_run : box17503_9_gram1051_right.bind (run row17503Orientation.signs 16 0xa285918484a082a0a285904182a0a285408182a054a1a25153a851a884a1a081) = box17503_9_gram1055_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa285918484a082a0a285904182a0a285408182a054a1a25153a851a884a1a081 box17503_9_gram1055_run0_eq (box17503_9_gram1055_run8_eq)

private def box17503_9_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1055_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1055_left : Option (Grid 11) := box17503_9_gram1055_leftRows.map Grid.ofRows
private theorem box17503_9_gram1055_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1055_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1055_left := by decide +kernel

private def box17503_9_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1055_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1055_right : Option (Grid 11) := box17503_9_gram1055_rightRows.map Grid.ofRows
private theorem box17503_9_gram1055_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1055_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1055_right := by decide +kernel

private def box17503_9_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1055_left.bind (run row17503Orientation.signs 8 0x9084905292a1a981408184a021a050a89184954384a193814381a08140818031))).map Grid.toRows)
private def box17503_9_gram1056_run0 : Option (Grid 11) := box17503_9_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1056_run0_eq : (box17503_9_gram1055_left.bind (run row17503Orientation.signs 8 0x9084905292a1a981408184a021a050a89184954384a193814381a08140818031)) = box17503_9_gram1056_run0 := by decide +kernel

private def box17503_9_gram1056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1056_run0.bind (run row17503Orientation.signs 8 0x9084905292a1a981408184a021a050a8))).map Grid.toRows)
private def box17503_9_gram1056_run8 : Option (Grid 11) := box17503_9_gram1056_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1056_run8_eq : (box17503_9_gram1056_run0.bind (run row17503Orientation.signs 8 0x9084905292a1a981408184a021a050a8)) = box17503_9_gram1056_run8 := by decide +kernel

private theorem box17503_9_gram1056_run : box17503_9_gram1055_left.bind (run row17503Orientation.signs 16 0x9084905292a1a981408184a021a050a89184954384a193814381a08140818031) = box17503_9_gram1056_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9084905292a1a981408184a021a050a89184954384a193814381a08140818031 box17503_9_gram1056_run0_eq (box17503_9_gram1056_run8_eq)

def box17503_9_gram1056 : Tree 11 := .close 16 0x9084905292a1a981408184a021a050a89184954384a193814381a08140818031
private theorem box17503_9_gram1056_checked : box17503_9_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1055_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1056_run (by decide +kernel)

private def box17503_9_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1055_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a081))).map Grid.toRows)
private def box17503_9_gram1057_run0 : Option (Grid 11) := box17503_9_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1057_run0_eq : (box17503_9_gram1055_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a081)) = box17503_9_gram1057_run0 := by decide +kernel

private def box17503_9_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1057_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981))).map Grid.toRows)
private def box17503_9_gram1057_run8 : Option (Grid 11) := box17503_9_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1057_run8_eq : (box17503_9_gram1057_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981)) = box17503_9_gram1057_run8 := by decide +kernel

private theorem box17503_9_gram1057_run : box17503_9_gram1055_right.bind (run row17503Orientation.signs 13 0x809490a2905292a1a98121a050a89184954384a193814381a081) = box17503_9_gram1057_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a98121a050a89184954384a193814381a081 box17503_9_gram1057_run0_eq (box17503_9_gram1057_run8_eq)

def box17503_9_gram1057 : Tree 11 := .close 13 0x809490a2905292a1a98121a050a89184954384a193814381a081
private theorem box17503_9_gram1057_checked : box17503_9_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1055_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1057_run (by decide +kernel)

def box17503_9_gram1055 : Tree 11 := .split 16 0xa285918484a082a0a285904182a0a285408182a054a1a25153a851a884a1a081 1 8 (137542440410966) box17503_9_gram1056 box17503_9_gram1057
private theorem box17503_9_gram1055_checked : box17503_9_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1051_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1055_run box17503_9_gram1055_left_eq box17503_9_gram1055_right_eq box17503_9_gram1056_checked box17503_9_gram1057_checked

def box17503_9_gram1051 : Tree 11 := .split 2 0xa083a381 8 10 (-85348871611687) box17503_9_gram1052 box17503_9_gram1055
private theorem box17503_9_gram1051_checked : box17503_9_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1050_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1051_run box17503_9_gram1051_left_eq box17503_9_gram1051_right_eq box17503_9_gram1052_checked box17503_9_gram1055_checked

private def box17503_9_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1050_right.bind (run row17503Orientation.signs 3 0xa03191a4a381))).map Grid.toRows)
private def box17503_9_gram1058_run0 : Option (Grid 11) := box17503_9_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1058_run0_eq : (box17503_9_gram1050_right.bind (run row17503Orientation.signs 3 0xa03191a4a381)) = box17503_9_gram1058_run0 := by decide +kernel

private theorem box17503_9_gram1058_run : box17503_9_gram1050_right.bind (run row17503Orientation.signs 3 0xa03191a4a381) = box17503_9_gram1058_run0 :=
  box17503_9_gram1058_run0_eq

private def box17503_9_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1058_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1058_left : Option (Grid 11) := box17503_9_gram1058_leftRows.map Grid.ofRows
private theorem box17503_9_gram1058_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1058_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1058_left := by decide +kernel

private def box17503_9_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1058_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1058_right : Option (Grid 11) := box17503_9_gram1058_rightRows.map Grid.ofRows
private theorem box17503_9_gram1058_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1058_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1058_right := by decide +kernel

private def box17503_9_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1058_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081))).map Grid.toRows)
private def box17503_9_gram1059_run0 : Option (Grid 11) := box17503_9_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1059_run0_eq : (box17503_9_gram1058_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081)) = box17503_9_gram1059_run0 := by decide +kernel

private def box17503_9_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1059_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859031))).map Grid.toRows)
private def box17503_9_gram1059_run8 : Option (Grid 11) := box17503_9_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1059_run8_eq : (box17503_9_gram1059_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859031)) = box17503_9_gram1059_run8 := by decide +kernel

private theorem box17503_9_gram1059_run : box17503_9_gram1058_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081) = box17503_9_gram1059_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081 box17503_9_gram1059_run0_eq (box17503_9_gram1059_run8_eq)

private def box17503_9_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1059_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1059_left : Option (Grid 11) := box17503_9_gram1059_leftRows.map Grid.ofRows
private theorem box17503_9_gram1059_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1059_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1059_left := by decide +kernel

private def box17503_9_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1059_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1059_right : Option (Grid 11) := box17503_9_gram1059_rightRows.map Grid.ofRows
private theorem box17503_9_gram1059_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1059_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1059_right := by decide +kernel

private def box17503_9_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1059_left.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a98193814381908182a021a053a851a850a891849084954384a1a3814381a08140818031))).map Grid.toRows)
private def box17503_9_gram1060_run0 : Option (Grid 11) := box17503_9_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1060_run0_eq : (box17503_9_gram1059_left.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a98193814381908182a021a053a851a850a891849084954384a1a3814381a08140818031)) = box17503_9_gram1060_run0 := by decide +kernel

private def box17503_9_gram1060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1060_run0.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a98193814381908182a021a053a851a850a89184))).map Grid.toRows)
private def box17503_9_gram1060_run8 : Option (Grid 11) := box17503_9_gram1060_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1060_run8_eq : (box17503_9_gram1060_run0.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a98193814381908182a021a053a851a850a89184)) = box17503_9_gram1060_run8 := by decide +kernel

private def box17503_9_gram1060_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1060_run8.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a9819381))).map Grid.toRows)
private def box17503_9_gram1060_run16 : Option (Grid 11) := box17503_9_gram1060_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1060_run16_eq : (box17503_9_gram1060_run8.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a9819381)) = box17503_9_gram1060_run16 := by decide +kernel

private def box17503_9_gram1060_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1060_run16.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94142a021a09180a9204298))).map Grid.toRows)
private def box17503_9_gram1060_run24 : Option (Grid 11) := box17503_9_gram1060_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1060_run24_eq : (box17503_9_gram1060_run16.bind (run row17503Orientation.signs 8 0x9052504292a190814081a94142a021a09180a9204298)) = box17503_9_gram1060_run24 := by decide +kernel

private def box17503_9_gram1060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1060_run24.bind (run row17503Orientation.signs 3 0x9052504292a1))).map Grid.toRows)
private def box17503_9_gram1060_run32 : Option (Grid 11) := box17503_9_gram1060_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1060_run32_eq : (box17503_9_gram1060_run24.bind (run row17503Orientation.signs 3 0x9052504292a1)) = box17503_9_gram1060_run32 := by decide +kernel

private theorem box17503_9_gram1060_run : box17503_9_gram1059_left.bind (run row17503Orientation.signs 35 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a98193814381908182a021a053a851a850a891849084954384a1a3814381a08140818031) = box17503_9_gram1060_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a98193814381908182a021a053a851a850a891849084954384a1a3814381a08140818031 box17503_9_gram1060_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a98193814381908182a021a053a851a850a89184 box17503_9_gram1060_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a9819381 box17503_9_gram1060_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9052504292a190814081a94142a021a09180a9204298 box17503_9_gram1060_run24_eq (box17503_9_gram1060_run32_eq))))

def box17503_9_gram1060 : Tree 11 := .close 35 0x9052504292a190814081a94142a021a09180a9204298a28592859543905254a192a1a98193814381908182a021a053a851a850a891849084954384a1a3814381a08140818031
private theorem box17503_9_gram1060_checked : box17503_9_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1059_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1060_run (by decide +kernel)

private def box17503_9_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1059_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a943954393814381408182a021a050a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram1061_run0 : Option (Grid 11) := box17503_9_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1061_run0_eq : (box17503_9_gram1059_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a943954393814381408182a021a050a884a1a981a381a0818031)) = box17503_9_gram1061_run0 := by decide +kernel

private def box17503_9_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1061_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a9439543938143814081))).map Grid.toRows)
private def box17503_9_gram1061_run8 : Option (Grid 11) := box17503_9_gram1061_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1061_run8_eq : (box17503_9_gram1061_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a9439543938143814081)) = box17503_9_gram1061_run8 := by decide +kernel

private def box17503_9_gram1061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1061_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_9_gram1061_run16 : Option (Grid 11) := box17503_9_gram1061_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1061_run16_eq : (box17503_9_gram1061_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_9_gram1061_run16 := by decide +kernel

private theorem box17503_9_gram1061_run : box17503_9_gram1059_right.bind (run row17503Orientation.signs 18 0x809490a2905292a1a285a943954393814381408182a021a050a884a1a981a381a0818031) = box17503_9_gram1061_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1a285a943954393814381408182a021a050a884a1a981a381a0818031 box17503_9_gram1061_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1a285a9439543938143814081 box17503_9_gram1061_run8_eq (box17503_9_gram1061_run16_eq))

def box17503_9_gram1061 : Tree 11 := .close 18 0x809490a2905292a1a285a943954393814381408182a021a050a884a1a981a381a0818031
private theorem box17503_9_gram1061_checked : box17503_9_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1059_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1061_run (by decide +kernel)

def box17503_9_gram1059 : Tree 11 := .split 14 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081 1 8 (137542440410966) box17503_9_gram1060 box17503_9_gram1061
private theorem box17503_9_gram1059_checked : box17503_9_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1058_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1059_run box17503_9_gram1059_left_eq box17503_9_gram1059_right_eq box17503_9_gram1060_checked box17503_9_gram1061_checked

private def box17503_9_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1058_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081))).map Grid.toRows)
private def box17503_9_gram1062_run0 : Option (Grid 11) := box17503_9_gram1062_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1062_run0_eq : (box17503_9_gram1058_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081)) = box17503_9_gram1062_run0 := by decide +kernel

private def box17503_9_gram1062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1062_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859041))).map Grid.toRows)
private def box17503_9_gram1062_run8 : Option (Grid 11) := box17503_9_gram1062_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1062_run8_eq : (box17503_9_gram1062_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859041)) = box17503_9_gram1062_run8 := by decide +kernel

private theorem box17503_9_gram1062_run : box17503_9_gram1058_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081) = box17503_9_gram1062_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081 box17503_9_gram1062_run0_eq (box17503_9_gram1062_run8_eq)

private def box17503_9_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1062_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1062_left : Option (Grid 11) := box17503_9_gram1062_leftRows.map Grid.ofRows
private theorem box17503_9_gram1062_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1062_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1062_left := by decide +kernel

private def box17503_9_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1062_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1062_right : Option (Grid 11) := box17503_9_gram1062_rightRows.map Grid.ofRows
private theorem box17503_9_gram1062_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1062_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1062_right := by decide +kernel

private def box17503_9_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1062_left.bind (run row17503Orientation.signs 8 0x4098905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1063_run0 : Option (Grid 11) := box17503_9_gram1063_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1063_run0_eq : (box17503_9_gram1062_left.bind (run row17503Orientation.signs 8 0x4098905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_9_gram1063_run0 := by decide +kernel

private def box17503_9_gram1063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1063_run0.bind (run row17503Orientation.signs 6 0x4098905292a1a981408121a0))).map Grid.toRows)
private def box17503_9_gram1063_run8 : Option (Grid 11) := box17503_9_gram1063_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1063_run8_eq : (box17503_9_gram1063_run0.bind (run row17503Orientation.signs 6 0x4098905292a1a981408121a0)) = box17503_9_gram1063_run8 := by decide +kernel

private theorem box17503_9_gram1063_run : box17503_9_gram1062_left.bind (run row17503Orientation.signs 14 0x4098905292a1a981408121a050a89184954384a193814381a0818031) = box17503_9_gram1063_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x4098905292a1a981408121a050a89184954384a193814381a0818031 box17503_9_gram1063_run0_eq (box17503_9_gram1063_run8_eq)

def box17503_9_gram1063 : Tree 11 := .close 14 0x4098905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_9_gram1063_checked : box17503_9_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1062_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1063_run (by decide +kernel)

private def box17503_9_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1062_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1064_run0 : Option (Grid 11) := box17503_9_gram1064_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1064_run0_eq : (box17503_9_gram1062_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031)) = box17503_9_gram1064_run0 := by decide +kernel

private def box17503_9_gram1064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1064_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a92091a2905292a1a981908121a091a850a8))).map Grid.toRows)
private def box17503_9_gram1064_run8 : Option (Grid 11) := box17503_9_gram1064_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1064_run8_eq : (box17503_9_gram1064_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a92091a2905292a1a981908121a091a850a8)) = box17503_9_gram1064_run8 := by decide +kernel

private def box17503_9_gram1064_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1064_run8.bind (run row17503Orientation.signs 7 0xa092905292a19081a9419180a920))).map Grid.toRows)
private def box17503_9_gram1064_run16 : Option (Grid 11) := box17503_9_gram1064_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1064_run16_eq : (box17503_9_gram1064_run8.bind (run row17503Orientation.signs 7 0xa092905292a19081a9419180a920)) = box17503_9_gram1064_run16 := by decide +kernel

private theorem box17503_9_gram1064_run : box17503_9_gram1062_right.bind (run row17503Orientation.signs 23 0xa092905292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031) = box17503_9_gram1064_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa092905292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031 box17503_9_gram1064_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa092905292a19081a9419180a92091a2905292a1a981908121a091a850a8 box17503_9_gram1064_run8_eq (box17503_9_gram1064_run16_eq))

def box17503_9_gram1064 : Tree 11 := .close 23 0xa092905292a19081a9419180a92091a2905292a1a981908121a091a850a891849084954384a193814381a0818031
private theorem box17503_9_gram1064_checked : box17503_9_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1062_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1064_run (by decide +kernel)

def box17503_9_gram1062 : Tree 11 := .split 14 0xa28582a0a28582a0a285904182a054a14081a25153a851a884a1a081 1 8 (137542440410966) box17503_9_gram1063 box17503_9_gram1064
private theorem box17503_9_gram1062_checked : box17503_9_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1058_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1062_run box17503_9_gram1062_left_eq box17503_9_gram1062_right_eq box17503_9_gram1063_checked box17503_9_gram1064_checked

def box17503_9_gram1058 : Tree 11 := .split 3 0xa03191a4a381 8 10 (-85348871611687) box17503_9_gram1059 box17503_9_gram1062
private theorem box17503_9_gram1058_checked : box17503_9_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1050_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1058_run box17503_9_gram1058_left_eq box17503_9_gram1058_right_eq box17503_9_gram1059_checked box17503_9_gram1062_checked

def box17503_9_gram1050 : Tree 11 := .split 1 0x8031 1 10 (135645544046627) box17503_9_gram1051 box17503_9_gram1058
private theorem box17503_9_gram1050_checked : box17503_9_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1042_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1050_run box17503_9_gram1050_left_eq box17503_9_gram1050_right_eq box17503_9_gram1051_checked box17503_9_gram1058_checked

def box17503_9_gram1042 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1043 box17503_9_gram1050
private theorem box17503_9_gram1042_checked : box17503_9_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1041_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1042_run box17503_9_gram1042_left_eq box17503_9_gram1042_right_eq box17503_9_gram1043_checked box17503_9_gram1050_checked

private theorem box17503_9_gram1065_run : box17503_9_gram1041_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1041_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1041_right

private def box17503_9_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1041_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1065_left : Option (Grid 11) := box17503_9_gram1065_leftRows.map Grid.ofRows
private theorem box17503_9_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1041_right 0 0 1 8 (125347651575098) false = box17503_9_gram1065_left := by decide +kernel

private def box17503_9_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1041_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1065_right : Option (Grid 11) := box17503_9_gram1065_rightRows.map Grid.ofRows
private theorem box17503_9_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1041_right 0 0 1 8 (125347651575098) true = box17503_9_gram1065_right := by decide +kernel

private def box17503_9_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1065_left.bind (run row17503Orientation.signs 8 0x51a851834081904153a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1066_run0 : Option (Grid 11) := box17503_9_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1066_run0_eq : (box17503_9_gram1065_left.bind (run row17503Orientation.signs 8 0x51a851834081904153a8918484a140a1a381a0818031)) = box17503_9_gram1066_run0 := by decide +kernel

private def box17503_9_gram1066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1066_run0.bind (run row17503Orientation.signs 3 0x51a851834081))).map Grid.toRows)
private def box17503_9_gram1066_run8 : Option (Grid 11) := box17503_9_gram1066_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1066_run8_eq : (box17503_9_gram1066_run0.bind (run row17503Orientation.signs 3 0x51a851834081)) = box17503_9_gram1066_run8 := by decide +kernel

private theorem box17503_9_gram1066_run : box17503_9_gram1065_left.bind (run row17503Orientation.signs 11 0x51a851834081904153a8918484a140a1a381a0818031) = box17503_9_gram1066_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a851834081904153a8918484a140a1a381a0818031 box17503_9_gram1066_run0_eq (box17503_9_gram1066_run8_eq)

private def box17503_9_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1066_run8 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1066_left : Option (Grid 11) := box17503_9_gram1066_leftRows.map Grid.ofRows
private theorem box17503_9_gram1066_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1066_run8 0 0 1 10 (135645544046627) false = box17503_9_gram1066_left := by decide +kernel

private def box17503_9_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1066_run8 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1066_right : Option (Grid 11) := box17503_9_gram1066_rightRows.map Grid.ofRows
private theorem box17503_9_gram1066_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1066_run8 0 0 1 10 (135645544046627) true = box17503_9_gram1066_right := by decide +kernel

private def box17503_9_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1066_left.bind (run row17503Orientation.signs 8 0x4098809490524081923121a09580324043104298a28592859084938184a082a042a09580a285918490844381408184a082a050a8a081a251))).map Grid.toRows)
private def box17503_9_gram1067_run0 : Option (Grid 11) := box17503_9_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1067_run0_eq : (box17503_9_gram1066_left.bind (run row17503Orientation.signs 8 0x4098809490524081923121a09580324043104298a28592859084938184a082a042a09580a285918490844381408184a082a050a8a081a251)) = box17503_9_gram1067_run0 := by decide +kernel

private def box17503_9_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1067_run0.bind (run row17503Orientation.signs 8 0x4098809490524081923121a09580324043104298a28592859084938184a082a042a09580a2859184))).map Grid.toRows)
private def box17503_9_gram1067_run8 : Option (Grid 11) := box17503_9_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1067_run8_eq : (box17503_9_gram1067_run0.bind (run row17503Orientation.signs 8 0x4098809490524081923121a09580324043104298a28592859084938184a082a042a09580a2859184)) = box17503_9_gram1067_run8 := by decide +kernel

private def box17503_9_gram1067_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1067_run8.bind (run row17503Orientation.signs 8 0x4098809490524081923121a09580324043104298a2859285))).map Grid.toRows)
private def box17503_9_gram1067_run16 : Option (Grid 11) := box17503_9_gram1067_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1067_run16_eq : (box17503_9_gram1067_run8.bind (run row17503Orientation.signs 8 0x4098809490524081923121a09580324043104298a2859285)) = box17503_9_gram1067_run16 := by decide +kernel

private def box17503_9_gram1067_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1067_run16.bind (run row17503Orientation.signs 4 0x4098809490524081))).map Grid.toRows)
private def box17503_9_gram1067_run24 : Option (Grid 11) := box17503_9_gram1067_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1067_run24_eq : (box17503_9_gram1067_run16.bind (run row17503Orientation.signs 4 0x4098809490524081)) = box17503_9_gram1067_run24 := by decide +kernel

private theorem box17503_9_gram1067_run : box17503_9_gram1066_left.bind (run row17503Orientation.signs 28 0x4098809490524081923121a09580324043104298a28592859084938184a082a042a09580a285918490844381408184a082a050a8a081a251) = box17503_9_gram1067_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4098809490524081923121a09580324043104298a28592859084938184a082a042a09580a285918490844381408184a082a050a8a081a251 box17503_9_gram1067_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4098809490524081923121a09580324043104298a28592859084938184a082a042a09580a2859184 box17503_9_gram1067_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490524081923121a09580324043104298a2859285 box17503_9_gram1067_run16_eq (box17503_9_gram1067_run24_eq)))

def box17503_9_gram1067 : Tree 11 := .close 28 0x4098809490524081923121a09580324043104298a28592859084938184a082a042a09580a285918490844381408184a082a050a8a081a251
private theorem box17503_9_gram1067_checked : box17503_9_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1066_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1067_run (by decide +kernel)

private def box17503_9_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1066_right.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a28592859184938143819081408184a082a042a09580a28591849084408184a082a050a8a251a041))).map Grid.toRows)
private def box17503_9_gram1068_run0 : Option (Grid 11) := box17503_9_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1068_run0_eq : (box17503_9_gram1066_right.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a28592859184938143819081408184a082a042a09580a28591849084408184a082a050a8a251a041)) = box17503_9_gram1068_run0 := by decide +kernel

private def box17503_9_gram1068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1068_run0.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a28592859184938143819081408184a082a042a09580a285))).map Grid.toRows)
private def box17503_9_gram1068_run8 : Option (Grid 11) := box17503_9_gram1068_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1068_run8_eq : (box17503_9_gram1068_run0.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a28592859184938143819081408184a082a042a09580a285)) = box17503_9_gram1068_run8 := by decide +kernel

private def box17503_9_gram1068_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1068_run8.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a285928591849381))).map Grid.toRows)
private def box17503_9_gram1068_run16 : Option (Grid 11) := box17503_9_gram1068_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1068_run16_eq : (box17503_9_gram1068_run8.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a285928591849381)) = box17503_9_gram1068_run16 := by decide +kernel

private def box17503_9_gram1068_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1068_run16.bind (run row17503Orientation.signs 4 0x80949052923121a0))).map Grid.toRows)
private def box17503_9_gram1068_run24 : Option (Grid 11) := box17503_9_gram1068_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1068_run24_eq : (box17503_9_gram1068_run16.bind (run row17503Orientation.signs 4 0x80949052923121a0)) = box17503_9_gram1068_run24 := by decide +kernel

private theorem box17503_9_gram1068_run : box17503_9_gram1066_right.bind (run row17503Orientation.signs 28 0x80949052923121a09580324043104298a28592859184938143819081408184a082a042a09580a28591849084408184a082a050a8a251a041) = box17503_9_gram1068_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x80949052923121a09580324043104298a28592859184938143819081408184a082a042a09580a28591849084408184a082a050a8a251a041 box17503_9_gram1068_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x80949052923121a09580324043104298a28592859184938143819081408184a082a042a09580a285 box17503_9_gram1068_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x80949052923121a09580324043104298a285928591849381 box17503_9_gram1068_run16_eq (box17503_9_gram1068_run24_eq)))

def box17503_9_gram1068 : Tree 11 := .close 28 0x80949052923121a09580324043104298a28592859184938143819081408184a082a042a09580a28591849084408184a082a050a8a251a041
private theorem box17503_9_gram1068_checked : box17503_9_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1066_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1068_run (by decide +kernel)

def box17503_9_gram1066 : Tree 11 := .split 11 0x51a851834081904153a8918484a140a1a381a0818031 1 10 (135645544046627) box17503_9_gram1067 box17503_9_gram1068
private theorem box17503_9_gram1066_checked : box17503_9_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1065_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1066_run box17503_9_gram1066_left_eq box17503_9_gram1066_right_eq box17503_9_gram1067_checked box17503_9_gram1068_checked

private def box17503_9_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1065_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_9_gram1069_run0 : Option (Grid 11) := box17503_9_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1069_run0_eq : (box17503_9_gram1065_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_9_gram1069_run0 := by decide +kernel

private theorem box17503_9_gram1069_run : box17503_9_gram1065_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_9_gram1069_run0 :=
  box17503_9_gram1069_run0_eq

private def box17503_9_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1069_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1069_left : Option (Grid 11) := box17503_9_gram1069_leftRows.map Grid.ofRows
private theorem box17503_9_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1069_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1069_left := by decide +kernel

private def box17503_9_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1069_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1069_right : Option (Grid 11) := box17503_9_gram1069_rightRows.map Grid.ofRows
private theorem box17503_9_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1069_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1069_right := by decide +kernel

private def box17503_9_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1069_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285a981425182a0918454a1a25184a051a884a140a1a081))).map Grid.toRows)
private def box17503_9_gram1070_run0 : Option (Grid 11) := box17503_9_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1070_run0_eq : (box17503_9_gram1069_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285a981425182a0918454a1a25184a051a884a140a1a081)) = box17503_9_gram1070_run0 := by decide +kernel

private def box17503_9_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1070_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285a981425182a0))).map Grid.toRows)
private def box17503_9_gram1070_run8 : Option (Grid 11) := box17503_9_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1070_run8_eq : (box17503_9_gram1070_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285a981425182a0)) = box17503_9_gram1070_run8 := by decide +kernel

private def box17503_9_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1070_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1070_run16 : Option (Grid 11) := box17503_9_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1070_run16_eq : (box17503_9_gram1070_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_9_gram1070_run16 := by decide +kernel

private theorem box17503_9_gram1070_run : box17503_9_gram1069_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a285a981425182a0918454a1a25184a051a884a140a1a081) = box17503_9_gram1070_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a285a981425182a0918454a1a25184a051a884a140a1a081 box17503_9_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a285a981425182a0 box17503_9_gram1070_run8_eq (box17503_9_gram1070_run16_eq))

private def box17503_9_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1070_run16 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1070_left : Option (Grid 11) := box17503_9_gram1070_leftRows.map Grid.ofRows
private theorem box17503_9_gram1070_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1070_run16 0 0 8 10 (-60200535394216) false = box17503_9_gram1070_left := by decide +kernel

private def box17503_9_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1070_run16 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1070_right : Option (Grid 11) := box17503_9_gram1070_rightRows.map Grid.ofRows
private theorem box17503_9_gram1070_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1070_run16 0 0 8 10 (-60200535394216) true = box17503_9_gram1070_right := by decide +kernel

private def box17503_9_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1070_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a175a84298a28587a3a32184a082a021a051a8a28592a1a381408184a021a03280))).map Grid.toRows)
private def box17503_9_gram1071_run0 : Option (Grid 11) := box17503_9_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1071_run0_eq : (box17503_9_gram1070_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a175a84298a28587a3a32184a082a021a051a8a28592a1a381408184a021a03280)) = box17503_9_gram1071_run0 := by decide +kernel

private def box17503_9_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1071_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a175a84298a28587a3a32184a082a021a0))).map Grid.toRows)
private def box17503_9_gram1071_run8 : Option (Grid 11) := box17503_9_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1071_run8_eq : (box17503_9_gram1071_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a175a84298a28587a3a32184a082a021a0)) = box17503_9_gram1071_run8 := by decide +kernel

private def box17503_9_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1071_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a1))).map Grid.toRows)
private def box17503_9_gram1071_run16 : Option (Grid 11) := box17503_9_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1071_run16_eq : (box17503_9_gram1071_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a1)) = box17503_9_gram1071_run16 := by decide +kernel

private def box17503_9_gram1071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1071_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28597a482949243a93274a172a142a19381))).map Grid.toRows)
private def box17503_9_gram1071_run24 : Option (Grid 11) := box17503_9_gram1071_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1071_run24_eq : (box17503_9_gram1071_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28597a482949243a93274a172a142a19381)) = box17503_9_gram1071_run24 := by decide +kernel

private def box17503_9_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1071_run24.bind (run row17503Orientation.signs 4 0x21a772969276a285))).map Grid.toRows)
private def box17503_9_gram1071_run32 : Option (Grid 11) := box17503_9_gram1071_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1071_run32_eq : (box17503_9_gram1071_run24.bind (run row17503Orientation.signs 4 0x21a772969276a285)) = box17503_9_gram1071_run32 := by decide +kernel

private theorem box17503_9_gram1071_run : box17503_9_gram1070_left.bind (run row17503Orientation.signs 36 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a175a84298a28587a3a32184a082a021a051a8a28592a1a381408184a021a03280) = box17503_9_gram1071_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a175a84298a28587a3a32184a082a021a051a8a28592a1a381408184a021a03280 box17503_9_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a175a84298a28587a3a32184a082a021a0 box17503_9_gram1071_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a1 box17503_9_gram1071_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a772969276a28597a482949243a93274a172a142a19381 box17503_9_gram1071_run24_eq (box17503_9_gram1071_run32_eq))))

def box17503_9_gram1071 : Tree 11 := .close 36 0x21a772969276a28597a482949243a93274a172a142a1938143817451a32121a0321021a4918475a175a84298a28587a3a32184a082a021a051a8a28592a1a381408184a021a03280
private theorem box17503_9_gram1071_checked : box17503_9_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1070_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1071_run (by decide +kernel)

private def box17503_9_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1070_right.bind (run row17503Orientation.signs 8 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582865287a192a1a98182a051a84298a285918487a384a192a1a381a08182a021a0))).map Grid.toRows)
private def box17503_9_gram1072_run0 : Option (Grid 11) := box17503_9_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1072_run0_eq : (box17503_9_gram1070_right.bind (run row17503Orientation.signs 8 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582865287a192a1a98182a051a84298a285918487a384a192a1a381a08182a021a0)) = box17503_9_gram1072_run0 := by decide +kernel

private def box17503_9_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1072_run0.bind (run row17503Orientation.signs 8 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582865287a192a1a98182a051a84298a285))).map Grid.toRows)
private def box17503_9_gram1072_run8 : Option (Grid 11) := box17503_9_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1072_run8_eq : (box17503_9_gram1072_run0.bind (run row17503Orientation.signs 8 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582865287a192a1a98182a051a84298a285)) = box17503_9_gram1072_run8 := by decide +kernel

private def box17503_9_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1072_run8.bind (run row17503Orientation.signs 8 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582))).map Grid.toRows)
private def box17503_9_gram1072_run16 : Option (Grid 11) := box17503_9_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1072_run16_eq : (box17503_9_gram1072_run8.bind (run row17503Orientation.signs 8 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582)) = box17503_9_gram1072_run16 := by decide +kernel

private def box17503_9_gram1072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1072_run16.bind (run row17503Orientation.signs 8 0x917697a491a49762615274a192a172a17481))).map Grid.toRows)
private def box17503_9_gram1072_run24 : Option (Grid 11) := box17503_9_gram1072_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1072_run24_eq : (box17503_9_gram1072_run16.bind (run row17503Orientation.signs 8 0x917697a491a49762615274a192a172a17481)) = box17503_9_gram1072_run24 := by decide +kernel

private def box17503_9_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1072_run24.bind (run row17503Orientation.signs 1 0x9176))).map Grid.toRows)
private def box17503_9_gram1072_run32 : Option (Grid 11) := box17503_9_gram1072_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1072_run32_eq : (box17503_9_gram1072_run24.bind (run row17503Orientation.signs 1 0x9176)) = box17503_9_gram1072_run32 := by decide +kernel

private theorem box17503_9_gram1072_run : box17503_9_gram1070_right.bind (run row17503Orientation.signs 33 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582865287a192a1a98182a051a84298a285918487a384a192a1a381a08182a021a0) = box17503_9_gram1072_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582865287a192a1a98182a051a84298a285918487a384a192a1a381a08182a021a0 box17503_9_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582865287a192a1a98182a051a84298a285 box17503_9_gram1072_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582 box17503_9_gram1072_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x917697a491a49762615274a192a172a17481 box17503_9_gram1072_run24_eq (box17503_9_gram1072_run32_eq))))

def box17503_9_gram1072 : Tree 11 := .close 33 0x917697a491a49762615274a192a172a17481a92121a06198a28591a421a4a9826582865287a192a1a98182a051a84298a285918487a384a192a1a381a08182a021a0
private theorem box17503_9_gram1072_checked : box17503_9_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1070_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1072_run (by decide +kernel)

def box17503_9_gram1070 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a285a981425182a0918454a1a25184a051a884a140a1a081 8 10 (-60200535394216) box17503_9_gram1071 box17503_9_gram1072
private theorem box17503_9_gram1070_checked : box17503_9_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1069_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1070_run box17503_9_gram1070_left_eq box17503_9_gram1070_right_eq box17503_9_gram1071_checked box17503_9_gram1072_checked

private def box17503_9_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1069_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a25151a851a4a041))).map Grid.toRows)
private def box17503_9_gram1073_run0 : Option (Grid 11) := box17503_9_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1073_run0_eq : (box17503_9_gram1069_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a25151a851a4a041)) = box17503_9_gram1073_run0 := by decide +kernel

private def box17503_9_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1073_run0.bind (run row17503Orientation.signs 5 0x82a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1073_run8 : Option (Grid 11) := box17503_9_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1073_run8_eq : (box17503_9_gram1073_run0.bind (run row17503Orientation.signs 5 0x82a0a28582a0a28582a0)) = box17503_9_gram1073_run8 := by decide +kernel

private theorem box17503_9_gram1073_run : box17503_9_gram1069_right.bind (run row17503Orientation.signs 13 0x82a0a28582a0a28582a0a28582a0a28582a0a25151a851a4a041) = box17503_9_gram1073_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0a28582a0a28582a0a28582a0a28582a0a25151a851a4a041 box17503_9_gram1073_run0_eq (box17503_9_gram1073_run8_eq)

private def box17503_9_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1073_run8 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1073_left : Option (Grid 11) := box17503_9_gram1073_leftRows.map Grid.ofRows
private theorem box17503_9_gram1073_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1073_run8 0 0 8 10 (-60200535394216) false = box17503_9_gram1073_left := by decide +kernel

private def box17503_9_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1073_run8 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1073_right : Option (Grid 11) := box17503_9_gram1073_rightRows.map Grid.ofRows
private theorem box17503_9_gram1073_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1073_run8 0 0 8 10 (-60200535394216) true = box17503_9_gram1073_right := by decide +kernel

private def box17503_9_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1073_left.bind (run row17503Orientation.signs 8 0x904154a1408153a851a8a285918484a1))).map Grid.toRows)
private def box17503_9_gram1074_run0 : Option (Grid 11) := box17503_9_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1074_run0_eq : (box17503_9_gram1073_left.bind (run row17503Orientation.signs 8 0x904154a1408153a851a8a285918484a1)) = box17503_9_gram1074_run0 := by decide +kernel

private theorem box17503_9_gram1074_run : box17503_9_gram1073_left.bind (run row17503Orientation.signs 8 0x904154a1408153a851a8a285918484a1) = box17503_9_gram1074_run0 :=
  box17503_9_gram1074_run0_eq

private def box17503_9_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1074_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1074_left : Option (Grid 11) := box17503_9_gram1074_leftRows.map Grid.ofRows
private theorem box17503_9_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1074_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1074_left := by decide +kernel

private def box17503_9_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1074_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1074_right : Option (Grid 11) := box17503_9_gram1074_rightRows.map Grid.ofRows
private theorem box17503_9_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1074_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1074_right := by decide +kernel

private def box17503_9_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1074_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1075_run0 : Option (Grid 11) := box17503_9_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1075_run0_eq : (box17503_9_gram1074_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_9_gram1075_run0 := by decide +kernel

private def box17503_9_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1075_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0))).map Grid.toRows)
private def box17503_9_gram1075_run8 : Option (Grid 11) := box17503_9_gram1075_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1075_run8_eq : (box17503_9_gram1075_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0)) = box17503_9_gram1075_run8 := by decide +kernel

private theorem box17503_9_gram1075_run : box17503_9_gram1074_left.bind (run row17503Orientation.signs 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031) = box17503_9_gram1075_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a981408121a050a89184954384a193814381a0818031 box17503_9_gram1075_run0_eq (box17503_9_gram1075_run8_eq)

def box17503_9_gram1075 : Tree 11 := .close 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_9_gram1075_checked : box17503_9_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1074_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1075_run (by decide +kernel)

private def box17503_9_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1074_right.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1076_run0 : Option (Grid 11) := box17503_9_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1076_run0_eq : (box17503_9_gram1074_right.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408121a050a89184954384a193814381a0818031)) = box17503_9_gram1076_run0 := by decide +kernel

private def box17503_9_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1076_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408121a0))).map Grid.toRows)
private def box17503_9_gram1076_run8 : Option (Grid 11) := box17503_9_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1076_run8_eq : (box17503_9_gram1076_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a9814381408121a0)) = box17503_9_gram1076_run8 := by decide +kernel

private theorem box17503_9_gram1076_run : box17503_9_gram1074_right.bind (run row17503Orientation.signs 16 0x43104098905292a1a9814381408121a050a89184954384a193814381a0818031) = box17503_9_gram1076_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x43104098905292a1a9814381408121a050a89184954384a193814381a0818031 box17503_9_gram1076_run0_eq (box17503_9_gram1076_run8_eq)

def box17503_9_gram1076 : Tree 11 := .close 16 0x43104098905292a1a9814381408121a050a89184954384a193814381a0818031
private theorem box17503_9_gram1076_checked : box17503_9_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1074_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1076_run (by decide +kernel)

def box17503_9_gram1074 : Tree 11 := .split 8 0x904154a1408153a851a8a285918484a1 1 8 (137542440410966) box17503_9_gram1075 box17503_9_gram1076
private theorem box17503_9_gram1074_checked : box17503_9_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1073_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1074_run box17503_9_gram1074_left_eq box17503_9_gram1074_right_eq box17503_9_gram1075_checked box17503_9_gram1076_checked

private def box17503_9_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1073_right.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a285918454a192a1a9814381904184a082a021a051a850a8a285918484a140a1a08182a0))).map Grid.toRows)
private def box17503_9_gram1077_run0 : Option (Grid 11) := box17503_9_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run0_eq : (box17503_9_gram1073_right.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a285918454a192a1a9814381904184a082a021a051a850a8a285918484a140a1a08182a0)) = box17503_9_gram1077_run0 := by decide +kernel

private def box17503_9_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_run0.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a285918454a192a1a9814381904184a082a021a0))).map Grid.toRows)
private def box17503_9_gram1077_run8 : Option (Grid 11) := box17503_9_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run8_eq : (box17503_9_gram1077_run0.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a285918454a192a1a9814381904184a082a021a0)) = box17503_9_gram1077_run8 := by decide +kernel

private def box17503_9_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_run8.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a2859184))).map Grid.toRows)
private def box17503_9_gram1077_run16 : Option (Grid 11) := box17503_9_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run16_eq : (box17503_9_gram1077_run8.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a2859184)) = box17503_9_gram1077_run16 := by decide +kernel

private def box17503_9_gram1077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_run16.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321))).map Grid.toRows)
private def box17503_9_gram1077_run24 : Option (Grid 11) := box17503_9_gram1077_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run24_eq : (box17503_9_gram1077_run16.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321)) = box17503_9_gram1077_run24 := by decide +kernel

private def box17503_9_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_run24.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a982))).map Grid.toRows)
private def box17503_9_gram1077_run32 : Option (Grid 11) := box17503_9_gram1077_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run32_eq : (box17503_9_gram1077_run24.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a982)) = box17503_9_gram1077_run32 := by decide +kernel

private def box17503_9_gram1077_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_run32.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a982))).map Grid.toRows)
private def box17503_9_gram1077_run40 : Option (Grid 11) := box17503_9_gram1077_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run40_eq : (box17503_9_gram1077_run32.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a982)) = box17503_9_gram1077_run40 := by decide +kernel

private def box17503_9_gram1077_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_run40.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a4))).map Grid.toRows)
private def box17503_9_gram1077_run48 : Option (Grid 11) := box17503_9_gram1077_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run48_eq : (box17503_9_gram1077_run40.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a4)) = box17503_9_gram1077_run48 := by decide +kernel

private def box17503_9_gram1077_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_run48.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a49052))).map Grid.toRows)
private def box17503_9_gram1077_run56 : Option (Grid 11) := box17503_9_gram1077_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run56_eq : (box17503_9_gram1077_run48.bind (run row17503Orientation.signs 8 0x409891a4905292a190819031a921a98091a49052)) = box17503_9_gram1077_run56 := by decide +kernel

private def box17503_9_gram1077_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_run56.bind (run row17503Orientation.signs 2 0x409891a4))).map Grid.toRows)
private def box17503_9_gram1077_run64 : Option (Grid 11) := box17503_9_gram1077_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1077_run64_eq : (box17503_9_gram1077_run56.bind (run row17503Orientation.signs 2 0x409891a4)) = box17503_9_gram1077_run64 := by decide +kernel

private theorem box17503_9_gram1077_run : box17503_9_gram1073_right.bind (run row17503Orientation.signs 66 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a285918454a192a1a9814381904184a082a021a051a850a8a285918484a140a1a08182a0) = box17503_9_gram1077_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a285918454a192a1a9814381904184a082a021a051a850a8a285918484a140a1a08182a0 box17503_9_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a285918454a192a1a9814381904184a082a021a0 box17503_9_gram1077_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a2859184 box17503_9_gram1077_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321 box17503_9_gram1077_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a982 box17503_9_gram1077_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a982 box17503_9_gram1077_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a4 box17503_9_gram1077_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x409891a4905292a190819031a921a98091a49052 box17503_9_gram1077_run56_eq (box17503_9_gram1077_run64_eq))))))))

private def box17503_9_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1077_run64 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1077_left : Option (Grid 11) := box17503_9_gram1077_leftRows.map Grid.ofRows
private theorem box17503_9_gram1077_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1077_run64 0 0 1 8 (137542440410966) false = box17503_9_gram1077_left := by decide +kernel

private def box17503_9_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1077_run64 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1077_right : Option (Grid 11) := box17503_9_gram1077_rightRows.map Grid.ofRows
private theorem box17503_9_gram1077_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1077_run64 0 0 1 8 (137542440410966) true = box17503_9_gram1077_right := by decide +kernel

private def box17503_9_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_left.bind (run row17503Orientation.signs 1 0x9180))).map Grid.toRows)
private def box17503_9_gram1078_run0 : Option (Grid 11) := box17503_9_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1078_run0_eq : (box17503_9_gram1077_left.bind (run row17503Orientation.signs 1 0x9180)) = box17503_9_gram1078_run0 := by decide +kernel

private theorem box17503_9_gram1078_run : box17503_9_gram1077_left.bind (run row17503Orientation.signs 1 0x9180) = box17503_9_gram1078_run0 :=
  box17503_9_gram1078_run0_eq

def box17503_9_gram1078 : Tree 11 := .close 1 0x9180
private theorem box17503_9_gram1078_checked : box17503_9_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1077_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1078_run (by decide +kernel)

private def box17503_9_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1077_right.bind (run row17503Orientation.signs 4 0xa92121909180a940))).map Grid.toRows)
private def box17503_9_gram1079_run0 : Option (Grid 11) := box17503_9_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1079_run0_eq : (box17503_9_gram1077_right.bind (run row17503Orientation.signs 4 0xa92121909180a940)) = box17503_9_gram1079_run0 := by decide +kernel

private theorem box17503_9_gram1079_run : box17503_9_gram1077_right.bind (run row17503Orientation.signs 4 0xa92121909180a940) = box17503_9_gram1079_run0 :=
  box17503_9_gram1079_run0_eq

def box17503_9_gram1079 : Tree 11 := .close 4 0xa92121909180a940
private theorem box17503_9_gram1079_checked : box17503_9_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1077_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1079_run (by decide +kernel)

def box17503_9_gram1077 : Tree 11 := .split 66 0x409891a4905292a190819031a921a98091a4905292a1a98091a4a982905292a1a98191a49543a982958292a1a981938191a4a98292a1a98191a4a98292a1a98191a4a98292a1a98191a4a98253a8924342a1a321321021a4938142a021a04298a285918454a192a1a9814381904184a082a021a051a850a8a285918484a140a1a08182a0 1 8 (137542440410966) box17503_9_gram1078 box17503_9_gram1079
private theorem box17503_9_gram1077_checked : box17503_9_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1073_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1077_run box17503_9_gram1077_left_eq box17503_9_gram1077_right_eq box17503_9_gram1078_checked box17503_9_gram1079_checked

def box17503_9_gram1073 : Tree 11 := .split 13 0x82a0a28582a0a28582a0a28582a0a28582a0a25151a851a4a041 8 10 (-60200535394216) box17503_9_gram1074 box17503_9_gram1077
private theorem box17503_9_gram1073_checked : box17503_9_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1069_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1073_run box17503_9_gram1073_left_eq box17503_9_gram1073_right_eq box17503_9_gram1074_checked box17503_9_gram1077_checked

def box17503_9_gram1069 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (135645544046627) box17503_9_gram1070 box17503_9_gram1073
private theorem box17503_9_gram1069_checked : box17503_9_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1065_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1069_run box17503_9_gram1069_left_eq box17503_9_gram1069_right_eq box17503_9_gram1070_checked box17503_9_gram1073_checked

def box17503_9_gram1065 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1066 box17503_9_gram1069
private theorem box17503_9_gram1065_checked : box17503_9_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1041_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1065_run box17503_9_gram1065_left_eq box17503_9_gram1065_right_eq box17503_9_gram1066_checked box17503_9_gram1069_checked

def box17503_9_gram1041 : Tree 11 := .split 2 0x51a4a041 8 10 (-72774703502951) box17503_9_gram1042 box17503_9_gram1065
theorem box17503_9_gram1041_checked : box17503_9_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1023_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1041_run box17503_9_gram1041_left_eq box17503_9_gram1041_right_eq box17503_9_gram1042_checked box17503_9_gram1065_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
