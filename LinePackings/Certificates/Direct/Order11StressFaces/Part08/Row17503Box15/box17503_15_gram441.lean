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
private theorem box17503_15_gram441_run : box17503_15_gram440_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram440_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram440_left

private def box17503_15_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram440_left 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram441_left : Option (Grid 11) := box17503_15_gram441_leftRows.map Grid.ofRows
private theorem box17503_15_gram441_left_eq : splitChild? row17503Orientation.signs box17503_15_gram440_left 0 0 8 10 (-139702372770378) false = box17503_15_gram441_left := by decide +kernel

private def box17503_15_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram440_left 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram441_right : Option (Grid 11) := box17503_15_gram441_rightRows.map Grid.ofRows
private theorem box17503_15_gram441_right_eq : splitChild? row17503Orientation.signs box17503_15_gram440_left 0 0 8 10 (-139702372770378) true = box17503_15_gram441_right := by decide +kernel

private def box17503_15_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram441_left.bind (run row17503Orientation.signs 8 0x90a1a04140314381a941904191a8a28587a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram442_run0 : Option (Grid 11) := box17503_15_gram442_run0Rows.map Grid.ofRows
private theorem box17503_15_gram442_run0_eq : (box17503_15_gram441_left.bind (run row17503Orientation.signs 8 0x90a1a04140314381a941904191a8a28587a184a140a1a081)) = box17503_15_gram442_run0 := by decide +kernel

private def box17503_15_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram442_run0.bind (run row17503Orientation.signs 4 0x90a1a04140314381))).map Grid.toRows)
private def box17503_15_gram442_run8 : Option (Grid 11) := box17503_15_gram442_run8Rows.map Grid.ofRows
private theorem box17503_15_gram442_run8_eq : (box17503_15_gram442_run0.bind (run row17503Orientation.signs 4 0x90a1a04140314381)) = box17503_15_gram442_run8 := by decide +kernel

private theorem box17503_15_gram442_run : box17503_15_gram441_left.bind (run row17503Orientation.signs 12 0x90a1a04140314381a941904191a8a28587a184a140a1a081) = box17503_15_gram442_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90a1a04140314381a941904191a8a28587a184a140a1a081 box17503_15_gram442_run0_eq (box17503_15_gram442_run8_eq)

private def box17503_15_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram442_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram442_left : Option (Grid 11) := box17503_15_gram442_leftRows.map Grid.ofRows
private theorem box17503_15_gram442_left_eq : splitChild? row17503Orientation.signs box17503_15_gram442_run8 0 0 1 8 (165292165390749) false = box17503_15_gram442_left := by decide +kernel

private def box17503_15_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram442_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram442_right : Option (Grid 11) := box17503_15_gram442_rightRows.map Grid.ofRows
private theorem box17503_15_gram442_right_eq : splitChild? row17503Orientation.signs box17503_15_gram442_run8 0 0 1 8 (165292165390749) true = box17503_15_gram442_right := by decide +kernel

private def box17503_15_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram442_left.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a032107183a25121a087a575a1a25151a821a0a980512050a8a381a08190818031))).map Grid.toRows)
private def box17503_15_gram443_run0 : Option (Grid 11) := box17503_15_gram443_run0Rows.map Grid.ofRows
private theorem box17503_15_gram443_run0_eq : (box17503_15_gram442_left.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a032107183a25121a087a575a1a25151a821a0a980512050a8a381a08190818031)) = box17503_15_gram443_run0 := by decide +kernel

private def box17503_15_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram443_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a032107183a25121a087a575a1a25151a8))).map Grid.toRows)
private def box17503_15_gram443_run8 : Option (Grid 11) := box17503_15_gram443_run8Rows.map Grid.ofRows
private theorem box17503_15_gram443_run8_eq : (box17503_15_gram443_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a032107183a25121a087a575a1a25151a8)) = box17503_15_gram443_run8 := by decide +kernel

private def box17503_15_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram443_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a0))).map Grid.toRows)
private def box17503_15_gram443_run16 : Option (Grid 11) := box17503_15_gram443_run16Rows.map Grid.ofRows
private theorem box17503_15_gram443_run16_eq : (box17503_15_gram443_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a0)) = box17503_15_gram443_run16 := by decide +kernel

private def box17503_15_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram443_run16.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210))).map Grid.toRows)
private def box17503_15_gram443_run24 : Option (Grid 11) := box17503_15_gram443_run24Rows.map Grid.ofRows
private theorem box17503_15_gram443_run24_eq : (box17503_15_gram443_run16.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210)) = box17503_15_gram443_run24 := by decide +kernel

private def box17503_15_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram443_run24.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285))).map Grid.toRows)
private def box17503_15_gram443_run32 : Option (Grid 11) := box17503_15_gram443_run32Rows.map Grid.ofRows
private theorem box17503_15_gram443_run32_eq : (box17503_15_gram443_run24.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285)) = box17503_15_gram443_run32 := by decide +kernel

private def box17503_15_gram443_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram443_run32.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381))).map Grid.toRows)
private def box17503_15_gram443_run40 : Option (Grid 11) := box17503_15_gram443_run40Rows.map Grid.ofRows
private theorem box17503_15_gram443_run40_eq : (box17503_15_gram443_run32.bind (run row17503Orientation.signs 8 0x321032a921a921a7a39772969276a285976297a192a172a19381)) = box17503_15_gram443_run40 := by decide +kernel

private def box17503_15_gram443_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram443_run40.bind (run row17503Orientation.signs 5 0x321032a921a921a7a397))).map Grid.toRows)
private def box17503_15_gram443_run48 : Option (Grid 11) := box17503_15_gram443_run48Rows.map Grid.ofRows
private theorem box17503_15_gram443_run48_eq : (box17503_15_gram443_run40.bind (run row17503Orientation.signs 5 0x321032a921a921a7a397)) = box17503_15_gram443_run48 := by decide +kernel

private theorem box17503_15_gram443_run : box17503_15_gram442_left.bind (run row17503Orientation.signs 53 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a032107183a25121a087a575a1a25151a821a0a980512050a8a381a08190818031) = box17503_15_gram443_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a032107183a25121a087a575a1a25151a821a0a980512050a8a381a08190818031 box17503_15_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a032107183a25121a087a575a1a25151a8 box17503_15_gram443_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a0 box17503_15_gram443_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210 box17503_15_gram443_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285 box17503_15_gram443_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a921a7a39772969276a285976297a192a172a19381 box17503_15_gram443_run40_eq (box17503_15_gram443_run48_eq))))))

def box17503_15_gram443 : Tree 11 := .close 53 0x321032a921a921a7a39772969276a285976297a192a172a19381a941823121a09180321072969276a285718390a2905292a172a1823121a03210927687a5a28597a175a17251823121a032107183a25121a087a575a1a25151a821a0a980512050a8a381a08190818031
private theorem box17503_15_gram443_checked : box17503_15_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram442_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram443_run (by decide +kernel)

private def box17503_15_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram442_right.bind (run row17503Orientation.signs 8 0x3210a041403121a04381a041403191a8718387a184a14381a08184318031))).map Grid.toRows)
private def box17503_15_gram444_run0 : Option (Grid 11) := box17503_15_gram444_run0Rows.map Grid.ofRows
private theorem box17503_15_gram444_run0_eq : (box17503_15_gram442_right.bind (run row17503Orientation.signs 8 0x3210a041403121a04381a041403191a8718387a184a14381a08184318031)) = box17503_15_gram444_run0 := by decide +kernel

private def box17503_15_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram444_run0.bind (run row17503Orientation.signs 7 0x3210a041403121a04381a0414031))).map Grid.toRows)
private def box17503_15_gram444_run8 : Option (Grid 11) := box17503_15_gram444_run8Rows.map Grid.ofRows
private theorem box17503_15_gram444_run8_eq : (box17503_15_gram444_run0.bind (run row17503Orientation.signs 7 0x3210a041403121a04381a0414031)) = box17503_15_gram444_run8 := by decide +kernel

private theorem box17503_15_gram444_run : box17503_15_gram442_right.bind (run row17503Orientation.signs 15 0x3210a041403121a04381a041403191a8718387a184a14381a08184318031) = box17503_15_gram444_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x3210a041403121a04381a041403191a8718387a184a14381a08184318031 box17503_15_gram444_run0_eq (box17503_15_gram444_run8_eq)

private def box17503_15_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram444_run8 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram444_left : Option (Grid 11) := box17503_15_gram444_leftRows.map Grid.ofRows
private theorem box17503_15_gram444_left_eq : splitChild? row17503Orientation.signs box17503_15_gram444_run8 0 0 1 10 (84448490776068) false = box17503_15_gram444_left := by decide +kernel

private def box17503_15_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram444_run8 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram444_right : Option (Grid 11) := box17503_15_gram444_rightRows.map Grid.ofRows
private theorem box17503_15_gram444_right_eq : splitChild? row17503Orientation.signs box17503_15_gram444_run8 0 0 1 10 (84448490776068) true = box17503_15_gram444_right := by decide +kernel

private def box17503_15_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram444_left.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a142a1a27121a0321072969276a28592a172a1823142a021a03210a28597a184a1a941a041823121a0))).map Grid.toRows)
private def box17503_15_gram445_run0 : Option (Grid 11) := box17503_15_gram445_run0Rows.map Grid.ofRows
private theorem box17503_15_gram445_run0_eq : (box17503_15_gram444_left.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a142a1a27121a0321072969276a28592a172a1823142a021a03210a28597a184a1a941a041823121a0)) = box17503_15_gram445_run0 := by decide +kernel

private def box17503_15_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram445_run0.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a142a1a27121a0321072969276a28592a172a1823142a021a0))).map Grid.toRows)
private def box17503_15_gram445_run8 : Option (Grid 11) := box17503_15_gram445_run8Rows.map Grid.ofRows
private theorem box17503_15_gram445_run8_eq : (box17503_15_gram445_run0.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a142a1a27121a0321072969276a28592a172a1823142a021a0)) = box17503_15_gram445_run8 := by decide +kernel

private def box17503_15_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram445_run8.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a142a1a27121a03210))).map Grid.toRows)
private def box17503_15_gram445_run16 : Option (Grid 11) := box17503_15_gram445_run16Rows.map Grid.ofRows
private theorem box17503_15_gram445_run16_eq : (box17503_15_gram445_run8.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a142a1a27121a03210)) = box17503_15_gram445_run16 := by decide +kernel

private def box17503_15_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram445_run16.bind (run row17503Orientation.signs 4 0xa29772969276a285))).map Grid.toRows)
private def box17503_15_gram445_run24 : Option (Grid 11) := box17503_15_gram445_run24Rows.map Grid.ofRows
private theorem box17503_15_gram445_run24_eq : (box17503_15_gram445_run16.bind (run row17503Orientation.signs 4 0xa29772969276a285)) = box17503_15_gram445_run24 := by decide +kernel

private theorem box17503_15_gram445_run : box17503_15_gram444_left.bind (run row17503Orientation.signs 28 0xa29772969276a2858243976292a172a142a1a27121a0321072969276a28592a172a1823142a021a03210a28597a184a1a941a041823121a0) = box17503_15_gram445_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa29772969276a2858243976292a172a142a1a27121a0321072969276a28592a172a1823142a021a03210a28597a184a1a941a041823121a0 box17503_15_gram445_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa29772969276a2858243976292a172a142a1a27121a0321072969276a28592a172a1823142a021a0 box17503_15_gram445_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa29772969276a2858243976292a172a142a1a27121a03210 box17503_15_gram445_run16_eq (box17503_15_gram445_run24_eq)))

def box17503_15_gram445 : Tree 11 := .close 28 0xa29772969276a2858243976292a172a142a1a27121a0321072969276a28592a172a1823142a021a03210a28597a184a1a941a041823121a0
private theorem box17503_15_gram445_checked : box17503_15_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram444_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram445_run (by decide +kernel)

private def box17503_15_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram444_right.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a1a941823142a021a091a8718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram446_run0 : Option (Grid 11) := box17503_15_gram446_run0Rows.map Grid.ofRows
private theorem box17503_15_gram446_run0_eq : (box17503_15_gram444_right.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a1a941823142a021a091a8718387a184a1a081)) = box17503_15_gram446_run0 := by decide +kernel

private def box17503_15_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram446_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a1a941))).map Grid.toRows)
private def box17503_15_gram446_run8 : Option (Grid 11) := box17503_15_gram446_run8Rows.map Grid.ofRows
private theorem box17503_15_gram446_run8_eq : (box17503_15_gram446_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a1a941)) = box17503_15_gram446_run8 := by decide +kernel

private def box17503_15_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram446_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1))).map Grid.toRows)
private def box17503_15_gram446_run16 : Option (Grid 11) := box17503_15_gram446_run16Rows.map Grid.ofRows
private theorem box17503_15_gram446_run16_eq : (box17503_15_gram446_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1)) = box17503_15_gram446_run16 := by decide +kernel

private theorem box17503_15_gram446_run : box17503_15_gram444_right.bind (run row17503Orientation.signs 24 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a1a941823142a021a091a8718387a184a1a081) = box17503_15_gram446_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a1a941823142a021a091a8718387a184a1a081 box17503_15_gram446_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a1a941 box17503_15_gram446_run8_eq (box17503_15_gram446_run16_eq))

def box17503_15_gram446 : Tree 11 := .close 24 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a1a941823142a021a091a8718387a184a1a081
private theorem box17503_15_gram446_checked : box17503_15_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram444_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram446_run (by decide +kernel)

def box17503_15_gram444 : Tree 11 := .split 15 0x3210a041403121a04381a041403191a8718387a184a14381a08184318031 1 10 (84448490776068) box17503_15_gram445 box17503_15_gram446
private theorem box17503_15_gram444_checked : box17503_15_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram442_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram444_run box17503_15_gram444_left_eq box17503_15_gram444_right_eq box17503_15_gram445_checked box17503_15_gram446_checked

def box17503_15_gram442 : Tree 11 := .split 12 0x90a1a04140314381a941904191a8a28587a184a140a1a081 1 8 (165292165390749) box17503_15_gram443 box17503_15_gram444
private theorem box17503_15_gram442_checked : box17503_15_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram441_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram442_run box17503_15_gram442_left_eq box17503_15_gram442_right_eq box17503_15_gram443_checked box17503_15_gram444_checked

private def box17503_15_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram441_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1))).map Grid.toRows)
private def box17503_15_gram447_run0 : Option (Grid 11) := box17503_15_gram447_run0Rows.map Grid.ofRows
private theorem box17503_15_gram447_run0_eq : (box17503_15_gram441_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1)) = box17503_15_gram447_run0 := by decide +kernel

private theorem box17503_15_gram447_run : box17503_15_gram441_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1) = box17503_15_gram447_run0 :=
  box17503_15_gram447_run0_eq

private def box17503_15_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram447_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram447_left : Option (Grid 11) := box17503_15_gram447_leftRows.map Grid.ofRows
private theorem box17503_15_gram447_left_eq : splitChild? row17503Orientation.signs box17503_15_gram447_run0 0 0 1 8 (165292165390749) false = box17503_15_gram447_left := by decide +kernel

private def box17503_15_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram447_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram447_right : Option (Grid 11) := box17503_15_gram447_rightRows.map Grid.ofRows
private theorem box17503_15_gram447_right_eq : splitChild? row17503Orientation.signs box17503_15_gram447_run0 0 0 1 8 (165292165390749) true = box17503_15_gram447_right := by decide +kernel

private def box17503_15_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram447_left.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a98051a8a285908490a182a0a980512053a850a8918484a190a140a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram448_run0 : Option (Grid 11) := box17503_15_gram448_run0Rows.map Grid.ofRows
private theorem box17503_15_gram448_run0_eq : (box17503_15_gram447_left.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a98051a8a285908490a182a0a980512053a850a8918484a190a140a1a381a0818031)) = box17503_15_gram448_run0 := by decide +kernel

private def box17503_15_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram448_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a98051a8a285908490a182a0a980512053a8))).map Grid.toRows)
private def box17503_15_gram448_run8 : Option (Grid 11) := box17503_15_gram448_run8Rows.map Grid.ofRows
private theorem box17503_15_gram448_run8_eq : (box17503_15_gram448_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a98051a8a285908490a182a0a980512053a8)) = box17503_15_gram448_run8 := by decide +kernel

private def box17503_15_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram448_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a980))).map Grid.toRows)
private def box17503_15_gram448_run16 : Option (Grid 11) := box17503_15_gram448_run16Rows.map Grid.ofRows
private theorem box17503_15_gram448_run16_eq : (box17503_15_gram448_run8.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a980)) = box17503_15_gram448_run16 := by decide +kernel

private def box17503_15_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram448_run16.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a0))).map Grid.toRows)
private def box17503_15_gram448_run24 : Option (Grid 11) := box17503_15_gram448_run24Rows.map Grid.ofRows
private theorem box17503_15_gram448_run24_eq : (box17503_15_gram448_run16.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a0)) = box17503_15_gram448_run24 := by decide +kernel

private def box17503_15_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram448_run24.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a29052))).map Grid.toRows)
private def box17503_15_gram448_run32 : Option (Grid 11) := box17503_15_gram448_run32Rows.map Grid.ofRows
private theorem box17503_15_gram448_run32_eq : (box17503_15_gram448_run24.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a29052)) = box17503_15_gram448_run32 := by decide +kernel

private def box17503_15_gram448_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram448_run32.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a321))).map Grid.toRows)
private def box17503_15_gram448_run40 : Option (Grid 11) := box17503_15_gram448_run40Rows.map Grid.ofRows
private theorem box17503_15_gram448_run40_eq : (box17503_15_gram448_run32.bind (run row17503Orientation.signs 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a321)) = box17503_15_gram448_run40 := by decide +kernel

private def box17503_15_gram448_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram448_run40.bind (run row17503Orientation.signs 8 0x321032a921a921a7a397729692769384))).map Grid.toRows)
private def box17503_15_gram448_run48 : Option (Grid 11) := box17503_15_gram448_run48Rows.map Grid.ofRows
private theorem box17503_15_gram448_run48_eq : (box17503_15_gram448_run40.bind (run row17503Orientation.signs 8 0x321032a921a921a7a397729692769384)) = box17503_15_gram448_run48 := by decide +kernel

private theorem box17503_15_gram448_run : box17503_15_gram447_left.bind (run row17503Orientation.signs 56 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a98051a8a285908490a182a0a980512053a850a8918484a190a140a1a381a0818031) = box17503_15_gram448_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a98051a8a285908490a182a0a980512053a850a8918484a190a140a1a381a0818031 box17503_15_gram448_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a98051a8a285908490a182a0a980512053a8 box17503_15_gram448_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a980 box17503_15_gram448_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a0 box17503_15_gram448_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a29052 box17503_15_gram448_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a321 box17503_15_gram448_run40_eq (box17503_15_gram448_run48_eq))))))

def box17503_15_gram448 : Tree 11 := .close 56 0x321032a921a921a7a3977296927693849184976297a192a172a14381a941a32184909180321072969276a28590a2905292a172a182a021a09276a285725182a021a0a285954397a175a154a182a0a98051a8a285908490a182a0a980512053a850a8918484a190a140a1a381a0818031
private theorem box17503_15_gram448_checked : box17503_15_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram447_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram448_run (by decide +kernel)

private def box17503_15_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram447_right.bind (run row17503Orientation.signs 8 0x908190a1a941512091a850a84381a0818031))).map Grid.toRows)
private def box17503_15_gram449_run0 : Option (Grid 11) := box17503_15_gram449_run0Rows.map Grid.ofRows
private theorem box17503_15_gram449_run0_eq : (box17503_15_gram447_right.bind (run row17503Orientation.signs 8 0x908190a1a941512091a850a84381a0818031)) = box17503_15_gram449_run0 := by decide +kernel

private def box17503_15_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram449_run0.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_15_gram449_run8 : Option (Grid 11) := box17503_15_gram449_run8Rows.map Grid.ofRows
private theorem box17503_15_gram449_run8_eq : (box17503_15_gram449_run0.bind (run row17503Orientation.signs 1 0x9081)) = box17503_15_gram449_run8 := by decide +kernel

private theorem box17503_15_gram449_run : box17503_15_gram447_right.bind (run row17503Orientation.signs 9 0x908190a1a941512091a850a84381a0818031) = box17503_15_gram449_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x908190a1a941512091a850a84381a0818031 box17503_15_gram449_run0_eq (box17503_15_gram449_run8_eq)

private def box17503_15_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram449_run8 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram449_left : Option (Grid 11) := box17503_15_gram449_leftRows.map Grid.ofRows
private theorem box17503_15_gram449_left_eq : splitChild? row17503Orientation.signs box17503_15_gram449_run8 0 0 1 10 (84448490776068) false = box17503_15_gram449_left := by decide +kernel

private def box17503_15_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram449_run8 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram449_right : Option (Grid 11) := box17503_15_gram449_rightRows.map Grid.ofRows
private theorem box17503_15_gram449_right_eq : splitChild? row17503Orientation.signs box17503_15_gram449_run8 0 0 1 10 (84448490776068) true = box17503_15_gram449_right := by decide +kernel

private def box17503_15_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram449_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a941))).map Grid.toRows)
private def box17503_15_gram450_run0 : Option (Grid 11) := box17503_15_gram450_run0Rows.map Grid.ofRows
private theorem box17503_15_gram450_run0_eq : (box17503_15_gram449_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a941)) = box17503_15_gram450_run0 := by decide +kernel

private def box17503_15_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram450_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1))).map Grid.toRows)
private def box17503_15_gram450_run8 : Option (Grid 11) := box17503_15_gram450_run8Rows.map Grid.ofRows
private theorem box17503_15_gram450_run8_eq : (box17503_15_gram450_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1)) = box17503_15_gram450_run8 := by decide +kernel

private def box17503_15_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram450_run8.bind (run row17503Orientation.signs 5 0xa25121a05120a21021a9))).map Grid.toRows)
private def box17503_15_gram450_run16 : Option (Grid 11) := box17503_15_gram450_run16Rows.map Grid.ofRows
private theorem box17503_15_gram450_run16_eq : (box17503_15_gram450_run8.bind (run row17503Orientation.signs 5 0xa25121a05120a21021a9)) = box17503_15_gram450_run16 := by decide +kernel

private theorem box17503_15_gram450_run : box17503_15_gram449_left.bind (run row17503Orientation.signs 21 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a941) = box17503_15_gram450_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a941 box17503_15_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1 box17503_15_gram450_run8_eq (box17503_15_gram450_run16_eq))

def box17503_15_gram450 : Tree 11 := .close 21 0xa25121a05120a21021a9927697a1a251725121a0718387a175a1a25121a051a850a887a3a381a081a941
private theorem box17503_15_gram450_checked : box17503_15_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram449_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram450_run (by decide +kernel)

private def box17503_15_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram449_right.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a251425121a087a575a154a1a25151a8a94121a0512091a850a8748387a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram451_run0 : Option (Grid 11) := box17503_15_gram451_run0Rows.map Grid.ofRows
private theorem box17503_15_gram451_run0_eq : (box17503_15_gram449_right.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a251425121a087a575a154a1a25151a8a94121a0512091a850a8748387a184a1a381a081)) = box17503_15_gram451_run0 := by decide +kernel

private def box17503_15_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram451_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a251425121a087a575a154a1a25151a8a94121a0))).map Grid.toRows)
private def box17503_15_gram451_run8 : Option (Grid 11) := box17503_15_gram451_run8Rows.map Grid.ofRows
private theorem box17503_15_gram451_run8_eq : (box17503_15_gram451_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a251425121a087a575a154a1a25151a8a94121a0)) = box17503_15_gram451_run8 := by decide +kernel

private def box17503_15_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram451_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a2514251))).map Grid.toRows)
private def box17503_15_gram451_run16 : Option (Grid 11) := box17503_15_gram451_run16Rows.map Grid.ofRows
private theorem box17503_15_gram451_run16_eq : (box17503_15_gram451_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a2514251)) = box17503_15_gram451_run16 := by decide +kernel

private def box17503_15_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram451_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a1))).map Grid.toRows)
private def box17503_15_gram451_run24 : Option (Grid 11) := box17503_15_gram451_run24Rows.map Grid.ofRows
private theorem box17503_15_gram451_run24_eq : (box17503_15_gram451_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a1)) = box17503_15_gram451_run24 := by decide +kernel

private def box17503_15_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram451_run24.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251))).map Grid.toRows)
private def box17503_15_gram451_run32 : Option (Grid 11) := box17503_15_gram451_run32Rows.map Grid.ofRows
private theorem box17503_15_gram451_run32_eq : (box17503_15_gram451_run24.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251)) = box17503_15_gram451_run32 := by decide +kernel

private def box17503_15_gram451_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram451_run32.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a77296))).map Grid.toRows)
private def box17503_15_gram451_run40 : Option (Grid 11) := box17503_15_gram451_run40Rows.map Grid.ofRows
private theorem box17503_15_gram451_run40_eq : (box17503_15_gram451_run32.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a77296)) = box17503_15_gram451_run40 := by decide +kernel

private def box17503_15_gram451_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram451_run40.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a1))).map Grid.toRows)
private def box17503_15_gram451_run48 : Option (Grid 11) := box17503_15_gram451_run48Rows.map Grid.ofRows
private theorem box17503_15_gram451_run48_eq : (box17503_15_gram451_run40.bind (run row17503Orientation.signs 8 0xa4212130321032a921a9a39742969276a285976297a192a172a1)) = box17503_15_gram451_run48 := by decide +kernel

private def box17503_15_gram451_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram451_run48.bind (run row17503Orientation.signs 5 0xa4212130321032a921a9))).map Grid.toRows)
private def box17503_15_gram451_run56 : Option (Grid 11) := box17503_15_gram451_run56Rows.map Grid.ofRows
private theorem box17503_15_gram451_run56_eq : (box17503_15_gram451_run48.bind (run row17503Orientation.signs 5 0xa4212130321032a921a9)) = box17503_15_gram451_run56 := by decide +kernel

private theorem box17503_15_gram451_run : box17503_15_gram449_right.bind (run row17503Orientation.signs 61 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a251425121a087a575a154a1a25151a8a94121a0512091a850a8748387a184a1a381a081) = box17503_15_gram451_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a251425121a087a575a154a1a25151a8a94121a0512091a850a8748387a184a1a381a081 box17503_15_gram451_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a251425121a087a575a154a1a25151a8a94121a0 box17503_15_gram451_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a2514251 box17503_15_gram451_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a1 box17503_15_gram451_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251 box17503_15_gram451_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a77296 box17503_15_gram451_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa4212130321032a921a9a39742969276a285976297a192a172a1 box17503_15_gram451_run48_eq (box17503_15_gram451_run56_eq)))))))

def box17503_15_gram451 : Tree 11 := .close 61 0xa4212130321032a921a9a39742969276a285976297a192a172a19381a941823121a09180321064a772969276a285718390a2a692905292a17251823121a03210927687a5a28597a175a174a17251823121a032107183a251425121a087a575a154a1a25151a8a94121a0512091a850a8748387a184a1a381a081
private theorem box17503_15_gram451_checked : box17503_15_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram449_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram451_run (by decide +kernel)

def box17503_15_gram449 : Tree 11 := .split 9 0x908190a1a941512091a850a84381a0818031 1 10 (84448490776068) box17503_15_gram450 box17503_15_gram451
private theorem box17503_15_gram449_checked : box17503_15_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram447_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram449_run box17503_15_gram449_left_eq box17503_15_gram449_right_eq box17503_15_gram450_checked box17503_15_gram451_checked

def box17503_15_gram447 : Tree 11 := .split 8 0xa0414031908393814381a94191a884a1 1 8 (165292165390749) box17503_15_gram448 box17503_15_gram449
private theorem box17503_15_gram447_checked : box17503_15_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram441_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram447_run box17503_15_gram447_left_eq box17503_15_gram447_right_eq box17503_15_gram448_checked box17503_15_gram449_checked

def box17503_15_gram441 : Tree 11 := .split 0 0x0 8 10 (-139702372770378) box17503_15_gram442 box17503_15_gram447
theorem box17503_15_gram441_checked : box17503_15_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram440_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram441_run box17503_15_gram441_left_eq box17503_15_gram441_right_eq box17503_15_gram442_checked box17503_15_gram447_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
