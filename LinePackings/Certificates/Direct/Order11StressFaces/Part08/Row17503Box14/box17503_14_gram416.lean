module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram416_run : box17503_14_gram415_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram415_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram415_left

private def box17503_14_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram415_left 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram416_left : Option (Grid 11) := box17503_14_gram416_leftRows.map Grid.ofRows
private theorem box17503_14_gram416_left_eq : splitChild? row17503Orientation.signs box17503_14_gram415_left 0 0 1 10 (89710961707705) false = box17503_14_gram416_left := by decide +kernel

private def box17503_14_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram415_left 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram416_right : Option (Grid 11) := box17503_14_gram416_rightRows.map Grid.ofRows
private theorem box17503_14_gram416_right_eq : splitChild? row17503Orientation.signs box17503_14_gram415_left 0 0 1 10 (89710961707705) true = box17503_14_gram416_right := by decide +kernel

private def box17503_14_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram416_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_14_gram417_run0 : Option (Grid 11) := box17503_14_gram417_run0Rows.map Grid.ofRows
private theorem box17503_14_gram417_run0_eq : (box17503_14_gram416_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_14_gram417_run0 := by decide +kernel

private theorem box17503_14_gram417_run : box17503_14_gram416_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_14_gram417_run0 :=
  box17503_14_gram417_run0_eq

private def box17503_14_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram417_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram417_left : Option (Grid 11) := box17503_14_gram417_leftRows.map Grid.ofRows
private theorem box17503_14_gram417_left_eq : splitChild? row17503Orientation.signs box17503_14_gram417_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram417_left := by decide +kernel

private def box17503_14_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram417_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram417_right : Option (Grid 11) := box17503_14_gram417_rightRows.map Grid.ofRows
private theorem box17503_14_gram417_right_eq : splitChild? row17503Orientation.signs box17503_14_gram417_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram417_right := by decide +kernel

private def box17503_14_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram417_left.bind (run row17503Orientation.signs 8 0xa04140314381a941904191a882a5a28584a1))).map Grid.toRows)
private def box17503_14_gram418_run0 : Option (Grid 11) := box17503_14_gram418_run0Rows.map Grid.ofRows
private theorem box17503_14_gram418_run0_eq : (box17503_14_gram417_left.bind (run row17503Orientation.signs 8 0xa04140314381a941904191a882a5a28584a1)) = box17503_14_gram418_run0 := by decide +kernel

private def box17503_14_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram418_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram418_run8 : Option (Grid 11) := box17503_14_gram418_run8Rows.map Grid.ofRows
private theorem box17503_14_gram418_run8_eq : (box17503_14_gram418_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram418_run8 := by decide +kernel

private theorem box17503_14_gram418_run : box17503_14_gram417_left.bind (run row17503Orientation.signs 9 0xa04140314381a941904191a882a5a28584a1) = box17503_14_gram418_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04140314381a941904191a882a5a28584a1 box17503_14_gram418_run0_eq (box17503_14_gram418_run8_eq)

private def box17503_14_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram418_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram418_left : Option (Grid 11) := box17503_14_gram418_leftRows.map Grid.ofRows
private theorem box17503_14_gram418_left_eq : splitChild? row17503Orientation.signs box17503_14_gram418_run8 0 0 1 8 (164730420639040) false = box17503_14_gram418_left := by decide +kernel

private def box17503_14_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram418_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram418_right : Option (Grid 11) := box17503_14_gram418_rightRows.map Grid.ofRows
private theorem box17503_14_gram418_right_eq : splitChild? row17503Orientation.signs box17503_14_gram418_run8 0 0 1 8 (164730420639040) true = box17503_14_gram418_right := by decide +kernel

private def box17503_14_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram418_left.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031a98051a8745375a154a1908121a0512053a851a850a890a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram419_run0 : Option (Grid 11) := box17503_14_gram419_run0Rows.map Grid.ofRows
private theorem box17503_14_gram419_run0_eq : (box17503_14_gram418_left.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031a98051a8745375a154a1908121a0512053a851a850a890a1a3814381a0818031)) = box17503_14_gram419_run0 := by decide +kernel

private def box17503_14_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram419_run0.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031a98051a8745375a154a1908121a05120))).map Grid.toRows)
private def box17503_14_gram419_run8 : Option (Grid 11) := box17503_14_gram419_run8Rows.map Grid.ofRows
private theorem box17503_14_gram419_run8_eq : (box17503_14_gram419_run0.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031a98051a8745375a154a1908121a05120)) = box17503_14_gram419_run8 := by decide +kernel

private def box17503_14_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram419_run8.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031))).map Grid.toRows)
private def box17503_14_gram419_run16 : Option (Grid 11) := box17503_14_gram419_run16Rows.map Grid.ofRows
private theorem box17503_14_gram419_run16_eq : (box17503_14_gram419_run8.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031)) = box17503_14_gram419_run16 := by decide +kernel

private def box17503_14_gram419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram419_run16.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251))).map Grid.toRows)
private def box17503_14_gram419_run24 : Option (Grid 11) := box17503_14_gram419_run24Rows.map Grid.ofRows
private theorem box17503_14_gram419_run24_eq : (box17503_14_gram419_run16.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251)) = box17503_14_gram419_run24 := by decide +kernel

private def box17503_14_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram419_run24.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a69286929052))).map Grid.toRows)
private def box17503_14_gram419_run32 : Option (Grid 11) := box17503_14_gram419_run32Rows.map Grid.ofRows
private theorem box17503_14_gram419_run32_eq : (box17503_14_gram419_run24.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a69286929052)) = box17503_14_gram419_run32 := by decide +kernel

private def box17503_14_gram419_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram419_run32.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0))).map Grid.toRows)
private def box17503_14_gram419_run40 : Option (Grid 11) := box17503_14_gram419_run40Rows.map Grid.ofRows
private theorem box17503_14_gram419_run40_eq : (box17503_14_gram419_run32.bind (run row17503Orientation.signs 8 0x42969276648292a172a142a1a271823121a0)) = box17503_14_gram419_run40 := by decide +kernel

private def box17503_14_gram419_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram419_run40.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_14_gram419_run48 : Option (Grid 11) := box17503_14_gram419_run48Rows.map Grid.ofRows
private theorem box17503_14_gram419_run48_eq : (box17503_14_gram419_run40.bind (run row17503Orientation.signs 1 0x4296)) = box17503_14_gram419_run48 := by decide +kernel

private theorem box17503_14_gram419_run : box17503_14_gram418_left.bind (run row17503Orientation.signs 49 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031a98051a8745375a154a1908121a0512053a851a850a890a1a3814381a0818031) = box17503_14_gram419_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031a98051a8745375a154a1908121a0512053a851a850a890a1a3814381a0818031 box17503_14_gram419_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031a98051a8745375a154a1908121a05120 box17503_14_gram419_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031 box17503_14_gram419_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251 box17503_14_gram419_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a69286929052 box17503_14_gram419_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x42969276648292a172a142a1a271823121a0 box17503_14_gram419_run40_eq (box17503_14_gram419_run48_eq))))))

def box17503_14_gram419 : Tree 11 := .close 49 0x42969276648292a172a142a1a271823121a0849064a77296a28590a2a6928692905292a1a251823121a032109276a2857251425182a021a097a175a174a1a2514031a98051a8745375a154a1908121a0512053a851a850a890a1a3814381a0818031
private theorem box17503_14_gram419_checked : box17503_14_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram418_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram419_run (by decide +kernel)

private def box17503_14_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram418_right.bind (run row17503Orientation.signs 8 0x321053a8a341a041403121a0512050a893814381a041403191a851a8718387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram420_run0 : Option (Grid 11) := box17503_14_gram420_run0Rows.map Grid.ofRows
private theorem box17503_14_gram420_run0_eq : (box17503_14_gram418_right.bind (run row17503Orientation.signs 8 0x321053a8a341a041403121a0512050a893814381a041403191a851a8718387a184a1a3814381a08184318031)) = box17503_14_gram420_run0 := by decide +kernel

private def box17503_14_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram420_run0.bind (run row17503Orientation.signs 8 0x321053a8a341a041403121a0512050a893814381a041403191a851a8))).map Grid.toRows)
private def box17503_14_gram420_run8 : Option (Grid 11) := box17503_14_gram420_run8Rows.map Grid.ofRows
private theorem box17503_14_gram420_run8_eq : (box17503_14_gram420_run0.bind (run row17503Orientation.signs 8 0x321053a8a341a041403121a0512050a893814381a041403191a851a8)) = box17503_14_gram420_run8 := by decide +kernel

private def box17503_14_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram420_run8.bind (run row17503Orientation.signs 6 0x321053a8a341a041403121a0))).map Grid.toRows)
private def box17503_14_gram420_run16 : Option (Grid 11) := box17503_14_gram420_run16Rows.map Grid.ofRows
private theorem box17503_14_gram420_run16_eq : (box17503_14_gram420_run8.bind (run row17503Orientation.signs 6 0x321053a8a341a041403121a0)) = box17503_14_gram420_run16 := by decide +kernel

private theorem box17503_14_gram420_run : box17503_14_gram418_right.bind (run row17503Orientation.signs 22 0x321053a8a341a041403121a0512050a893814381a041403191a851a8718387a184a1a3814381a08184318031) = box17503_14_gram420_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321053a8a341a041403121a0512050a893814381a041403191a851a8718387a184a1a3814381a08184318031 box17503_14_gram420_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321053a8a341a041403121a0512050a893814381a041403191a851a8 box17503_14_gram420_run8_eq (box17503_14_gram420_run16_eq))

private def box17503_14_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram420_run16 0 0 1 10 (83546809029228) false).map Grid.toRows)
private def box17503_14_gram420_left : Option (Grid 11) := box17503_14_gram420_leftRows.map Grid.ofRows
private theorem box17503_14_gram420_left_eq : splitChild? row17503Orientation.signs box17503_14_gram420_run16 0 0 1 10 (83546809029228) false = box17503_14_gram420_left := by decide +kernel

private def box17503_14_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram420_run16 0 0 1 10 (83546809029228) true).map Grid.toRows)
private def box17503_14_gram420_right : Option (Grid 11) := box17503_14_gram420_rightRows.map Grid.ofRows
private theorem box17503_14_gram420_right_eq : splitChild? row17503Orientation.signs box17503_14_gram420_run16 0 0 1 10 (83546809029228) true = box17503_14_gram420_right := by decide +kernel

private def box17503_14_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram420_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1823121a03210a285823121a03210a28597a1a941a041823121a0))).map Grid.toRows)
private def box17503_14_gram421_run0 : Option (Grid 11) := box17503_14_gram421_run0Rows.map Grid.ofRows
private theorem box17503_14_gram421_run0_eq : (box17503_14_gram420_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1823121a03210a285823121a03210a28597a1a941a041823121a0)) = box17503_14_gram421_run0 := by decide +kernel

private def box17503_14_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram421_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1823121a03210a2858231))).map Grid.toRows)
private def box17503_14_gram421_run8 : Option (Grid 11) := box17503_14_gram421_run8Rows.map Grid.ofRows
private theorem box17503_14_gram421_run8_eq : (box17503_14_gram421_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1823121a03210a2858231)) = box17503_14_gram421_run8 := by decide +kernel

private def box17503_14_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram421_run8.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_14_gram421_run16 : Option (Grid 11) := box17503_14_gram421_run16Rows.map Grid.ofRows
private theorem box17503_14_gram421_run16_eq : (box17503_14_gram421_run8.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_14_gram421_run16 := by decide +kernel

private theorem box17503_14_gram421_run : box17503_14_gram420_left.bind (run row17503Orientation.signs 19 0x21a772969276a28592a172a1823121a03210a285823121a03210a28597a1a941a041823121a0) = box17503_14_gram421_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a772969276a28592a172a1823121a03210a285823121a03210a28597a1a941a041823121a0 box17503_14_gram421_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a772969276a28592a172a1823121a03210a2858231 box17503_14_gram421_run8_eq (box17503_14_gram421_run16_eq))

def box17503_14_gram421 : Tree 11 := .close 19 0x21a772969276a28592a172a1823121a03210a285823121a03210a28597a1a941a041823121a0
private theorem box17503_14_gram421_checked : box17503_14_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram420_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram421_run (by decide +kernel)

private def box17503_14_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram420_right.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851987183954387a184a154a1a081))).map Grid.toRows)
private def box17503_14_gram422_run0 : Option (Grid 11) := box17503_14_gram422_run0Rows.map Grid.ofRows
private theorem box17503_14_gram422_run0_eq : (box17503_14_gram420_right.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851987183954387a184a154a1a081)) = box17503_14_gram422_run0 := by decide +kernel

private def box17503_14_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram422_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a0))).map Grid.toRows)
private def box17503_14_gram422_run8 : Option (Grid 11) := box17503_14_gram422_run8Rows.map Grid.ofRows
private theorem box17503_14_gram422_run8_eq : (box17503_14_gram422_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a0)) = box17503_14_gram422_run8 := by decide +kernel

private def box17503_14_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram422_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a285))).map Grid.toRows)
private def box17503_14_gram422_run16 : Option (Grid 11) := box17503_14_gram422_run16Rows.map Grid.ofRows
private theorem box17503_14_gram422_run16_eq : (box17503_14_gram422_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a172a142a1a27121a032107296a285)) = box17503_14_gram422_run16 := by decide +kernel

private def box17503_14_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram422_run16.bind (run row17503Orientation.signs 5 0x21a772969276a2858243))).map Grid.toRows)
private def box17503_14_gram422_run24 : Option (Grid 11) := box17503_14_gram422_run24Rows.map Grid.ofRows
private theorem box17503_14_gram422_run24_eq : (box17503_14_gram422_run16.bind (run row17503Orientation.signs 5 0x21a772969276a2858243)) = box17503_14_gram422_run24 := by decide +kernel

private theorem box17503_14_gram422_run : box17503_14_gram420_right.bind (run row17503Orientation.signs 29 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851987183954387a184a154a1a081) = box17503_14_gram422_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851987183954387a184a154a1a081 box17503_14_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a0 box17503_14_gram422_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a285824392a172a142a1a27121a032107296a285 box17503_14_gram422_run16_eq (box17503_14_gram422_run24_eq)))

def box17503_14_gram422 : Tree 11 := .close 29 0x21a772969276a285824392a172a142a1a27121a032107296a28597a192a14381a251a941823142a021a091a851987183954387a184a154a1a081
private theorem box17503_14_gram422_checked : box17503_14_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram420_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram422_run (by decide +kernel)

def box17503_14_gram420 : Tree 11 := .split 22 0x321053a8a341a041403121a0512050a893814381a041403191a851a8718387a184a1a3814381a08184318031 1 10 (83546809029228) box17503_14_gram421 box17503_14_gram422
private theorem box17503_14_gram420_checked : box17503_14_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram418_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram420_run box17503_14_gram420_left_eq box17503_14_gram420_right_eq box17503_14_gram421_checked box17503_14_gram422_checked

def box17503_14_gram418 : Tree 11 := .split 9 0xa04140314381a941904191a882a5a28584a1 1 8 (164730420639040) box17503_14_gram419 box17503_14_gram420
private theorem box17503_14_gram418_checked : box17503_14_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram417_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram418_run box17503_14_gram418_left_eq box17503_14_gram418_right_eq box17503_14_gram419_checked box17503_14_gram420_checked

private def box17503_14_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram417_right.bind (run row17503Orientation.signs 8 0xa041403190839381438175a891a884a1))).map Grid.toRows)
private def box17503_14_gram423_run0 : Option (Grid 11) := box17503_14_gram423_run0Rows.map Grid.ofRows
private theorem box17503_14_gram423_run0_eq : (box17503_14_gram417_right.bind (run row17503Orientation.signs 8 0xa041403190839381438175a891a884a1)) = box17503_14_gram423_run0 := by decide +kernel

private theorem box17503_14_gram423_run : box17503_14_gram417_right.bind (run row17503Orientation.signs 8 0xa041403190839381438175a891a884a1) = box17503_14_gram423_run0 :=
  box17503_14_gram423_run0_eq

private def box17503_14_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram423_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram423_left : Option (Grid 11) := box17503_14_gram423_leftRows.map Grid.ofRows
private theorem box17503_14_gram423_left_eq : splitChild? row17503Orientation.signs box17503_14_gram423_run0 0 0 1 8 (164730420639040) false = box17503_14_gram423_left := by decide +kernel

private def box17503_14_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram423_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram423_right : Option (Grid 11) := box17503_14_gram423_rightRows.map Grid.ofRows
private theorem box17503_14_gram423_right_eq : splitChild? row17503Orientation.signs box17503_14_gram423_run0 0 0 1 8 (164730420639040) true = box17503_14_gram423_right := by decide +kernel

private def box17503_14_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram423_left.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a021a0a98051a8a285908490a1a941904182a0512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram424_run0 : Option (Grid 11) := box17503_14_gram424_run0Rows.map Grid.ofRows
private theorem box17503_14_gram424_run0_eq : (box17503_14_gram423_left.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a021a0a98051a8a285908490a1a941904182a0512050a8918484a140a1a0818031)) = box17503_14_gram424_run0 := by decide +kernel

private def box17503_14_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram424_run0.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a021a0a98051a8a285908490a1a9419041))).map Grid.toRows)
private def box17503_14_gram424_run8 : Option (Grid 11) := box17503_14_gram424_run8Rows.map Grid.ofRows
private theorem box17503_14_gram424_run8_eq : (box17503_14_gram424_run0.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a021a0a98051a8a285908490a1a9419041)) = box17503_14_gram424_run8 := by decide +kernel

private def box17503_14_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram424_run8.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a0))).map Grid.toRows)
private def box17503_14_gram424_run16 : Option (Grid 11) := box17503_14_gram424_run16Rows.map Grid.ofRows
private theorem box17503_14_gram424_run16_eq : (box17503_14_gram424_run8.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a0)) = box17503_14_gram424_run16 := by decide +kernel

private def box17503_14_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram424_run16.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a07296))).map Grid.toRows)
private def box17503_14_gram424_run24 : Option (Grid 11) := box17503_14_gram424_run24Rows.map Grid.ofRows
private theorem box17503_14_gram424_run24_eq : (box17503_14_gram424_run16.bind (run row17503Orientation.signs 8 0xa940a92040989276a28590a2905292a1725182a021a07296)) = box17503_14_gram424_run24 := by decide +kernel

private def box17503_14_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram424_run24.bind (run row17503Orientation.signs 4 0xa940a92040989276))).map Grid.toRows)
private def box17503_14_gram424_run32 : Option (Grid 11) := box17503_14_gram424_run32Rows.map Grid.ofRows
private theorem box17503_14_gram424_run32_eq : (box17503_14_gram424_run24.bind (run row17503Orientation.signs 4 0xa940a92040989276)) = box17503_14_gram424_run32 := by decide +kernel

private theorem box17503_14_gram424_run : box17503_14_gram423_left.bind (run row17503Orientation.signs 36 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a021a0a98051a8a285908490a1a941904182a0512050a8918484a140a1a0818031) = box17503_14_gram424_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a021a0a98051a8a285908490a1a941904182a0512050a8918484a140a1a0818031 box17503_14_gram424_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a021a0a98051a8a285908490a1a9419041 box17503_14_gram424_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a0 box17503_14_gram424_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a92040989276a28590a2905292a1725182a021a07296 box17503_14_gram424_run24_eq (box17503_14_gram424_run32_eq))))

def box17503_14_gram424 : Tree 11 := .close 36 0xa940a92040989276a28590a2905292a1725182a021a072969276a28597a175a192a172a1a25182a021a0a98051a8a285908490a1a941904182a0512050a8918484a140a1a0818031
private theorem box17503_14_gram424_checked : box17503_14_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram423_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram424_run (by decide +kernel)

private def box17503_14_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram423_right.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251403151a897a175a154a190a14381a94121a0512091a851a850a8a08184318031))).map Grid.toRows)
private def box17503_14_gram425_run0 : Option (Grid 11) := box17503_14_gram425_run0Rows.map Grid.ofRows
private theorem box17503_14_gram425_run0_eq : (box17503_14_gram423_right.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251403151a897a175a154a190a14381a94121a0512091a851a850a8a08184318031)) = box17503_14_gram425_run0 := by decide +kernel

private def box17503_14_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run0.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251403151a897a175a154a190a14381a941))).map Grid.toRows)
private def box17503_14_gram425_run8 : Option (Grid 11) := box17503_14_gram425_run8Rows.map Grid.ofRows
private theorem box17503_14_gram425_run8_eq : (box17503_14_gram425_run0.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251403151a897a175a154a190a14381a941)) = box17503_14_gram425_run8 := by decide +kernel

private def box17503_14_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run8.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251))).map Grid.toRows)
private def box17503_14_gram425_run16 : Option (Grid 11) := box17503_14_gram425_run16Rows.map Grid.ofRows
private theorem box17503_14_gram425_run16_eq : (box17503_14_gram425_run8.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251)) = box17503_14_gram425_run16 := by decide +kernel

private def box17503_14_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run16.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0))).map Grid.toRows)
private def box17503_14_gram425_run24 : Option (Grid 11) := box17503_14_gram425_run24Rows.map Grid.ofRows
private theorem box17503_14_gram425_run24_eq : (box17503_14_gram425_run16.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0)) = box17503_14_gram425_run24 := by decide +kernel

private def box17503_14_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run24.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a28572518231))).map Grid.toRows)
private def box17503_14_gram425_run32 : Option (Grid 11) := box17503_14_gram425_run32Rows.map Grid.ofRows
private theorem box17503_14_gram425_run32_eq : (box17503_14_gram425_run24.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a28572518231)) = box17503_14_gram425_run32 := by decide +kernel

private def box17503_14_gram425_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run32.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a1))).map Grid.toRows)
private def box17503_14_gram425_run40 : Option (Grid 11) := box17503_14_gram425_run40Rows.map Grid.ofRows
private theorem box17503_14_gram425_run40_eq : (box17503_14_gram425_run32.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a1)) = box17503_14_gram425_run40 := by decide +kernel

private def box17503_14_gram425_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run40.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941))).map Grid.toRows)
private def box17503_14_gram425_run48 : Option (Grid 11) := box17503_14_gram425_run48Rows.map Grid.ofRows
private theorem box17503_14_gram425_run48_eq : (box17503_14_gram425_run40.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941)) = box17503_14_gram425_run48 := by decide +kernel

private def box17503_14_gram425_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run48.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a94164977296))).map Grid.toRows)
private def box17503_14_gram425_run56 : Option (Grid 11) := box17503_14_gram425_run56Rows.map Grid.ofRows
private theorem box17503_14_gram425_run56_eq : (box17503_14_gram425_run48.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a94164977296)) = box17503_14_gram425_run56 := by decide +kernel

private def box17503_14_gram425_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run56.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2))).map Grid.toRows)
private def box17503_14_gram425_run64 : Option (Grid 11) := box17503_14_gram425_run64Rows.map Grid.ofRows
private theorem box17503_14_gram425_run64_eq : (box17503_14_gram425_run56.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2)) = box17503_14_gram425_run64 := by decide +kernel

private def box17503_14_gram425_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run64.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271))).map Grid.toRows)
private def box17503_14_gram425_run72 : Option (Grid 11) := box17503_14_gram425_run72Rows.map Grid.ofRows
private theorem box17503_14_gram425_run72_eq : (box17503_14_gram425_run64.bind (run row17503Orientation.signs 8 0x21a772962176a2856194824392a172a142a14381a271)) = box17503_14_gram425_run72 := by decide +kernel

private def box17503_14_gram425_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram425_run72.bind (run row17503Orientation.signs 3 0x21a772962176))).map Grid.toRows)
private def box17503_14_gram425_run80 : Option (Grid 11) := box17503_14_gram425_run80Rows.map Grid.ofRows
private theorem box17503_14_gram425_run80_eq : (box17503_14_gram425_run72.bind (run row17503Orientation.signs 3 0x21a772962176)) = box17503_14_gram425_run80 := by decide +kernel

private theorem box17503_14_gram425_run : box17503_14_gram423_right.bind (run row17503Orientation.signs 83 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251403151a897a175a154a190a14381a94121a0512091a851a850a8a08184318031) = box17503_14_gram425_run80 :=
  run_from_eq row17503Orientation.signs 8 75 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251403151a897a175a154a190a14381a94121a0512091a851a850a8a08184318031 box17503_14_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 67 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251403151a897a175a154a190a14381a941 box17503_14_gram425_run8_eq (run_from_eq row17503Orientation.signs 8 59 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251 box17503_14_gram425_run16_eq (run_from_eq row17503Orientation.signs 8 51 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0 box17503_14_gram425_run24_eq (run_from_eq row17503Orientation.signs 8 43 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a28572518231 box17503_14_gram425_run32_eq (run_from_eq row17503Orientation.signs 8 35 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a1 box17503_14_gram425_run40_eq (run_from_eq row17503Orientation.signs 8 27 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941 box17503_14_gram425_run48_eq (run_from_eq row17503Orientation.signs 8 19 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a94164977296 box17503_14_gram425_run56_eq (run_from_eq row17503Orientation.signs 8 11 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2 box17503_14_gram425_run64_eq (run_from_eq row17503Orientation.signs 8 3 0x21a772962176a2856194824392a172a142a14381a271 box17503_14_gram425_run72_eq (box17503_14_gram425_run80_eq))))))))))

def box17503_14_gram425 : Tree 11 := .close 83 0x21a772962176a2856194824392a172a142a14381a271a94121a08490918064a77296427690a2a692905297a192a172a1a941649772969276a28591a2976297a192a172a1a941823121a0321072969276a28591a292a172a1823121a032109276a2857251823121a03210a285823121a03210a25121a0a25142a021a075a174a190817451a251403151a897a175a154a190a14381a94121a0512091a851a850a8a08184318031
private theorem box17503_14_gram425_checked : box17503_14_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram423_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram425_run (by decide +kernel)

def box17503_14_gram423 : Tree 11 := .split 8 0xa041403190839381438175a891a884a1 1 8 (164730420639040) box17503_14_gram424 box17503_14_gram425
private theorem box17503_14_gram423_checked : box17503_14_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram417_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram423_run box17503_14_gram423_left_eq box17503_14_gram423_right_eq box17503_14_gram424_checked box17503_14_gram425_checked

def box17503_14_gram417 : Tree 11 := .split 2 0x40314381 8 10 (-139024183135517) box17503_14_gram418 box17503_14_gram423
private theorem box17503_14_gram417_checked : box17503_14_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram416_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram417_run box17503_14_gram417_left_eq box17503_14_gram417_right_eq box17503_14_gram418_checked box17503_14_gram423_checked

private def box17503_14_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram416_right.bind (run row17503Orientation.signs 3 0x91a451a484a1))).map Grid.toRows)
private def box17503_14_gram426_run0 : Option (Grid 11) := box17503_14_gram426_run0Rows.map Grid.ofRows
private theorem box17503_14_gram426_run0_eq : (box17503_14_gram416_right.bind (run row17503Orientation.signs 3 0x91a451a484a1)) = box17503_14_gram426_run0 := by decide +kernel

private theorem box17503_14_gram426_run : box17503_14_gram416_right.bind (run row17503Orientation.signs 3 0x91a451a484a1) = box17503_14_gram426_run0 :=
  box17503_14_gram426_run0_eq

private def box17503_14_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram426_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram426_left : Option (Grid 11) := box17503_14_gram426_leftRows.map Grid.ofRows
private theorem box17503_14_gram426_left_eq : splitChild? row17503Orientation.signs box17503_14_gram426_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram426_left := by decide +kernel

private def box17503_14_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram426_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram426_right : Option (Grid 11) := box17503_14_gram426_rightRows.map Grid.ofRows
private theorem box17503_14_gram426_right_eq : splitChild? row17503Orientation.signs box17503_14_gram426_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram426_right := by decide +kernel

private def box17503_14_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram426_left.bind (run row17503Orientation.signs 8 0x7483438195a891a882a5a28587a184a1))).map Grid.toRows)
private def box17503_14_gram427_run0 : Option (Grid 11) := box17503_14_gram427_run0Rows.map Grid.ofRows
private theorem box17503_14_gram427_run0_eq : (box17503_14_gram426_left.bind (run row17503Orientation.signs 8 0x7483438195a891a882a5a28587a184a1)) = box17503_14_gram427_run0 := by decide +kernel

private theorem box17503_14_gram427_run : box17503_14_gram426_left.bind (run row17503Orientation.signs 8 0x7483438195a891a882a5a28587a184a1) = box17503_14_gram427_run0 :=
  box17503_14_gram427_run0_eq

private def box17503_14_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram427_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram427_left : Option (Grid 11) := box17503_14_gram427_leftRows.map Grid.ofRows
private theorem box17503_14_gram427_left_eq : splitChild? row17503Orientation.signs box17503_14_gram427_run0 0 0 1 8 (164730420639040) false = box17503_14_gram427_left := by decide +kernel

private def box17503_14_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram427_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram427_right : Option (Grid 11) := box17503_14_gram427_rightRows.map Grid.ofRows
private theorem box17503_14_gram427_right_eq : splitChild? row17503Orientation.signs box17503_14_gram427_run0 0 0 1 8 (164730420639040) true = box17503_14_gram427_right := by decide +kernel

private def box17503_14_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram427_left.bind (run row17503Orientation.signs 8 0xa3414381a0414031718384a1938143818031))).map Grid.toRows)
private def box17503_14_gram428_run0 : Option (Grid 11) := box17503_14_gram428_run0Rows.map Grid.ofRows
private theorem box17503_14_gram428_run0_eq : (box17503_14_gram427_left.bind (run row17503Orientation.signs 8 0xa3414381a0414031718384a1938143818031)) = box17503_14_gram428_run0 := by decide +kernel

private def box17503_14_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram428_run0.bind (run row17503Orientation.signs 1 0xa341))).map Grid.toRows)
private def box17503_14_gram428_run8 : Option (Grid 11) := box17503_14_gram428_run8Rows.map Grid.ofRows
private theorem box17503_14_gram428_run8_eq : (box17503_14_gram428_run0.bind (run row17503Orientation.signs 1 0xa341)) = box17503_14_gram428_run8 := by decide +kernel

private theorem box17503_14_gram428_run : box17503_14_gram427_left.bind (run row17503Orientation.signs 9 0xa3414381a0414031718384a1938143818031) = box17503_14_gram428_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa3414381a0414031718384a1938143818031 box17503_14_gram428_run0_eq (box17503_14_gram428_run8_eq)

private def box17503_14_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram428_run8 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram428_left : Option (Grid 11) := box17503_14_gram428_leftRows.map Grid.ofRows
private theorem box17503_14_gram428_left_eq : splitChild? row17503Orientation.signs box17503_14_gram428_run8 0 0 1 10 (95875114386181) false = box17503_14_gram428_left := by decide +kernel

private def box17503_14_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram428_run8 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram428_right : Option (Grid 11) := box17503_14_gram428_rightRows.map Grid.ofRows
private theorem box17503_14_gram428_right_eq : splitChild? row17503Orientation.signs box17503_14_gram428_run8 0 0 1 10 (95875114386181) true = box17503_14_gram428_right := by decide +kernel

private def box17503_14_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram428_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a85198954354a1438142a021a0512053a851a850a864a797a184a174a1a381a081a941a041))).map Grid.toRows)
private def box17503_14_gram429_run0 : Option (Grid 11) := box17503_14_gram429_run0Rows.map Grid.ofRows
private theorem box17503_14_gram429_run0_eq : (box17503_14_gram428_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a85198954354a1438142a021a0512053a851a850a864a797a184a174a1a381a081a941a041)) = box17503_14_gram429_run0 := by decide +kernel

private def box17503_14_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram429_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a85198954354a1438142a021a0512053a851a850a8))).map Grid.toRows)
private def box17503_14_gram429_run8 : Option (Grid 11) := box17503_14_gram429_run8Rows.map Grid.ofRows
private theorem box17503_14_gram429_run8_eq : (box17503_14_gram429_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a85198954354a1438142a021a0512053a851a850a8)) = box17503_14_gram429_run8 := by decide +kernel

private def box17503_14_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram429_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a851989543))).map Grid.toRows)
private def box17503_14_gram429_run16 : Option (Grid 11) := box17503_14_gram429_run16Rows.map Grid.ofRows
private theorem box17503_14_gram429_run16_eq : (box17503_14_gram429_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a851989543)) = box17503_14_gram429_run16 := by decide +kernel

private def box17503_14_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram429_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a271a251725121a0729642969276))).map Grid.toRows)
private def box17503_14_gram429_run24 : Option (Grid 11) := box17503_14_gram429_run24Rows.map Grid.ofRows
private theorem box17503_14_gram429_run24_eq : (box17503_14_gram429_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a271a251725121a0729642969276)) = box17503_14_gram429_run24 := by decide +kernel

private def box17503_14_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram429_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1))).map Grid.toRows)
private def box17503_14_gram429_run32 : Option (Grid 11) := box17503_14_gram429_run32Rows.map Grid.ofRows
private theorem box17503_14_gram429_run32_eq : (box17503_14_gram429_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1)) = box17503_14_gram429_run32 := by decide +kernel

private theorem box17503_14_gram429_run : box17503_14_gram428_left.bind (run row17503Orientation.signs 40 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a85198954354a1438142a021a0512053a851a850a864a797a184a174a1a381a081a941a041) = box17503_14_gram429_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a85198954354a1438142a021a0512053a851a850a864a797a184a174a1a381a081a941a041 box17503_14_gram429_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a85198954354a1438142a021a0512053a851a850a8 box17503_14_gram429_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a851989543 box17503_14_gram429_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a2858243976292a142a1a271a251725121a0729642969276 box17503_14_gram429_run24_eq (box17503_14_gram429_run32_eq))))

def box17503_14_gram429 : Tree 11 := .close 40 0x21a7219772969276a2858243976292a142a1a271a251725121a072964296927675a192a172a1a251321051a85198954354a1438142a021a0512053a851a850a864a797a184a174a1a381a081a941a041
private theorem box17503_14_gram429_checked : box17503_14_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram428_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram429_run (by decide +kernel)

private def box17503_14_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram428_right.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram430_run0 : Option (Grid 11) := box17503_14_gram430_run0Rows.map Grid.ofRows
private theorem box17503_14_gram430_run0_eq : (box17503_14_gram428_right.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081)) = box17503_14_gram430_run0 := by decide +kernel

private def box17503_14_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram430_run0.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a154a192a193814381a94121a053a891a8))).map Grid.toRows)
private def box17503_14_gram430_run8 : Option (Grid 11) := box17503_14_gram430_run8Rows.map Grid.ofRows
private theorem box17503_14_gram430_run8_eq : (box17503_14_gram430_run0.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a154a192a193814381a94121a053a891a8)) = box17503_14_gram430_run8 := by decide +kernel

private def box17503_14_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram430_run8.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a1))).map Grid.toRows)
private def box17503_14_gram430_run16 : Option (Grid 11) := box17503_14_gram430_run16Rows.map Grid.ofRows
private theorem box17503_14_gram430_run16_eq : (box17503_14_gram430_run8.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a1)) = box17503_14_gram430_run16 := by decide +kernel

private def box17503_14_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram430_run16.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1))).map Grid.toRows)
private def box17503_14_gram430_run24 : Option (Grid 11) := box17503_14_gram430_run24Rows.map Grid.ofRows
private theorem box17503_14_gram430_run24_eq : (box17503_14_gram430_run16.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1)) = box17503_14_gram430_run24 := by decide +kernel

private def box17503_14_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram430_run24.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a1))).map Grid.toRows)
private def box17503_14_gram430_run32 : Option (Grid 11) := box17503_14_gram430_run32Rows.map Grid.ofRows
private theorem box17503_14_gram430_run32_eq : (box17503_14_gram430_run24.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a1)) = box17503_14_gram430_run32 := by decide +kernel

private def box17503_14_gram430_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram430_run32.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a25172514251))).map Grid.toRows)
private def box17503_14_gram430_run40 : Option (Grid 11) := box17503_14_gram430_run40Rows.map Grid.ofRows
private theorem box17503_14_gram430_run40_eq : (box17503_14_gram430_run32.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a25172514251)) = box17503_14_gram430_run40 := by decide +kernel

private def box17503_14_gram430_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram430_run40.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a89276))).map Grid.toRows)
private def box17503_14_gram430_run48 : Option (Grid 11) := box17503_14_gram430_run48Rows.map Grid.ofRows
private theorem box17503_14_gram430_run48_eq : (box17503_14_gram430_run40.bind (run row17503Orientation.signs 8 0x8132328182312130321021a932a89276)) = box17503_14_gram430_run48 := by decide +kernel

private theorem box17503_14_gram430_run : box17503_14_gram428_right.bind (run row17503Orientation.signs 56 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081) = box17503_14_gram430_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081 box17503_14_gram430_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a154a192a193814381a94121a053a891a8 box17503_14_gram430_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a1 box17503_14_gram430_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1 box17503_14_gram430_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a1 box17503_14_gram430_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x8132328182312130321021a932a8927682a5a285824342a1a271a25172514251 box17503_14_gram430_run40_eq (box17503_14_gram430_run48_eq))))))

def box17503_14_gram430 : Tree 11 := .close 56 0x8132328182312130321021a932a8927682a5a285824342a1a271a2517251425121a03210519872964276954375a154a192a1a251725121a05198954375a154a1a041403164a951987296954397a174a154a192a193814381a94121a053a891a851a891a451a4718387a184a1a381a081
private theorem box17503_14_gram430_checked : box17503_14_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram428_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram430_run (by decide +kernel)

def box17503_14_gram428 : Tree 11 := .split 9 0xa3414381a0414031718384a1938143818031 1 10 (95875114386181) box17503_14_gram429 box17503_14_gram430
private theorem box17503_14_gram428_checked : box17503_14_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram427_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram428_run box17503_14_gram428_left_eq box17503_14_gram428_right_eq box17503_14_gram429_checked box17503_14_gram430_checked

private def box17503_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram427_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381a941a341a041403153a891a851a8718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram431_run0 : Option (Grid 11) := box17503_14_gram431_run0Rows.map Grid.ofRows
private theorem box17503_14_gram431_run0_eq : (box17503_14_gram427_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381a941a341a041403153a891a851a8718387a184a140a1a3814381a08184318031)) = box17503_14_gram431_run0 := by decide +kernel

private def box17503_14_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram431_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381a941a341a041403153a891a851a87183))).map Grid.toRows)
private def box17503_14_gram431_run8 : Option (Grid 11) := box17503_14_gram431_run8Rows.map Grid.ofRows
private theorem box17503_14_gram431_run8_eq : (box17503_14_gram431_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381a941a341a041403153a891a851a87183)) = box17503_14_gram431_run8 := by decide +kernel

private def box17503_14_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram431_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381))).map Grid.toRows)
private def box17503_14_gram431_run16 : Option (Grid 11) := box17503_14_gram431_run16Rows.map Grid.ofRows
private theorem box17503_14_gram431_run16_eq : (box17503_14_gram431_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381)) = box17503_14_gram431_run16 := by decide +kernel

private def box17503_14_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram431_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a9))).map Grid.toRows)
private def box17503_14_gram431_run24 : Option (Grid 11) := box17503_14_gram431_run24Rows.map Grid.ofRows
private theorem box17503_14_gram431_run24_eq : (box17503_14_gram431_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a9)) = box17503_14_gram431_run24 := by decide +kernel

private def box17503_14_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram431_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296))).map Grid.toRows)
private def box17503_14_gram431_run32 : Option (Grid 11) := box17503_14_gram431_run32Rows.map Grid.ofRows
private theorem box17503_14_gram431_run32_eq : (box17503_14_gram431_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296)) = box17503_14_gram431_run32 := by decide +kernel

private def box17503_14_gram431_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram431_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a1))).map Grid.toRows)
private def box17503_14_gram431_run40 : Option (Grid 11) := box17503_14_gram431_run40Rows.map Grid.ofRows
private theorem box17503_14_gram431_run40_eq : (box17503_14_gram431_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a1)) = box17503_14_gram431_run40 := by decide +kernel

private def box17503_14_gram431_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram431_run40.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a0))).map Grid.toRows)
private def box17503_14_gram431_run48 : Option (Grid 11) := box17503_14_gram431_run48Rows.map Grid.ofRows
private theorem box17503_14_gram431_run48_eq : (box17503_14_gram431_run40.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a0)) = box17503_14_gram431_run48 := by decide +kernel

private def box17503_14_gram431_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram431_run48.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a04280))).map Grid.toRows)
private def box17503_14_gram431_run56 : Option (Grid 11) := box17503_14_gram431_run56Rows.map Grid.ofRows
private theorem box17503_14_gram431_run56_eq : (box17503_14_gram431_run48.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a04280)) = box17503_14_gram431_run56 := by decide +kernel

private theorem box17503_14_gram431_run : box17503_14_gram427_right.bind (run row17503Orientation.signs 64 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381a941a341a041403153a891a851a8718387a184a140a1a3814381a08184318031) = box17503_14_gram431_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381a941a341a041403153a891a851a8718387a184a140a1a3814381a08184318031 box17503_14_gram431_run0_eq (run_from_eq row17503Orientation.signs 8 48 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381a941a341a041403153a891a851a87183 box17503_14_gram431_run8_eq (run_from_eq row17503Orientation.signs 8 40 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381 box17503_14_gram431_run16_eq (run_from_eq row17503Orientation.signs 8 32 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a9 box17503_14_gram431_run24_eq (run_from_eq row17503Orientation.signs 8 24 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296 box17503_14_gram431_run32_eq (run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a1 box17503_14_gram431_run40_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a0 box17503_14_gram431_run48_eq (box17503_14_gram431_run56_eq)))))))

def box17503_14_gram431 : Tree 11 := .close 64 0xa21021a99276a285824372a121a0428032104276a285824342a1725142a021a03210519872964276a285954375a154a192a1a2517251823121a0321051987296954375a154a192a1a041403121a064a953a85198954397a174a154a193814381a941a341a041403153a891a851a8718387a184a140a1a3814381a08184318031
private theorem box17503_14_gram431_checked : box17503_14_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram427_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram431_run (by decide +kernel)

def box17503_14_gram427 : Tree 11 := .split 8 0x7483438195a891a882a5a28587a184a1 1 8 (164730420639040) box17503_14_gram428 box17503_14_gram431
private theorem box17503_14_gram427_checked : box17503_14_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram426_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram427_run box17503_14_gram427_left_eq box17503_14_gram427_right_eq box17503_14_gram428_checked box17503_14_gram431_checked

private def box17503_14_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram426_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram432_run0 : Option (Grid 11) := box17503_14_gram432_run0Rows.map Grid.ofRows
private theorem box17503_14_gram432_run0_eq : (box17503_14_gram426_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram432_run0 := by decide +kernel

private theorem box17503_14_gram432_run : box17503_14_gram426_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram432_run0 :=
  box17503_14_gram432_run0_eq

private def box17503_14_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram432_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram432_left : Option (Grid 11) := box17503_14_gram432_leftRows.map Grid.ofRows
private theorem box17503_14_gram432_left_eq : splitChild? row17503Orientation.signs box17503_14_gram432_run0 0 0 1 8 (164730420639040) false = box17503_14_gram432_left := by decide +kernel

private def box17503_14_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram432_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram432_right : Option (Grid 11) := box17503_14_gram432_rightRows.map Grid.ofRows
private theorem box17503_14_gram432_right_eq : splitChild? row17503Orientation.signs box17503_14_gram432_run0 0 0 1 8 (164730420639040) true = box17503_14_gram432_right := by decide +kernel

private def box17503_14_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram432_left.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a28582a021a0a28582a087a582a575a1a25151a821a0512050a8a081a031a3818031))).map Grid.toRows)
private def box17503_14_gram433_run0 : Option (Grid 11) := box17503_14_gram433_run0Rows.map Grid.ofRows
private theorem box17503_14_gram433_run0_eq : (box17503_14_gram432_left.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a28582a021a0a28582a087a582a575a1a25151a821a0512050a8a081a031a3818031)) = box17503_14_gram433_run0 := by decide +kernel

private def box17503_14_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram433_run0.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a28582a021a0a28582a087a582a575a1a251))).map Grid.toRows)
private def box17503_14_gram433_run8 : Option (Grid 11) := box17503_14_gram433_run8Rows.map Grid.ofRows
private theorem box17503_14_gram433_run8_eq : (box17503_14_gram433_run0.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a28582a021a0a28582a087a582a575a1a251)) = box17503_14_gram433_run8 := by decide +kernel

private def box17503_14_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram433_run8.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285))).map Grid.toRows)
private def box17503_14_gram433_run16 : Option (Grid 11) := box17503_14_gram433_run16Rows.map Grid.ofRows
private theorem box17503_14_gram433_run16_eq : (box17503_14_gram433_run8.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285)) = box17503_14_gram433_run16 := by decide +kernel

private def box17503_14_gram433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram433_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram433_run24 : Option (Grid 11) := box17503_14_gram433_run24Rows.map Grid.ofRows
private theorem box17503_14_gram433_run24_eq : (box17503_14_gram433_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram433_run24 := by decide +kernel

private theorem box17503_14_gram433_run : box17503_14_gram432_left.bind (run row17503Orientation.signs 25 0xa2858231321021a0a285823121a03210a28582a021a0a28582a087a582a575a1a25151a821a0512050a8a081a031a3818031) = box17503_14_gram433_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa2858231321021a0a285823121a03210a28582a021a0a28582a087a582a575a1a25151a821a0512050a8a081a031a3818031 box17503_14_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa2858231321021a0a285823121a03210a28582a021a0a28582a087a582a575a1a251 box17503_14_gram433_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa2858231321021a0a285823121a03210a285 box17503_14_gram433_run16_eq (box17503_14_gram433_run24_eq)))

private def box17503_14_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram433_run24 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram433_left : Option (Grid 11) := box17503_14_gram433_leftRows.map Grid.ofRows
private theorem box17503_14_gram433_left_eq : splitChild? row17503Orientation.signs box17503_14_gram433_run24 0 0 1 10 (95875114386181) false = box17503_14_gram433_left := by decide +kernel

private def box17503_14_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram433_run24 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram433_right : Option (Grid 11) := box17503_14_gram433_rightRows.map Grid.ofRows
private theorem box17503_14_gram433_right_eq : splitChild? row17503Orientation.signs box17503_14_gram433_run24 0 0 1 10 (95875114386181) true = box17503_14_gram433_right := by decide +kernel

private def box17503_14_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram433_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a25182a021a051a8729692769184718397a187a184a192a172a1a081a941))).map Grid.toRows)
private def box17503_14_gram434_run0 : Option (Grid 11) := box17503_14_gram434_run0Rows.map Grid.ofRows
private theorem box17503_14_gram434_run0_eq : (box17503_14_gram433_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a25182a021a051a8729692769184718397a187a184a192a172a1a081a941)) = box17503_14_gram434_run0 := by decide +kernel

private def box17503_14_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram434_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a25182a021a051a8729692769184))).map Grid.toRows)
private def box17503_14_gram434_run8 : Option (Grid 11) := box17503_14_gram434_run8Rows.map Grid.ofRows
private theorem box17503_14_gram434_run8_eq : (box17503_14_gram434_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a25182a021a051a8729692769184)) = box17503_14_gram434_run8 := by decide +kernel

private def box17503_14_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram434_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1))).map Grid.toRows)
private def box17503_14_gram434_run16 : Option (Grid 11) := box17503_14_gram434_run16Rows.map Grid.ofRows
private theorem box17503_14_gram434_run16_eq : (box17503_14_gram434_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1)) = box17503_14_gram434_run16 := by decide +kernel

private theorem box17503_14_gram434_run : box17503_14_gram433_left.bind (run row17503Orientation.signs 24 0x21a7219772969276a285976297a192a172a1a25182a021a051a8729692769184718397a187a184a192a172a1a081a941) = box17503_14_gram434_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a285976297a192a172a1a25182a021a051a8729692769184718397a187a184a192a172a1a081a941 box17503_14_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a285976297a192a172a1a25182a021a051a8729692769184 box17503_14_gram434_run8_eq (box17503_14_gram434_run16_eq))

def box17503_14_gram434 : Tree 11 := .close 24 0x21a7219772969276a285976297a192a172a1a25182a021a051a8729692769184718397a187a184a192a172a1a081a941
private theorem box17503_14_gram434_checked : box17503_14_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram433_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram434_run (by decide +kernel)

private def box17503_14_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram433_right.bind (run row17503Orientation.signs 8 0x8120821021a982a721a772969276a285718397a187a192a17251a941823121a0321091a851a8a28591a4718387a1a081823121a0))).map Grid.toRows)
private def box17503_14_gram435_run0 : Option (Grid 11) := box17503_14_gram435_run0Rows.map Grid.ofRows
private theorem box17503_14_gram435_run0_eq : (box17503_14_gram433_right.bind (run row17503Orientation.signs 8 0x8120821021a982a721a772969276a285718397a187a192a17251a941823121a0321091a851a8a28591a4718387a1a081823121a0)) = box17503_14_gram435_run0 := by decide +kernel

private def box17503_14_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram435_run0.bind (run row17503Orientation.signs 8 0x8120821021a982a721a772969276a285718397a187a192a17251a941823121a0321091a8))).map Grid.toRows)
private def box17503_14_gram435_run8 : Option (Grid 11) := box17503_14_gram435_run8Rows.map Grid.ofRows
private theorem box17503_14_gram435_run8_eq : (box17503_14_gram435_run0.bind (run row17503Orientation.signs 8 0x8120821021a982a721a772969276a285718397a187a192a17251a941823121a0321091a8)) = box17503_14_gram435_run8 := by decide +kernel

private def box17503_14_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram435_run8.bind (run row17503Orientation.signs 8 0x8120821021a982a721a772969276a285718397a1))).map Grid.toRows)
private def box17503_14_gram435_run16 : Option (Grid 11) := box17503_14_gram435_run16Rows.map Grid.ofRows
private theorem box17503_14_gram435_run16_eq : (box17503_14_gram435_run8.bind (run row17503Orientation.signs 8 0x8120821021a982a721a772969276a285718397a1)) = box17503_14_gram435_run16 := by decide +kernel

private def box17503_14_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram435_run16.bind (run row17503Orientation.signs 2 0x81208210))).map Grid.toRows)
private def box17503_14_gram435_run24 : Option (Grid 11) := box17503_14_gram435_run24Rows.map Grid.ofRows
private theorem box17503_14_gram435_run24_eq : (box17503_14_gram435_run16.bind (run row17503Orientation.signs 2 0x81208210)) = box17503_14_gram435_run24 := by decide +kernel

private theorem box17503_14_gram435_run : box17503_14_gram433_right.bind (run row17503Orientation.signs 26 0x8120821021a982a721a772969276a285718397a187a192a17251a941823121a0321091a851a8a28591a4718387a1a081823121a0) = box17503_14_gram435_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8120821021a982a721a772969276a285718397a187a192a17251a941823121a0321091a851a8a28591a4718387a1a081823121a0 box17503_14_gram435_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8120821021a982a721a772969276a285718397a187a192a17251a941823121a0321091a8 box17503_14_gram435_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8120821021a982a721a772969276a285718397a1 box17503_14_gram435_run16_eq (box17503_14_gram435_run24_eq)))

def box17503_14_gram435 : Tree 11 := .close 26 0x8120821021a982a721a772969276a285718397a187a192a17251a941823121a0321091a851a8a28591a4718387a1a081823121a0
private theorem box17503_14_gram435_checked : box17503_14_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram433_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram435_run (by decide +kernel)

def box17503_14_gram433 : Tree 11 := .split 25 0xa2858231321021a0a285823121a03210a28582a021a0a28582a087a582a575a1a25151a821a0512050a8a081a031a3818031 1 10 (95875114386181) box17503_14_gram434 box17503_14_gram435
private theorem box17503_14_gram433_checked : box17503_14_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram432_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram433_run box17503_14_gram433_left_eq box17503_14_gram433_right_eq box17503_14_gram434_checked box17503_14_gram435_checked

private def box17503_14_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram432_right.bind (run row17503Orientation.signs 8 0x93814381a341a041403153a891a851a87483718387a184a1a381438184318031))).map Grid.toRows)
private def box17503_14_gram436_run0 : Option (Grid 11) := box17503_14_gram436_run0Rows.map Grid.ofRows
private theorem box17503_14_gram436_run0_eq : (box17503_14_gram432_right.bind (run row17503Orientation.signs 8 0x93814381a341a041403153a891a851a87483718387a184a1a381438184318031)) = box17503_14_gram436_run0 := by decide +kernel

private def box17503_14_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram436_run0.bind (run row17503Orientation.signs 8 0x93814381a341a041403153a891a851a8))).map Grid.toRows)
private def box17503_14_gram436_run8 : Option (Grid 11) := box17503_14_gram436_run8Rows.map Grid.ofRows
private theorem box17503_14_gram436_run8_eq : (box17503_14_gram436_run0.bind (run row17503Orientation.signs 8 0x93814381a341a041403153a891a851a8)) = box17503_14_gram436_run8 := by decide +kernel

private theorem box17503_14_gram436_run : box17503_14_gram432_right.bind (run row17503Orientation.signs 16 0x93814381a341a041403153a891a851a87483718387a184a1a381438184318031) = box17503_14_gram436_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93814381a341a041403153a891a851a87483718387a184a1a381438184318031 box17503_14_gram436_run0_eq (box17503_14_gram436_run8_eq)

private def box17503_14_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram436_run8 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram436_left : Option (Grid 11) := box17503_14_gram436_leftRows.map Grid.ofRows
private theorem box17503_14_gram436_left_eq : splitChild? row17503Orientation.signs box17503_14_gram436_run8 0 0 1 10 (95875114386181) false = box17503_14_gram436_left := by decide +kernel

private def box17503_14_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram436_run8 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram436_right : Option (Grid 11) := box17503_14_gram436_rightRows.map Grid.ofRows
private theorem box17503_14_gram436_right_eq : splitChild? row17503Orientation.signs box17503_14_gram436_run8 0 0 1 10 (95875114386181) true = box17503_14_gram436_right := by decide +kernel

private def box17503_14_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram436_left.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a25151a85198954354a15198954354a121a0512053a851a850a884a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram437_run0 : Option (Grid 11) := box17503_14_gram437_run0Rows.map Grid.ofRows
private theorem box17503_14_gram437_run0_eq : (box17503_14_gram436_left.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a25151a85198954354a15198954354a121a0512053a851a850a884a1a381a081a941)) = box17503_14_gram437_run0 := by decide +kernel

private def box17503_14_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run0.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a25151a85198954354a15198954354a121a0))).map Grid.toRows)
private def box17503_14_gram437_run8 : Option (Grid 11) := box17503_14_gram437_run8Rows.map Grid.ofRows
private theorem box17503_14_gram437_run8_eq : (box17503_14_gram437_run0.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a25151a85198954354a15198954354a121a0)) = box17503_14_gram437_run8 := by decide +kernel

private def box17503_14_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run8.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a251))).map Grid.toRows)
private def box17503_14_gram437_run16 : Option (Grid 11) := box17503_14_gram437_run16Rows.map Grid.ofRows
private theorem box17503_14_gram437_run16_eq : (box17503_14_gram437_run8.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a251)) = box17503_14_gram437_run16 := by decide +kernel

private def box17503_14_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run16.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a03210))).map Grid.toRows)
private def box17503_14_gram437_run24 : Option (Grid 11) := box17503_14_gram437_run24Rows.map Grid.ofRows
private theorem box17503_14_gram437_run24_eq : (box17503_14_gram437_run16.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a03210)) = box17503_14_gram437_run24 := by decide +kernel

private def box17503_14_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run24.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a1))).map Grid.toRows)
private def box17503_14_gram437_run32 : Option (Grid 11) := box17503_14_gram437_run32Rows.map Grid.ofRows
private theorem box17503_14_gram437_run32_eq : (box17503_14_gram437_run24.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a1)) = box17503_14_gram437_run32 := by decide +kernel

private def box17503_14_gram437_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run32.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251))).map Grid.toRows)
private def box17503_14_gram437_run40 : Option (Grid 11) := box17503_14_gram437_run40Rows.map Grid.ofRows
private theorem box17503_14_gram437_run40_eq : (box17503_14_gram437_run32.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251)) = box17503_14_gram437_run40 := by decide +kernel

private def box17503_14_gram437_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run40.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210))).map Grid.toRows)
private def box17503_14_gram437_run48 : Option (Grid 11) := box17503_14_gram437_run48Rows.map Grid.ofRows
private theorem box17503_14_gram437_run48_eq : (box17503_14_gram437_run40.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210)) = box17503_14_gram437_run48 := by decide +kernel

private def box17503_14_gram437_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run48.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a1))).map Grid.toRows)
private def box17503_14_gram437_run56 : Option (Grid 11) := box17503_14_gram437_run56Rows.map Grid.ofRows
private theorem box17503_14_gram437_run56_eq : (box17503_14_gram437_run48.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a1)) = box17503_14_gram437_run56 := by decide +kernel

private def box17503_14_gram437_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run56.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a032106497))).map Grid.toRows)
private def box17503_14_gram437_run64 : Option (Grid 11) := box17503_14_gram437_run64Rows.map Grid.ofRows
private theorem box17503_14_gram437_run64_eq : (box17503_14_gram437_run56.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a032106497)) = box17503_14_gram437_run64 := by decide +kernel

private def box17503_14_gram437_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run64.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183))).map Grid.toRows)
private def box17503_14_gram437_run72 : Option (Grid 11) := box17503_14_gram437_run72Rows.map Grid.ofRows
private theorem box17503_14_gram437_run72_eq : (box17503_14_gram437_run64.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183)) = box17503_14_gram437_run72 := by decide +kernel

private def box17503_14_gram437_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run72.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a241))).map Grid.toRows)
private def box17503_14_gram437_run80 : Option (Grid 11) := box17503_14_gram437_run80Rows.map Grid.ofRows
private theorem box17503_14_gram437_run80_eq : (box17503_14_gram437_run72.bind (run row17503Orientation.signs 8 0x726464927462643292a142a17251a941a241)) = box17503_14_gram437_run80 := by decide +kernel

private def box17503_14_gram437_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram437_run80.bind (run row17503Orientation.signs 1 0x7264))).map Grid.toRows)
private def box17503_14_gram437_run88 : Option (Grid 11) := box17503_14_gram437_run88Rows.map Grid.ofRows
private theorem box17503_14_gram437_run88_eq : (box17503_14_gram437_run80.bind (run row17503Orientation.signs 1 0x7264)) = box17503_14_gram437_run88 := by decide +kernel

private theorem box17503_14_gram437_run : box17503_14_gram436_left.bind (run row17503Orientation.signs 89 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a25151a85198954354a15198954354a121a0512053a851a850a884a1a381a081a941) = box17503_14_gram437_run88 :=
  run_from_eq row17503Orientation.signs 8 81 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a25151a85198954354a15198954354a121a0512053a851a850a884a1a381a081a941 box17503_14_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 73 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a25151a85198954354a15198954354a121a0 box17503_14_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 65 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a251 box17503_14_gram437_run16_eq (run_from_eq row17503Orientation.signs 8 57 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a03210 box17503_14_gram437_run24_eq (run_from_eq row17503Orientation.signs 8 49 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a1 box17503_14_gram437_run32_eq (run_from_eq row17503Orientation.signs 8 41 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251 box17503_14_gram437_run40_eq (run_from_eq row17503Orientation.signs 8 33 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210 box17503_14_gram437_run48_eq (run_from_eq row17503Orientation.signs 8 25 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a1 box17503_14_gram437_run56_eq (run_from_eq row17503Orientation.signs 8 17 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a032106497 box17503_14_gram437_run64_eq (run_from_eq row17503Orientation.signs 8 9 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183 box17503_14_gram437_run72_eq (run_from_eq row17503Orientation.signs 8 1 0x726464927462643292a142a17251a941a241 box17503_14_gram437_run80_eq (box17503_14_gram437_run88_eq)))))))))))

def box17503_14_gram437 : Tree 11 := .close 89 0x726464927462643292a142a17251a941a2412130321032a89276427682a5a2857183824391a26372a271725121a03210649772969276427687a5a285976297a175a174a192a142a172513251823121a03210649772969276a2857183976292a17251823121a032107296927687a5a28597a175a174a192a1a2517251823121a032107183a2514251325121a087a575a1a25151a85198954354a15198954354a121a0512053a851a850a884a1a381a081a941
private theorem box17503_14_gram437_checked : box17503_14_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram436_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram437_run (by decide +kernel)

private def box17503_14_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram436_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a193814381a94121a053a891a851a8519891a47183954387a184a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram438_run0 : Option (Grid 11) := box17503_14_gram438_run0Rows.map Grid.ofRows
private theorem box17503_14_gram438_run0_eq : (box17503_14_gram436_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a193814381a94121a053a891a851a8519891a47183954387a184a154a1a381a081)) = box17503_14_gram438_run0 := by decide +kernel

private def box17503_14_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a193814381a94121a053a891a851a85198))).map Grid.toRows)
private def box17503_14_gram438_run8 : Option (Grid 11) := box17503_14_gram438_run8Rows.map Grid.ofRows
private theorem box17503_14_gram438_run8_eq : (box17503_14_gram438_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a193814381a94121a053a891a851a85198)) = box17503_14_gram438_run8 := by decide +kernel

private def box17503_14_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a1))).map Grid.toRows)
private def box17503_14_gram438_run16 : Option (Grid 11) := box17503_14_gram438_run16Rows.map Grid.ofRows
private theorem box17503_14_gram438_run16_eq : (box17503_14_gram438_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a1)) = box17503_14_gram438_run16 := by decide +kernel

private def box17503_14_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341))).map Grid.toRows)
private def box17503_14_gram438_run24 : Option (Grid 11) := box17503_14_gram438_run24Rows.map Grid.ofRows
private theorem box17503_14_gram438_run24_eq : (box17503_14_gram438_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341)) = box17503_14_gram438_run24 := by decide +kernel

private def box17503_14_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run24.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251))).map Grid.toRows)
private def box17503_14_gram438_run32 : Option (Grid 11) := box17503_14_gram438_run32Rows.map Grid.ofRows
private theorem box17503_14_gram438_run32_eq : (box17503_14_gram438_run24.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251)) = box17503_14_gram438_run32 := by decide +kernel

private def box17503_14_gram438_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run32.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1))).map Grid.toRows)
private def box17503_14_gram438_run40 : Option (Grid 11) := box17503_14_gram438_run40Rows.map Grid.ofRows
private theorem box17503_14_gram438_run40_eq : (box17503_14_gram438_run32.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1)) = box17503_14_gram438_run40 := by decide +kernel

private def box17503_14_gram438_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run40.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1))).map Grid.toRows)
private def box17503_14_gram438_run48 : Option (Grid 11) := box17503_14_gram438_run48Rows.map Grid.ofRows
private theorem box17503_14_gram438_run48_eq : (box17503_14_gram438_run40.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1)) = box17503_14_gram438_run48 := by decide +kernel

private def box17503_14_gram438_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run48.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a17251))).map Grid.toRows)
private def box17503_14_gram438_run56 : Option (Grid 11) := box17503_14_gram438_run56Rows.map Grid.ofRows
private theorem box17503_14_gram438_run56_eq : (box17503_14_gram438_run48.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a17251)) = box17503_14_gram438_run56 := by decide +kernel

private def box17503_14_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run56.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210))).map Grid.toRows)
private def box17503_14_gram438_run64 : Option (Grid 11) := box17503_14_gram438_run64Rows.map Grid.ofRows
private theorem box17503_14_gram438_run64_eq : (box17503_14_gram438_run56.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210)) = box17503_14_gram438_run64 := by decide +kernel

private def box17503_14_gram438_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram438_run64.bind (run row17503Orientation.signs 7 0x321021a932a821a77296927682a5))).map Grid.toRows)
private def box17503_14_gram438_run72 : Option (Grid 11) := box17503_14_gram438_run72Rows.map Grid.ofRows
private theorem box17503_14_gram438_run72_eq : (box17503_14_gram438_run64.bind (run row17503Orientation.signs 7 0x321021a932a821a77296927682a5)) = box17503_14_gram438_run72 := by decide +kernel

private theorem box17503_14_gram438_run : box17503_14_gram436_right.bind (run row17503Orientation.signs 79 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a193814381a94121a053a891a851a8519891a47183954387a184a154a1a381a081) = box17503_14_gram438_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a193814381a94121a053a891a851a8519891a47183954387a184a154a1a381a081 box17503_14_gram438_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a193814381a94121a053a891a851a85198 box17503_14_gram438_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a1 box17503_14_gram438_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341 box17503_14_gram438_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251 box17503_14_gram438_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1 box17503_14_gram438_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1 box17503_14_gram438_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a17251 box17503_14_gram438_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210 box17503_14_gram438_run64_eq (box17503_14_gram438_run72_eq)))))))))

def box17503_14_gram438 : Tree 11 := .close 79 0x321021a932a821a77296927682a5a285824392a172a142a1a27121a03210729692764276a285824392a142a1725121a0321072964276a285824392a142a1a251725121a032107296427675a192a1a251725121a05198729675a192a1a251425121a095a85198954354a1a251a341a041403164a95198954397a174a154a193814381a94121a053a891a851a8519891a47183954387a184a154a1a381a081
private theorem box17503_14_gram438_checked : box17503_14_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram436_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram438_run (by decide +kernel)

def box17503_14_gram436 : Tree 11 := .split 16 0x93814381a341a041403153a891a851a87483718387a184a1a381438184318031 1 10 (95875114386181) box17503_14_gram437 box17503_14_gram438
private theorem box17503_14_gram436_checked : box17503_14_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram432_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram436_run box17503_14_gram436_left_eq box17503_14_gram436_right_eq box17503_14_gram437_checked box17503_14_gram438_checked

def box17503_14_gram432 : Tree 11 := .split 1 0x91a8 1 8 (164730420639040) box17503_14_gram433 box17503_14_gram436
private theorem box17503_14_gram432_checked : box17503_14_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram426_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram432_run box17503_14_gram432_left_eq box17503_14_gram432_right_eq box17503_14_gram433_checked box17503_14_gram436_checked

def box17503_14_gram426 : Tree 11 := .split 3 0x91a451a484a1 8 10 (-139024183135517) box17503_14_gram427 box17503_14_gram432
private theorem box17503_14_gram426_checked : box17503_14_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram416_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram426_run box17503_14_gram426_left_eq box17503_14_gram426_right_eq box17503_14_gram427_checked box17503_14_gram432_checked

def box17503_14_gram416 : Tree 11 := .split 0 0x0 1 10 (89710961707705) box17503_14_gram417 box17503_14_gram426
theorem box17503_14_gram416_checked : box17503_14_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram415_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram416_run box17503_14_gram416_left_eq box17503_14_gram416_right_eq box17503_14_gram417_checked box17503_14_gram426_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
