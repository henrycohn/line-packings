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
private theorem box17503_14_gram2095_run : box17503_14_gram2094_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2094_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2094_left

private def box17503_14_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2094_left 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2095_left : Option (Grid 11) := box17503_14_gram2095_leftRows.map Grid.ofRows
private theorem box17503_14_gram2095_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2094_left 0 0 8 10 (-15741129565987) false = box17503_14_gram2095_left := by decide +kernel

private def box17503_14_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2094_left 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2095_right : Option (Grid 11) := box17503_14_gram2095_rightRows.map Grid.ofRows
private theorem box17503_14_gram2095_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2094_left 0 0 8 10 (-15741129565987) true = box17503_14_gram2095_right := by decide +kernel

private def box17503_14_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2095_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2096_run0 : Option (Grid 11) := box17503_14_gram2096_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2096_run0_eq : (box17503_14_gram2095_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2096_run0 := by decide +kernel

private theorem box17503_14_gram2096_run : box17503_14_gram2095_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_14_gram2096_run0 :=
  box17503_14_gram2096_run0_eq

private def box17503_14_gram2096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2096_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2096_left : Option (Grid 11) := box17503_14_gram2096_leftRows.map Grid.ofRows
private theorem box17503_14_gram2096_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2096_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2096_left := by decide +kernel

private def box17503_14_gram2096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2096_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2096_right : Option (Grid 11) := box17503_14_gram2096_rightRows.map Grid.ofRows
private theorem box17503_14_gram2096_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2096_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2096_right := by decide +kernel

private def box17503_14_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2096_left.bind (run row17503Orientation.signs 8 0xa2512130328582a0a251213032859183938184a082a04081a2512130328591849183938184a082a070a8918387a14081a25153a851a887a384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2097_run0 : Option (Grid 11) := box17503_14_gram2097_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2097_run0_eq : (box17503_14_gram2096_left.bind (run row17503Orientation.signs 8 0xa2512130328582a0a251213032859183938184a082a04081a2512130328591849183938184a082a070a8918387a14081a25153a851a887a384a1a381a0818031)) = box17503_14_gram2097_run0 := by decide +kernel

private def box17503_14_gram2097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2097_run0.bind (run row17503Orientation.signs 8 0xa2512130328582a0a251213032859183938184a082a04081a2512130328591849183938184a082a070a8918387a14081))).map Grid.toRows)
private def box17503_14_gram2097_run8 : Option (Grid 11) := box17503_14_gram2097_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2097_run8_eq : (box17503_14_gram2097_run0.bind (run row17503Orientation.signs 8 0xa2512130328582a0a251213032859183938184a082a04081a2512130328591849183938184a082a070a8918387a14081)) = box17503_14_gram2097_run8 := by decide +kernel

private def box17503_14_gram2097_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2097_run8.bind (run row17503Orientation.signs 8 0xa2512130328582a0a251213032859183938184a082a04081a251213032859184))).map Grid.toRows)
private def box17503_14_gram2097_run16 : Option (Grid 11) := box17503_14_gram2097_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2097_run16_eq : (box17503_14_gram2097_run8.bind (run row17503Orientation.signs 8 0xa2512130328582a0a251213032859183938184a082a04081a251213032859184)) = box17503_14_gram2097_run16 := by decide +kernel

private def box17503_14_gram2097_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2097_run16.bind (run row17503Orientation.signs 8 0xa2512130328582a0a251213032859183))).map Grid.toRows)
private def box17503_14_gram2097_run24 : Option (Grid 11) := box17503_14_gram2097_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2097_run24_eq : (box17503_14_gram2097_run16.bind (run row17503Orientation.signs 8 0xa2512130328582a0a251213032859183)) = box17503_14_gram2097_run24 := by decide +kernel

private theorem box17503_14_gram2097_run : box17503_14_gram2096_left.bind (run row17503Orientation.signs 32 0xa2512130328582a0a251213032859183938184a082a04081a2512130328591849183938184a082a070a8918387a14081a25153a851a887a384a1a381a0818031) = box17503_14_gram2097_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa2512130328582a0a251213032859183938184a082a04081a2512130328591849183938184a082a070a8918387a14081a25153a851a887a384a1a381a0818031 box17503_14_gram2097_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa2512130328582a0a251213032859183938184a082a04081a2512130328591849183938184a082a070a8918387a14081 box17503_14_gram2097_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa2512130328582a0a251213032859183938184a082a04081a251213032859184 box17503_14_gram2097_run16_eq (box17503_14_gram2097_run24_eq)))

private def box17503_14_gram2097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2097_run24 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2097_left : Option (Grid 11) := box17503_14_gram2097_leftRows.map Grid.ofRows
private theorem box17503_14_gram2097_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2097_run24 0 0 1 10 (132860030457040) false = box17503_14_gram2097_left := by decide +kernel

private def box17503_14_gram2097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2097_run24 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2097_right : Option (Grid 11) := box17503_14_gram2097_rightRows.map Grid.ofRows
private theorem box17503_14_gram2097_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2097_run24 0 0 1 10 (132860030457040) true = box17503_14_gram2097_right := by decide +kernel

private def box17503_14_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2097_left.bind (run row17503Orientation.signs 8 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130328591849781a25182a0723053a871a851a870a8a08787a184a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2098_run0 : Option (Grid 11) := box17503_14_gram2098_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2098_run0_eq : (box17503_14_gram2097_left.bind (run row17503Orientation.signs 8 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130328591849781a25182a0723053a871a851a870a8a08787a184a1a381a081a251)) = box17503_14_gram2098_run0 := by decide +kernel

private def box17503_14_gram2098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2098_run0.bind (run row17503Orientation.signs 8 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130328591849781a25182a0723053a871a8))).map Grid.toRows)
private def box17503_14_gram2098_run8 : Option (Grid 11) := box17503_14_gram2098_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2098_run8_eq : (box17503_14_gram2098_run0.bind (run row17503Orientation.signs 8 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130328591849781a25182a0723053a871a8)) = box17503_14_gram2098_run8 := by decide +kernel

private def box17503_14_gram2098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2098_run8.bind (run row17503Orientation.signs 8 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130))).map Grid.toRows)
private def box17503_14_gram2098_run16 : Option (Grid 11) := box17503_14_gram2098_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2098_run16_eq : (box17503_14_gram2098_run8.bind (run row17503Orientation.signs 8 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130)) = box17503_14_gram2098_run16 := by decide +kernel

private def box17503_14_gram2098_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2098_run16.bind (run row17503Orientation.signs 8 0x40989076607297629781923132a021a02130))).map Grid.toRows)
private def box17503_14_gram2098_run24 : Option (Grid 11) := box17503_14_gram2098_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2098_run24_eq : (box17503_14_gram2098_run16.bind (run row17503Orientation.signs 8 0x40989076607297629781923132a021a02130)) = box17503_14_gram2098_run24 := by decide +kernel

private def box17503_14_gram2098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2098_run24.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram2098_run32 : Option (Grid 11) := box17503_14_gram2098_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2098_run32_eq : (box17503_14_gram2098_run24.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram2098_run32 := by decide +kernel

private theorem box17503_14_gram2098_run : box17503_14_gram2097_left.bind (run row17503Orientation.signs 33 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130328591849781a25182a0723053a871a851a870a8a08787a184a1a381a081a251) = box17503_14_gram2098_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130328591849781a25182a0723053a871a851a870a8a08787a184a1a381a081a251 box17503_14_gram2098_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130328591849781a25182a0723053a871a8 box17503_14_gram2098_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130 box17503_14_gram2098_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x40989076607297629781923132a021a02130 box17503_14_gram2098_run24_eq (box17503_14_gram2098_run32_eq))))

def box17503_14_gram2098 : Tree 11 := .close 33 0x40989076607297629781923132a021a02130729692769184a251923184a032a02130328591849781a25182a0723053a871a851a870a8a08787a184a1a381a081a251
private theorem box17503_14_gram2098_checked : box17503_14_gram2098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2097_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2098_run (by decide +kernel)

private def box17503_14_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2097_right.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285918491839381a25184a082a0213053a851a83285918484a140a1a381a04182a0))).map Grid.toRows)
private def box17503_14_gram2099_run0 : Option (Grid 11) := box17503_14_gram2099_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2099_run0_eq : (box17503_14_gram2097_right.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285918491839381a25184a082a0213053a851a83285918484a140a1a381a04182a0)) = box17503_14_gram2099_run0 := by decide +kernel

private def box17503_14_gram2099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2099_run0.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285918491839381a25184a082a0213053a8))).map Grid.toRows)
private def box17503_14_gram2099_run8 : Option (Grid 11) := box17503_14_gram2099_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2099_run8_eq : (box17503_14_gram2099_run0.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285918491839381a25184a082a0213053a8)) = box17503_14_gram2099_run8 := by decide +kernel

private def box17503_14_gram2099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2099_run8.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285))).map Grid.toRows)
private def box17503_14_gram2099_run16 : Option (Grid 11) := box17503_14_gram2099_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2099_run16_eq : (box17503_14_gram2099_run8.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285)) = box17503_14_gram2099_run16 := by decide +kernel

private def box17503_14_gram2099_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2099_run16.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a0))).map Grid.toRows)
private def box17503_14_gram2099_run24 : Option (Grid 11) := box17503_14_gram2099_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2099_run24_eq : (box17503_14_gram2099_run16.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a0)) = box17503_14_gram2099_run24 := by decide +kernel

private def box17503_14_gram2099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2099_run24.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a0))).map Grid.toRows)
private def box17503_14_gram2099_run32 : Option (Grid 11) := box17503_14_gram2099_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2099_run32_eq : (box17503_14_gram2099_run24.bind (run row17503Orientation.signs 8 0x409880949062923132a0213060729381a25132a0)) = box17503_14_gram2099_run32 := by decide +kernel

private def box17503_14_gram2099_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2099_run32.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_14_gram2099_run40 : Option (Grid 11) := box17503_14_gram2099_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2099_run40_eq : (box17503_14_gram2099_run32.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_14_gram2099_run40 := by decide +kernel

private theorem box17503_14_gram2099_run : box17503_14_gram2097_right.bind (run row17503Orientation.signs 42 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285918491839381a25184a082a0213053a851a83285918484a140a1a381a04182a0) = box17503_14_gram2099_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285918491839381a25184a082a0213053a851a83285918484a140a1a381a04182a0 box17503_14_gram2099_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285918491839381a25184a082a0213053a8 box17503_14_gram2099_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285 box17503_14_gram2099_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a0 box17503_14_gram2099_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x409880949062923132a0213060729381a25132a0 box17503_14_gram2099_run32_eq (box17503_14_gram2099_run40_eq)))))

def box17503_14_gram2099 : Tree 11 := .close 42 0x409880949062923132a0213060729381a25132a021307296918397819381a251923132a02130328591839381a25182a021303285918491839381a25184a082a0213053a851a83285918484a140a1a381a04182a0
private theorem box17503_14_gram2099_checked : box17503_14_gram2099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2097_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2099_run (by decide +kernel)

def box17503_14_gram2097 : Tree 11 := .split 32 0xa2512130328582a0a251213032859183938184a082a04081a2512130328591849183938184a082a070a8918387a14081a25153a851a887a384a1a381a0818031 1 10 (132860030457040) box17503_14_gram2098 box17503_14_gram2099
private theorem box17503_14_gram2097_checked : box17503_14_gram2097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2096_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2097_run box17503_14_gram2097_left_eq box17503_14_gram2097_right_eq box17503_14_gram2098_checked box17503_14_gram2099_checked

private def box17503_14_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2096_right.bind (run row17503Orientation.signs 4 0x87a3a38193818031))).map Grid.toRows)
private def box17503_14_gram2100_run0 : Option (Grid 11) := box17503_14_gram2100_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2100_run0_eq : (box17503_14_gram2096_right.bind (run row17503Orientation.signs 4 0x87a3a38193818031)) = box17503_14_gram2100_run0 := by decide +kernel

private theorem box17503_14_gram2100_run : box17503_14_gram2096_right.bind (run row17503Orientation.signs 4 0x87a3a38193818031) = box17503_14_gram2100_run0 :=
  box17503_14_gram2100_run0_eq

private def box17503_14_gram2100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2100_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2100_left : Option (Grid 11) := box17503_14_gram2100_leftRows.map Grid.ofRows
private theorem box17503_14_gram2100_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2100_run0 0 0 1 10 (132860030457040) false = box17503_14_gram2100_left := by decide +kernel

private def box17503_14_gram2100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2100_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2100_right : Option (Grid 11) := box17503_14_gram2100_rightRows.map Grid.ofRows
private theorem box17503_14_gram2100_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2100_run0 0 0 1 10 (132860030457040) true = box17503_14_gram2100_right := by decide +kernel

private def box17503_14_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2100_left.bind (run row17503Orientation.signs 8 0x93a832544251a941213032549183425193a854a14381a94153a851a89184918387a184a1a381))).map Grid.toRows)
private def box17503_14_gram2101_run0 : Option (Grid 11) := box17503_14_gram2101_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2101_run0_eq : (box17503_14_gram2100_left.bind (run row17503Orientation.signs 8 0x93a832544251a941213032549183425193a854a14381a94153a851a89184918387a184a1a381)) = box17503_14_gram2101_run0 := by decide +kernel

private def box17503_14_gram2101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2101_run0.bind (run row17503Orientation.signs 8 0x93a832544251a941213032549183425193a854a14381))).map Grid.toRows)
private def box17503_14_gram2101_run8 : Option (Grid 11) := box17503_14_gram2101_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2101_run8_eq : (box17503_14_gram2101_run0.bind (run row17503Orientation.signs 8 0x93a832544251a941213032549183425193a854a14381)) = box17503_14_gram2101_run8 := by decide +kernel

private def box17503_14_gram2101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2101_run8.bind (run row17503Orientation.signs 3 0x93a832544251))).map Grid.toRows)
private def box17503_14_gram2101_run16 : Option (Grid 11) := box17503_14_gram2101_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2101_run16_eq : (box17503_14_gram2101_run8.bind (run row17503Orientation.signs 3 0x93a832544251)) = box17503_14_gram2101_run16 := by decide +kernel

private theorem box17503_14_gram2101_run : box17503_14_gram2100_left.bind (run row17503Orientation.signs 19 0x93a832544251a941213032549183425193a854a14381a94153a851a89184918387a184a1a381) = box17503_14_gram2101_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a832544251a941213032549183425193a854a14381a94153a851a89184918387a184a1a381 box17503_14_gram2101_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a832544251a941213032549183425193a854a14381 box17503_14_gram2101_run8_eq (box17503_14_gram2101_run16_eq))

private def box17503_14_gram2101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2101_run16 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2101_left : Option (Grid 11) := box17503_14_gram2101_leftRows.map Grid.ofRows
private theorem box17503_14_gram2101_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2101_run16 0 0 8 10 (-21905282244464) false = box17503_14_gram2101_left := by decide +kernel

private def box17503_14_gram2101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2101_run16 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2101_right : Option (Grid 11) := box17503_14_gram2101_rightRows.map Grid.ofRows
private theorem box17503_14_gram2101_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2101_run16 0 0 8 10 (-21905282244464) true = box17503_14_gram2101_right := by decide +kernel

private def box17503_14_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2101_left.bind (run row17503Orientation.signs 8 0x809490629285607282a07296a285928582a097a8954354a14381a251a941213053a851a870a8a2859184918384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2102_run0 : Option (Grid 11) := box17503_14_gram2102_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2102_run0_eq : (box17503_14_gram2101_left.bind (run row17503Orientation.signs 8 0x809490629285607282a07296a285928582a097a8954354a14381a251a941213053a851a870a8a2859184918384a140a1a381a081)) = box17503_14_gram2102_run0 := by decide +kernel

private def box17503_14_gram2102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2102_run0.bind (run row17503Orientation.signs 8 0x809490629285607282a07296a285928582a097a8954354a14381a251a941213053a851a8))).map Grid.toRows)
private def box17503_14_gram2102_run8 : Option (Grid 11) := box17503_14_gram2102_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2102_run8_eq : (box17503_14_gram2102_run0.bind (run row17503Orientation.signs 8 0x809490629285607282a07296a285928582a097a8954354a14381a251a941213053a851a8)) = box17503_14_gram2102_run8 := by decide +kernel

private def box17503_14_gram2102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2102_run8.bind (run row17503Orientation.signs 8 0x809490629285607282a07296a285928582a097a8))).map Grid.toRows)
private def box17503_14_gram2102_run16 : Option (Grid 11) := box17503_14_gram2102_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2102_run16_eq : (box17503_14_gram2102_run8.bind (run row17503Orientation.signs 8 0x809490629285607282a07296a285928582a097a8)) = box17503_14_gram2102_run16 := by decide +kernel

private def box17503_14_gram2102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2102_run16.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_14_gram2102_run24 : Option (Grid 11) := box17503_14_gram2102_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2102_run24_eq : (box17503_14_gram2102_run16.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_14_gram2102_run24 := by decide +kernel

private theorem box17503_14_gram2102_run : box17503_14_gram2101_left.bind (run row17503Orientation.signs 26 0x809490629285607282a07296a285928582a097a8954354a14381a251a941213053a851a870a8a2859184918384a140a1a381a081) = box17503_14_gram2102_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490629285607282a07296a285928582a097a8954354a14381a251a941213053a851a870a8a2859184918384a140a1a381a081 box17503_14_gram2102_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490629285607282a07296a285928582a097a8954354a14381a251a941213053a851a8 box17503_14_gram2102_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490629285607282a07296a285928582a097a8 box17503_14_gram2102_run16_eq (box17503_14_gram2102_run24_eq)))

def box17503_14_gram2102 : Tree 11 := .close 26 0x809490629285607282a07296a285928582a097a8954354a14381a251a941213053a851a870a8a2859184918384a140a1a381a081
private theorem box17503_14_gram2102_checked : box17503_14_gram2102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2101_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2102_run (by decide +kernel)

private def box17503_14_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2101_right.bind (run row17503Orientation.signs 8 0x4310409890624051923121303254605454a165714251405175a853a871a851a850a84398918487a184a1a381a08121306120))).map Grid.toRows)
private def box17503_14_gram2103_run0 : Option (Grid 11) := box17503_14_gram2103_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2103_run0_eq : (box17503_14_gram2101_right.bind (run row17503Orientation.signs 8 0x4310409890624051923121303254605454a165714251405175a853a871a851a850a84398918487a184a1a381a08121306120)) = box17503_14_gram2103_run0 := by decide +kernel

private def box17503_14_gram2103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2103_run0.bind (run row17503Orientation.signs 8 0x4310409890624051923121303254605454a165714251405175a853a871a851a850a8))).map Grid.toRows)
private def box17503_14_gram2103_run8 : Option (Grid 11) := box17503_14_gram2103_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2103_run8_eq : (box17503_14_gram2103_run0.bind (run row17503Orientation.signs 8 0x4310409890624051923121303254605454a165714251405175a853a871a851a850a8)) = box17503_14_gram2103_run8 := by decide +kernel

private def box17503_14_gram2103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2103_run8.bind (run row17503Orientation.signs 8 0x4310409890624051923121303254605454a1))).map Grid.toRows)
private def box17503_14_gram2103_run16 : Option (Grid 11) := box17503_14_gram2103_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2103_run16_eq : (box17503_14_gram2103_run8.bind (run row17503Orientation.signs 8 0x4310409890624051923121303254605454a1)) = box17503_14_gram2103_run16 := by decide +kernel

private def box17503_14_gram2103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2103_run16.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_14_gram2103_run24 : Option (Grid 11) := box17503_14_gram2103_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2103_run24_eq : (box17503_14_gram2103_run16.bind (run row17503Orientation.signs 1 0x4310)) = box17503_14_gram2103_run24 := by decide +kernel

private theorem box17503_14_gram2103_run : box17503_14_gram2101_right.bind (run row17503Orientation.signs 25 0x4310409890624051923121303254605454a165714251405175a853a871a851a850a84398918487a184a1a381a08121306120) = box17503_14_gram2103_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4310409890624051923121303254605454a165714251405175a853a871a851a850a84398918487a184a1a381a08121306120 box17503_14_gram2103_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4310409890624051923121303254605454a165714251405175a853a871a851a850a8 box17503_14_gram2103_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4310409890624051923121303254605454a1 box17503_14_gram2103_run16_eq (box17503_14_gram2103_run24_eq)))

def box17503_14_gram2103 : Tree 11 := .close 25 0x4310409890624051923121303254605454a165714251405175a853a871a851a850a84398918487a184a1a381a08121306120
private theorem box17503_14_gram2103_checked : box17503_14_gram2103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2101_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2103_run (by decide +kernel)

def box17503_14_gram2101 : Tree 11 := .split 19 0x93a832544251a941213032549183425193a854a14381a94153a851a89184918387a184a1a381 8 10 (-21905282244464) box17503_14_gram2102 box17503_14_gram2103
private theorem box17503_14_gram2101_checked : box17503_14_gram2101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2100_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2101_run box17503_14_gram2101_left_eq box17503_14_gram2101_right_eq box17503_14_gram2102_checked box17503_14_gram2103_checked

private def box17503_14_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2100_right.bind (run row17503Orientation.signs 8 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1))).map Grid.toRows)
private def box17503_14_gram2104_run0 : Option (Grid 11) := box17503_14_gram2104_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2104_run0_eq : (box17503_14_gram2100_right.bind (run row17503Orientation.signs 8 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1)) = box17503_14_gram2104_run0 := by decide +kernel

private def box17503_14_gram2104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2104_run0.bind (run row17503Orientation.signs 7 0x93a8a941213032549183425193a8))).map Grid.toRows)
private def box17503_14_gram2104_run8 : Option (Grid 11) := box17503_14_gram2104_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2104_run8_eq : (box17503_14_gram2104_run0.bind (run row17503Orientation.signs 7 0x93a8a941213032549183425193a8)) = box17503_14_gram2104_run8 := by decide +kernel

private theorem box17503_14_gram2104_run : box17503_14_gram2100_right.bind (run row17503Orientation.signs 15 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1) = box17503_14_gram2104_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1 box17503_14_gram2104_run0_eq (box17503_14_gram2104_run8_eq)

private def box17503_14_gram2104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2104_run8 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2104_left : Option (Grid 11) := box17503_14_gram2104_leftRows.map Grid.ofRows
private theorem box17503_14_gram2104_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2104_run8 0 0 8 10 (-21905282244464) false = box17503_14_gram2104_left := by decide +kernel

private def box17503_14_gram2104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2104_run8 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2104_right : Option (Grid 11) := box17503_14_gram2104_rightRows.map Grid.ofRows
private theorem box17503_14_gram2104_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2104_run8 0 0 8 10 (-21905282244464) true = box17503_14_gram2104_right := by decide +kernel

private def box17503_14_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2104_left.bind (run row17503Orientation.signs 8 0x8094906290a89285607282a07296a285928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2105_run0 : Option (Grid 11) := box17503_14_gram2105_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2105_run0_eq : (box17503_14_gram2104_left.bind (run row17503Orientation.signs 8 0x8094906290a89285607282a07296a285928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081)) = box17503_14_gram2105_run0 := by decide +kernel

private def box17503_14_gram2105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2105_run0.bind (run row17503Orientation.signs 8 0x8094906290a89285607282a07296a285928582a097a8954354a14381a251a941215053a851a870a850a8))).map Grid.toRows)
private def box17503_14_gram2105_run8 : Option (Grid 11) := box17503_14_gram2105_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2105_run8_eq : (box17503_14_gram2105_run0.bind (run row17503Orientation.signs 8 0x8094906290a89285607282a07296a285928582a097a8954354a14381a251a941215053a851a870a850a8)) = box17503_14_gram2105_run8 := by decide +kernel

private def box17503_14_gram2105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2105_run8.bind (run row17503Orientation.signs 8 0x8094906290a89285607282a07296a285928582a097a8954354a1))).map Grid.toRows)
private def box17503_14_gram2105_run16 : Option (Grid 11) := box17503_14_gram2105_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2105_run16_eq : (box17503_14_gram2105_run8.bind (run row17503Orientation.signs 8 0x8094906290a89285607282a07296a285928582a097a8954354a1)) = box17503_14_gram2105_run16 := by decide +kernel

private def box17503_14_gram2105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2105_run16.bind (run row17503Orientation.signs 5 0x8094906290a892856072))).map Grid.toRows)
private def box17503_14_gram2105_run24 : Option (Grid 11) := box17503_14_gram2105_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2105_run24_eq : (box17503_14_gram2105_run16.bind (run row17503Orientation.signs 5 0x8094906290a892856072)) = box17503_14_gram2105_run24 := by decide +kernel

private theorem box17503_14_gram2105_run : box17503_14_gram2104_left.bind (run row17503Orientation.signs 29 0x8094906290a89285607282a07296a285928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081) = box17503_14_gram2105_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094906290a89285607282a07296a285928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081 box17503_14_gram2105_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094906290a89285607282a07296a285928582a097a8954354a14381a251a941215053a851a870a850a8 box17503_14_gram2105_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094906290a89285607282a07296a285928582a097a8954354a1 box17503_14_gram2105_run16_eq (box17503_14_gram2105_run24_eq)))

def box17503_14_gram2105 : Tree 11 := .close 29 0x8094906290a89285607282a07296a285928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081
private theorem box17503_14_gram2105_checked : box17503_14_gram2105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2104_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2105_run (by decide +kernel)

private def box17503_14_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2104_right.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1657142514051a94195a875a853a851a850a84398918487a184a1a381a0816120))).map Grid.toRows)
private def box17503_14_gram2106_run0 : Option (Grid 11) := box17503_14_gram2106_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2106_run0_eq : (box17503_14_gram2104_right.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1657142514051a94195a875a853a851a850a84398918487a184a1a381a0816120)) = box17503_14_gram2106_run0 := by decide +kernel

private def box17503_14_gram2106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2106_run0.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1657142514051a94195a875a853a851a8))).map Grid.toRows)
private def box17503_14_gram2106_run8 : Option (Grid 11) := box17503_14_gram2106_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2106_run8_eq : (box17503_14_gram2106_run0.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1657142514051a94195a875a853a851a8)) = box17503_14_gram2106_run8 := by decide +kernel

private def box17503_14_gram2106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2106_run8.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1))).map Grid.toRows)
private def box17503_14_gram2106_run16 : Option (Grid 11) := box17503_14_gram2106_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2106_run16_eq : (box17503_14_gram2106_run8.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1)) = box17503_14_gram2106_run16 := by decide +kernel

private def box17503_14_gram2106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2106_run16.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231))).map Grid.toRows)
private def box17503_14_gram2106_run24 : Option (Grid 11) := box17503_14_gram2106_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2106_run24_eq : (box17503_14_gram2106_run16.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231)) = box17503_14_gram2106_run24 := by decide +kernel

private def box17503_14_gram2106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2106_run24.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8))).map Grid.toRows)
private def box17503_14_gram2106_run32 : Option (Grid 11) := box17503_14_gram2106_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2106_run32_eq : (box17503_14_gram2106_run24.bind (run row17503Orientation.signs 8 0x8094906240a192519541a04184909580918090a8)) = box17503_14_gram2106_run32 := by decide +kernel

private def box17503_14_gram2106_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2106_run32.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_14_gram2106_run40 : Option (Grid 11) := box17503_14_gram2106_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2106_run40_eq : (box17503_14_gram2106_run32.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_14_gram2106_run40 := by decide +kernel

private theorem box17503_14_gram2106_run : box17503_14_gram2104_right.bind (run row17503Orientation.signs 42 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1657142514051a94195a875a853a851a850a84398918487a184a1a381a0816120) = box17503_14_gram2106_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1657142514051a94195a875a853a851a850a84398918487a184a1a381a0816120 box17503_14_gram2106_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1657142514051a94195a875a853a851a8 box17503_14_gram2106_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1 box17503_14_gram2106_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231 box17503_14_gram2106_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8094906240a192519541a04184909580918090a8 box17503_14_gram2106_run32_eq (box17503_14_gram2106_run40_eq)))))

def box17503_14_gram2106 : Tree 11 := .close 42 0x8094906240a192519541a04184909580918090a8409860549183906292514051a9419231213093a890a8325460549183954354a1657142514051a94195a875a853a851a850a84398918487a184a1a381a0816120
private theorem box17503_14_gram2106_checked : box17503_14_gram2106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2104_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2106_run (by decide +kernel)

def box17503_14_gram2104 : Tree 11 := .split 15 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1 8 10 (-21905282244464) box17503_14_gram2105 box17503_14_gram2106
private theorem box17503_14_gram2104_checked : box17503_14_gram2104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2100_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2104_run box17503_14_gram2104_left_eq box17503_14_gram2104_right_eq box17503_14_gram2105_checked box17503_14_gram2106_checked

def box17503_14_gram2100 : Tree 11 := .split 4 0x87a3a38193818031 1 10 (132860030457040) box17503_14_gram2101 box17503_14_gram2104
private theorem box17503_14_gram2100_checked : box17503_14_gram2100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2096_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2100_run box17503_14_gram2100_left_eq box17503_14_gram2100_right_eq box17503_14_gram2101_checked box17503_14_gram2104_checked

def box17503_14_gram2096 : Tree 11 := .split 1 0xa285 1 8 (164730420639040) box17503_14_gram2097 box17503_14_gram2100
private theorem box17503_14_gram2096_checked : box17503_14_gram2096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2095_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2096_run box17503_14_gram2096_left_eq box17503_14_gram2096_right_eq box17503_14_gram2097_checked box17503_14_gram2100_checked

private def box17503_14_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2095_right.bind (run row17503Orientation.signs 8 0x6571a25175a853a851a8a28584a1a381))).map Grid.toRows)
private def box17503_14_gram2107_run0 : Option (Grid 11) := box17503_14_gram2107_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2107_run0_eq : (box17503_14_gram2095_right.bind (run row17503Orientation.signs 8 0x6571a25175a853a851a8a28584a1a381)) = box17503_14_gram2107_run0 := by decide +kernel

private theorem box17503_14_gram2107_run : box17503_14_gram2095_right.bind (run row17503Orientation.signs 8 0x6571a25175a853a851a8a28584a1a381) = box17503_14_gram2107_run0 :=
  box17503_14_gram2107_run0_eq

private def box17503_14_gram2107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2107_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2107_left : Option (Grid 11) := box17503_14_gram2107_leftRows.map Grid.ofRows
private theorem box17503_14_gram2107_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2107_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2107_left := by decide +kernel

private def box17503_14_gram2107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2107_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2107_right : Option (Grid 11) := box17503_14_gram2107_rightRows.map Grid.ofRows
private theorem box17503_14_gram2107_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2107_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2107_right := by decide +kernel

private def box17503_14_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2107_left.bind (run row17503Orientation.signs 8 0x8094906260519231903121306120321060a8619886949381657184a021a06450213075a854a850a832a5918487a384a1a381a08140818031))).map Grid.toRows)
private def box17503_14_gram2108_run0 : Option (Grid 11) := box17503_14_gram2108_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2108_run0_eq : (box17503_14_gram2107_left.bind (run row17503Orientation.signs 8 0x8094906260519231903121306120321060a8619886949381657184a021a06450213075a854a850a832a5918487a384a1a381a08140818031)) = box17503_14_gram2108_run0 := by decide +kernel

private def box17503_14_gram2108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2108_run0.bind (run row17503Orientation.signs 8 0x8094906260519231903121306120321060a8619886949381657184a021a06450213075a854a850a8))).map Grid.toRows)
private def box17503_14_gram2108_run8 : Option (Grid 11) := box17503_14_gram2108_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2108_run8_eq : (box17503_14_gram2108_run0.bind (run row17503Orientation.signs 8 0x8094906260519231903121306120321060a8619886949381657184a021a06450213075a854a850a8)) = box17503_14_gram2108_run8 := by decide +kernel

private def box17503_14_gram2108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2108_run8.bind (run row17503Orientation.signs 8 0x8094906260519231903121306120321060a8619886949381))).map Grid.toRows)
private def box17503_14_gram2108_run16 : Option (Grid 11) := box17503_14_gram2108_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2108_run16_eq : (box17503_14_gram2108_run8.bind (run row17503Orientation.signs 8 0x8094906260519231903121306120321060a8619886949381)) = box17503_14_gram2108_run16 := by decide +kernel

private def box17503_14_gram2108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2108_run16.bind (run row17503Orientation.signs 4 0x8094906260519231))).map Grid.toRows)
private def box17503_14_gram2108_run24 : Option (Grid 11) := box17503_14_gram2108_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2108_run24_eq : (box17503_14_gram2108_run16.bind (run row17503Orientation.signs 4 0x8094906260519231)) = box17503_14_gram2108_run24 := by decide +kernel

private theorem box17503_14_gram2108_run : box17503_14_gram2107_left.bind (run row17503Orientation.signs 28 0x8094906260519231903121306120321060a8619886949381657184a021a06450213075a854a850a832a5918487a384a1a381a08140818031) = box17503_14_gram2108_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094906260519231903121306120321060a8619886949381657184a021a06450213075a854a850a832a5918487a384a1a381a08140818031 box17503_14_gram2108_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094906260519231903121306120321060a8619886949381657184a021a06450213075a854a850a8 box17503_14_gram2108_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094906260519231903121306120321060a8619886949381 box17503_14_gram2108_run16_eq (box17503_14_gram2108_run24_eq)))

def box17503_14_gram2108 : Tree 11 := .close 28 0x8094906260519231903121306120321060a8619886949381657184a021a06450213075a854a850a832a5918487a384a1a381a08140818031
private theorem box17503_14_gram2108_checked : box17503_14_gram2108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2107_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2108_run (by decide +kernel)

private def box17503_14_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2107_right.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941213075a853a851a850a832a56194918487a3918384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2109_run0 : Option (Grid 11) := box17503_14_gram2109_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2109_run0_eq : (box17503_14_gram2107_right.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941213075a853a851a850a832a56194918487a3918384a1a38193814381a0818031)) = box17503_14_gram2109_run0 := by decide +kernel

private def box17503_14_gram2109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2109_run0.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941213075a853a851a850a832a561949184))).map Grid.toRows)
private def box17503_14_gram2109_run8 : Option (Grid 11) := box17503_14_gram2109_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2109_run8_eq : (box17503_14_gram2109_run0.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941213075a853a851a850a832a561949184)) = box17503_14_gram2109_run8 := by decide +kernel

private def box17503_14_gram2109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2109_run8.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941))).map Grid.toRows)
private def box17503_14_gram2109_run16 : Option (Grid 11) := box17503_14_gram2109_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2109_run16_eq : (box17503_14_gram2109_run8.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941)) = box17503_14_gram2109_run16 := by decide +kernel

private def box17503_14_gram2109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2109_run16.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a8))).map Grid.toRows)
private def box17503_14_gram2109_run24 : Option (Grid 11) := box17503_14_gram2109_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2109_run24_eq : (box17503_14_gram2109_run16.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a8)) = box17503_14_gram2109_run24 := by decide +kernel

private def box17503_14_gram2109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2109_run24.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a8429686946571))).map Grid.toRows)
private def box17503_14_gram2109_run32 : Option (Grid 11) := box17503_14_gram2109_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2109_run32_eq : (box17503_14_gram2109_run24.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a8429686946571)) = box17503_14_gram2109_run32 := by decide +kernel

private def box17503_14_gram2109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2109_run32.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183))).map Grid.toRows)
private def box17503_14_gram2109_run40 : Option (Grid 11) := box17503_14_gram2109_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2109_run40_eq : (box17503_14_gram2109_run32.bind (run row17503Orientation.signs 8 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183)) = box17503_14_gram2109_run40 := by decide +kernel

private def box17503_14_gram2109_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2109_run40.bind (run row17503Orientation.signs 7 0xa941a980918090a891a49062a941))).map Grid.toRows)
private def box17503_14_gram2109_run48 : Option (Grid 11) := box17503_14_gram2109_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2109_run48_eq : (box17503_14_gram2109_run40.bind (run row17503Orientation.signs 7 0xa941a980918090a891a49062a941)) = box17503_14_gram2109_run48 := by decide +kernel

private theorem box17503_14_gram2109_run : box17503_14_gram2107_right.bind (run row17503Orientation.signs 55 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941213075a853a851a850a832a56194918487a3918384a1a38193814381a0818031) = box17503_14_gram2109_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941213075a853a851a850a832a56194918487a3918384a1a38193814381a0818031 box17503_14_gram2109_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941213075a853a851a850a832a561949184 box17503_14_gram2109_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941 box17503_14_gram2109_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a8 box17503_14_gram2109_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a8429686946571 box17503_14_gram2109_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183 box17503_14_gram2109_run40_eq (box17503_14_gram2109_run48_eq))))))

def box17503_14_gram2109 : Tree 11 := .close 55 0xa941a980918090a891a49062a9419231a9803240213060a8429686949183906292316450324060a842968694657142519231903164502130612075a893a832a5605287a154a140816571a251a941213075a853a851a850a832a56194918487a3918384a1a38193814381a0818031
private theorem box17503_14_gram2109_checked : box17503_14_gram2109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2107_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2109_run (by decide +kernel)

def box17503_14_gram2107 : Tree 11 := .split 8 0x6571a25175a853a851a8a28584a1a381 1 8 (164730420639040) box17503_14_gram2108 box17503_14_gram2109
private theorem box17503_14_gram2107_checked : box17503_14_gram2107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2095_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2107_run box17503_14_gram2107_left_eq box17503_14_gram2107_right_eq box17503_14_gram2108_checked box17503_14_gram2109_checked

def box17503_14_gram2095 : Tree 11 := .split 0 0x0 8 10 (-15741129565987) box17503_14_gram2096 box17503_14_gram2107
theorem box17503_14_gram2095_checked : box17503_14_gram2095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2094_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2095_run box17503_14_gram2095_left_eq box17503_14_gram2095_right_eq box17503_14_gram2096_checked box17503_14_gram2107_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
