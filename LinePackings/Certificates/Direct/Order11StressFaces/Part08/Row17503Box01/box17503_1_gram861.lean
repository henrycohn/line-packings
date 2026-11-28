module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram861_run : box17503_1_gram860_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram860_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram860_left

private def box17503_1_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram860_left 0 0 1 10 (169159435637610) false).map Grid.toRows)
private def box17503_1_gram861_left : Option (Grid 11) := box17503_1_gram861_leftRows.map Grid.ofRows
private theorem box17503_1_gram861_left_eq : splitChild? row17503Orientation.signs box17503_1_gram860_left 0 0 1 10 (169159435637610) false = box17503_1_gram861_left := by decide +kernel

private def box17503_1_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram860_left 0 0 1 10 (169159435637610) true).map Grid.toRows)
private def box17503_1_gram861_right : Option (Grid 11) := box17503_1_gram861_rightRows.map Grid.ofRows
private theorem box17503_1_gram861_right_eq : splitChild? row17503Orientation.signs box17503_1_gram860_left 0 0 1 10 (169159435637610) true = box17503_1_gram861_right := by decide +kernel

private theorem box17503_1_gram862_run : box17503_1_gram861_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram861_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram861_left

private def box17503_1_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram861_left 0 0 8 10 (-13651265089218) false).map Grid.toRows)
private def box17503_1_gram862_left : Option (Grid 11) := box17503_1_gram862_leftRows.map Grid.ofRows
private theorem box17503_1_gram862_left_eq : splitChild? row17503Orientation.signs box17503_1_gram861_left 0 0 8 10 (-13651265089218) false = box17503_1_gram862_left := by decide +kernel

private def box17503_1_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram861_left 0 0 8 10 (-13651265089218) true).map Grid.toRows)
private def box17503_1_gram862_right : Option (Grid 11) := box17503_1_gram862_rightRows.map Grid.ofRows
private theorem box17503_1_gram862_right_eq : splitChild? row17503Orientation.signs box17503_1_gram861_left 0 0 8 10 (-13651265089218) true = box17503_1_gram862_right := by decide +kernel

private def box17503_1_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram862_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_1_gram863_run0 : Option (Grid 11) := box17503_1_gram863_run0Rows.map Grid.ofRows
private theorem box17503_1_gram863_run0_eq : (box17503_1_gram862_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_1_gram863_run0 := by decide +kernel

private theorem box17503_1_gram863_run : box17503_1_gram862_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_1_gram863_run0 :=
  box17503_1_gram863_run0_eq

private def box17503_1_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram863_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram863_left : Option (Grid 11) := box17503_1_gram863_leftRows.map Grid.ofRows
private theorem box17503_1_gram863_left_eq : splitChild? row17503Orientation.signs box17503_1_gram863_run0 0 0 1 8 (119903842321146) false = box17503_1_gram863_left := by decide +kernel

private def box17503_1_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram863_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram863_right : Option (Grid 11) := box17503_1_gram863_rightRows.map Grid.ofRows
private theorem box17503_1_gram863_right_eq : splitChild? row17503Orientation.signs box17503_1_gram863_run0 0 0 1 8 (119903842321146) true = box17503_1_gram863_right := by decide +kernel

private def box17503_1_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram863_left.bind (run row17503Orientation.signs 8 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081923184a082a042a032a0a380a250431050a891a490a440a1a9819381a0818031))).map Grid.toRows)
private def box17503_1_gram864_run0 : Option (Grid 11) := box17503_1_gram864_run0Rows.map Grid.ofRows
private theorem box17503_1_gram864_run0_eq : (box17503_1_gram863_left.bind (run row17503Orientation.signs 8 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081923184a082a042a032a0a380a250431050a891a490a440a1a9819381a0818031)) = box17503_1_gram864_run0 := by decide +kernel

private def box17503_1_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram864_run0.bind (run row17503Orientation.signs 8 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081923184a082a042a032a0a380a2504310))).map Grid.toRows)
private def box17503_1_gram864_run8 : Option (Grid 11) := box17503_1_gram864_run8Rows.map Grid.ofRows
private theorem box17503_1_gram864_run8_eq : (box17503_1_gram864_run0.bind (run row17503Orientation.signs 8 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081923184a082a042a032a0a380a2504310)) = box17503_1_gram864_run8 := by decide +kernel

private def box17503_1_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram864_run8.bind (run row17503Orientation.signs 8 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081))).map Grid.toRows)
private def box17503_1_gram864_run16 : Option (Grid 11) := box17503_1_gram864_run16Rows.map Grid.ofRows
private theorem box17503_1_gram864_run16_eq : (box17503_1_gram864_run8.bind (run row17503Orientation.signs 8 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081)) = box17503_1_gram864_run16 := by decide +kernel

private def box17503_1_gram864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram864_run16.bind (run row17503Orientation.signs 8 0x905290429231403142a032a021a09580a240))).map Grid.toRows)
private def box17503_1_gram864_run24 : Option (Grid 11) := box17503_1_gram864_run24Rows.map Grid.ofRows
private theorem box17503_1_gram864_run24_eq : (box17503_1_gram864_run16.bind (run row17503Orientation.signs 8 0x905290429231403142a032a021a09580a240)) = box17503_1_gram864_run24 := by decide +kernel

private def box17503_1_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram864_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_1_gram864_run32 : Option (Grid 11) := box17503_1_gram864_run32Rows.map Grid.ofRows
private theorem box17503_1_gram864_run32_eq : (box17503_1_gram864_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_1_gram864_run32 := by decide +kernel

private theorem box17503_1_gram864_run : box17503_1_gram863_left.bind (run row17503Orientation.signs 33 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081923184a082a042a032a0a380a250431050a891a490a440a1a9819381a0818031) = box17503_1_gram864_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081923184a082a042a032a0a380a250431050a891a490a440a1a9819381a0818031 box17503_1_gram864_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081923184a082a042a032a0a380a2504310 box17503_1_gram864_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081 box17503_1_gram864_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905290429231403142a032a021a09580a240 box17503_1_gram864_run24_eq (box17503_1_gram864_run32_eq))))

def box17503_1_gram864 : Tree 11 := .close 33 0x905290429231403142a032a021a09580a24021a84298a28591849084938143814081923184a082a042a032a0a380a250431050a891a490a440a1a9819381a0818031
private theorem box17503_1_gram864_checked : box17503_1_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram863_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram864_run (by decide +kernel)

private def box17503_1_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram863_right.bind (run row17503Orientation.signs 3 0x51a4a0818031))).map Grid.toRows)
private def box17503_1_gram865_run0 : Option (Grid 11) := box17503_1_gram865_run0Rows.map Grid.ofRows
private theorem box17503_1_gram865_run0_eq : (box17503_1_gram863_right.bind (run row17503Orientation.signs 3 0x51a4a0818031)) = box17503_1_gram865_run0 := by decide +kernel

private theorem box17503_1_gram865_run : box17503_1_gram863_right.bind (run row17503Orientation.signs 3 0x51a4a0818031) = box17503_1_gram865_run0 :=
  box17503_1_gram865_run0_eq

private def box17503_1_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram865_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram865_left : Option (Grid 11) := box17503_1_gram865_leftRows.map Grid.ofRows
private theorem box17503_1_gram865_left_eq : splitChild? row17503Orientation.signs box17503_1_gram865_run0 0 0 1 10 (156200421425244) false = box17503_1_gram865_left := by decide +kernel

private def box17503_1_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram865_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram865_right : Option (Grid 11) := box17503_1_gram865_rightRows.map Grid.ofRows
private theorem box17503_1_gram865_right_eq : splitChild? row17503Orientation.signs box17503_1_gram865_run0 0 0 1 10 (156200421425244) true = box17503_1_gram865_right := by decide +kernel

private def box17503_1_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram865_left.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a285923182a042a032a021a0a285938182a0a25184a0a38051a8918484a140a1a081))).map Grid.toRows)
private def box17503_1_gram866_run0 : Option (Grid 11) := box17503_1_gram866_run0Rows.map Grid.ofRows
private theorem box17503_1_gram866_run0_eq : (box17503_1_gram865_left.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a285923182a042a032a021a0a285938182a0a25184a0a38051a8918484a140a1a081)) = box17503_1_gram866_run0 := by decide +kernel

private def box17503_1_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram866_run0.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a285923182a042a032a021a0a285938182a0))).map Grid.toRows)
private def box17503_1_gram866_run8 : Option (Grid 11) := box17503_1_gram866_run8Rows.map Grid.ofRows
private theorem box17503_1_gram866_run8_eq : (box17503_1_gram866_run0.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a285923182a042a032a021a0a285938182a0)) = box17503_1_gram866_run8 := by decide +kernel

private def box17503_1_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram866_run8.bind (run row17503Orientation.signs 5 0xa14221a0a2404298a285))).map Grid.toRows)
private def box17503_1_gram866_run16 : Option (Grid 11) := box17503_1_gram866_run16Rows.map Grid.ofRows
private theorem box17503_1_gram866_run16_eq : (box17503_1_gram866_run8.bind (run row17503Orientation.signs 5 0xa14221a0a2404298a285)) = box17503_1_gram866_run16 := by decide +kernel

private theorem box17503_1_gram866_run : box17503_1_gram865_left.bind (run row17503Orientation.signs 21 0xa14221a0a2404298a285923182a042a032a021a0a285938182a0a25184a0a38051a8918484a140a1a081) = box17503_1_gram866_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa14221a0a2404298a285923182a042a032a021a0a285938182a0a25184a0a38051a8918484a140a1a081 box17503_1_gram866_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa14221a0a2404298a285923182a042a032a021a0a285938182a0 box17503_1_gram866_run8_eq (box17503_1_gram866_run16_eq))

def box17503_1_gram866 : Tree 11 := .close 21 0xa14221a0a2404298a285923182a042a032a021a0a285938182a0a25184a0a38051a8918484a140a1a081
private theorem box17503_1_gram866_checked : box17503_1_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram865_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram866_run (by decide +kernel)

private def box17503_1_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram865_right.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a0a24032404298a285928582a042a0a2859543938182a053a854a14381a251431051a851a4918484a154a140a1a381a041))).map Grid.toRows)
private def box17503_1_gram867_run0 : Option (Grid 11) := box17503_1_gram867_run0Rows.map Grid.ofRows
private theorem box17503_1_gram867_run0_eq : (box17503_1_gram865_right.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a0a24032404298a285928582a042a0a2859543938182a053a854a14381a251431051a851a4918484a154a140a1a381a041)) = box17503_1_gram867_run0 := by decide +kernel

private def box17503_1_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram867_run0.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a0a24032404298a285928582a042a0a2859543938182a053a854a14381a2514310))).map Grid.toRows)
private def box17503_1_gram867_run8 : Option (Grid 11) := box17503_1_gram867_run8Rows.map Grid.ofRows
private theorem box17503_1_gram867_run8_eq : (box17503_1_gram867_run0.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a0a24032404298a285928582a042a0a2859543938182a053a854a14381a2514310)) = box17503_1_gram867_run8 := by decide +kernel

private def box17503_1_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram867_run8.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a0a24032404298a285928582a042a0a285))).map Grid.toRows)
private def box17503_1_gram867_run16 : Option (Grid 11) := box17503_1_gram867_run16Rows.map Grid.ofRows
private theorem box17503_1_gram867_run16_eq : (box17503_1_gram867_run8.bind (run row17503Orientation.signs 8 0x321021a432944293924342a021a0a24032404298a285928582a042a0a285)) = box17503_1_gram867_run16 := by decide +kernel

private def box17503_1_gram867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram867_run16.bind (run row17503Orientation.signs 7 0x321021a432944293924342a021a0))).map Grid.toRows)
private def box17503_1_gram867_run24 : Option (Grid 11) := box17503_1_gram867_run24Rows.map Grid.ofRows
private theorem box17503_1_gram867_run24_eq : (box17503_1_gram867_run16.bind (run row17503Orientation.signs 7 0x321021a432944293924342a021a0)) = box17503_1_gram867_run24 := by decide +kernel

private theorem box17503_1_gram867_run : box17503_1_gram865_right.bind (run row17503Orientation.signs 31 0x321021a432944293924342a021a0a24032404298a285928582a042a0a2859543938182a053a854a14381a251431051a851a4918484a154a140a1a381a041) = box17503_1_gram867_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321021a432944293924342a021a0a24032404298a285928582a042a0a2859543938182a053a854a14381a251431051a851a4918484a154a140a1a381a041 box17503_1_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a432944293924342a021a0a24032404298a285928582a042a0a2859543938182a053a854a14381a2514310 box17503_1_gram867_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a432944293924342a021a0a24032404298a285928582a042a0a285 box17503_1_gram867_run16_eq (box17503_1_gram867_run24_eq)))

def box17503_1_gram867 : Tree 11 := .close 31 0x321021a432944293924342a021a0a24032404298a285928582a042a0a2859543938182a053a854a14381a251431051a851a4918484a154a140a1a381a041
private theorem box17503_1_gram867_checked : box17503_1_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram865_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram867_run (by decide +kernel)

def box17503_1_gram865 : Tree 11 := .split 3 0x51a4a0818031 1 10 (156200421425244) box17503_1_gram866 box17503_1_gram867
private theorem box17503_1_gram865_checked : box17503_1_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram863_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram865_run box17503_1_gram865_left_eq box17503_1_gram865_right_eq box17503_1_gram866_checked box17503_1_gram867_checked

def box17503_1_gram863 : Tree 11 := .split 2 0x918484a1 1 8 (119903842321146) box17503_1_gram864 box17503_1_gram865
private theorem box17503_1_gram863_checked : box17503_1_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram862_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram863_run box17503_1_gram863_left_eq box17503_1_gram863_right_eq box17503_1_gram864_checked box17503_1_gram865_checked

private def box17503_1_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram862_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_1_gram868_run0 : Option (Grid 11) := box17503_1_gram868_run0Rows.map Grid.ofRows
private theorem box17503_1_gram868_run0_eq : (box17503_1_gram862_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_1_gram868_run0 := by decide +kernel

private theorem box17503_1_gram868_run : box17503_1_gram862_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_1_gram868_run0 :=
  box17503_1_gram868_run0_eq

private def box17503_1_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram868_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram868_left : Option (Grid 11) := box17503_1_gram868_leftRows.map Grid.ofRows
private theorem box17503_1_gram868_left_eq : splitChild? row17503Orientation.signs box17503_1_gram868_run0 0 0 1 8 (119903842321146) false = box17503_1_gram868_left := by decide +kernel

private def box17503_1_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram868_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram868_right : Option (Grid 11) := box17503_1_gram868_rightRows.map Grid.ofRows
private theorem box17503_1_gram868_right_eq : splitChild? row17503Orientation.signs box17503_1_gram868_run0 0 0 1 8 (119903842321146) true = box17503_1_gram868_right := by decide +kernel

private def box17503_1_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram868_left.bind (run row17503Orientation.signs 8 0x932132a021a0a25050a8938491844381a04184a0a380a180a840a08140818031))).map Grid.toRows)
private def box17503_1_gram869_run0 : Option (Grid 11) := box17503_1_gram869_run0Rows.map Grid.ofRows
private theorem box17503_1_gram869_run0_eq : (box17503_1_gram868_left.bind (run row17503Orientation.signs 8 0x932132a021a0a25050a8938491844381a04184a0a380a180a840a08140818031)) = box17503_1_gram869_run0 := by decide +kernel

private def box17503_1_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram869_run0.bind (run row17503Orientation.signs 8 0x932132a021a0a25050a8938491844381))).map Grid.toRows)
private def box17503_1_gram869_run8 : Option (Grid 11) := box17503_1_gram869_run8Rows.map Grid.ofRows
private theorem box17503_1_gram869_run8_eq : (box17503_1_gram869_run0.bind (run row17503Orientation.signs 8 0x932132a021a0a25050a8938491844381)) = box17503_1_gram869_run8 := by decide +kernel

private theorem box17503_1_gram869_run : box17503_1_gram868_left.bind (run row17503Orientation.signs 16 0x932132a021a0a25050a8938491844381a04184a0a380a180a840a08140818031) = box17503_1_gram869_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x932132a021a0a25050a8938491844381a04184a0a380a180a840a08140818031 box17503_1_gram869_run0_eq (box17503_1_gram869_run8_eq)

def box17503_1_gram869 : Tree 11 := .close 16 0x932132a021a0a25050a8938491844381a04184a0a380a180a840a08140818031
private theorem box17503_1_gram869_checked : box17503_1_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram868_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram869_run (by decide +kernel)

private def box17503_1_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram868_right.bind (run row17503Orientation.signs 8 0x918484a0403143104398403184a043104031439884a04031a3804381a0818031))).map Grid.toRows)
private def box17503_1_gram870_run0 : Option (Grid 11) := box17503_1_gram870_run0Rows.map Grid.ofRows
private theorem box17503_1_gram870_run0_eq : (box17503_1_gram868_right.bind (run row17503Orientation.signs 8 0x918484a0403143104398403184a043104031439884a04031a3804381a0818031)) = box17503_1_gram870_run0 := by decide +kernel

private def box17503_1_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram870_run0.bind (run row17503Orientation.signs 8 0x918484a0403143104398403184a04310))).map Grid.toRows)
private def box17503_1_gram870_run8 : Option (Grid 11) := box17503_1_gram870_run8Rows.map Grid.ofRows
private theorem box17503_1_gram870_run8_eq : (box17503_1_gram870_run0.bind (run row17503Orientation.signs 8 0x918484a0403143104398403184a04310)) = box17503_1_gram870_run8 := by decide +kernel

private theorem box17503_1_gram870_run : box17503_1_gram868_right.bind (run row17503Orientation.signs 16 0x918484a0403143104398403184a043104031439884a04031a3804381a0818031) = box17503_1_gram870_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918484a0403143104398403184a043104031439884a04031a3804381a0818031 box17503_1_gram870_run0_eq (box17503_1_gram870_run8_eq)

private def box17503_1_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram870_run8 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram870_left : Option (Grid 11) := box17503_1_gram870_leftRows.map Grid.ofRows
private theorem box17503_1_gram870_left_eq : splitChild? row17503Orientation.signs box17503_1_gram870_run8 0 0 1 10 (156200421425244) false = box17503_1_gram870_left := by decide +kernel

private def box17503_1_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram870_run8 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram870_right : Option (Grid 11) := box17503_1_gram870_rightRows.map Grid.ofRows
private theorem box17503_1_gram870_right_eq : splitChild? row17503Orientation.signs box17503_1_gram870_run8 0 0 1 10 (156200421425244) true = box17503_1_gram870_right := by decide +kernel

private def box17503_1_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram870_left.bind (run row17503Orientation.signs 8 0x9062603232919381213032102187729691849783718387a19231903184a087a3a3819381a0814031a8404310))).map Grid.toRows)
private def box17503_1_gram871_run0 : Option (Grid 11) := box17503_1_gram871_run0Rows.map Grid.ofRows
private theorem box17503_1_gram871_run0_eq : (box17503_1_gram870_left.bind (run row17503Orientation.signs 8 0x9062603232919381213032102187729691849783718387a19231903184a087a3a3819381a0814031a8404310)) = box17503_1_gram871_run0 := by decide +kernel

private def box17503_1_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram871_run0.bind (run row17503Orientation.signs 8 0x9062603232919381213032102187729691849783718387a192319031))).map Grid.toRows)
private def box17503_1_gram871_run8 : Option (Grid 11) := box17503_1_gram871_run8Rows.map Grid.ofRows
private theorem box17503_1_gram871_run8_eq : (box17503_1_gram871_run0.bind (run row17503Orientation.signs 8 0x9062603232919381213032102187729691849783718387a192319031)) = box17503_1_gram871_run8 := by decide +kernel

private def box17503_1_gram871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram871_run8.bind (run row17503Orientation.signs 6 0x906260323291938121303210))).map Grid.toRows)
private def box17503_1_gram871_run16 : Option (Grid 11) := box17503_1_gram871_run16Rows.map Grid.ofRows
private theorem box17503_1_gram871_run16_eq : (box17503_1_gram871_run8.bind (run row17503Orientation.signs 6 0x906260323291938121303210)) = box17503_1_gram871_run16 := by decide +kernel

private theorem box17503_1_gram871_run : box17503_1_gram870_left.bind (run row17503Orientation.signs 22 0x9062603232919381213032102187729691849783718387a19231903184a087a3a3819381a0814031a8404310) = box17503_1_gram871_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9062603232919381213032102187729691849783718387a19231903184a087a3a3819381a0814031a8404310 box17503_1_gram871_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9062603232919381213032102187729691849783718387a192319031 box17503_1_gram871_run8_eq (box17503_1_gram871_run16_eq))

def box17503_1_gram871 : Tree 11 := .close 22 0x9062603232919381213032102187729691849783718387a19231903184a087a3a3819381a0814031a8404310
private theorem box17503_1_gram871_checked : box17503_1_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram870_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram871_run (by decide +kernel)

private def box17503_1_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram870_right.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a251425192314031431051a8439851a4403184a054a0a380a840a310431050a8439850a49381a941a041))).map Grid.toRows)
private def box17503_1_gram872_run0 : Option (Grid 11) := box17503_1_gram872_run0Rows.map Grid.ofRows
private theorem box17503_1_gram872_run0_eq : (box17503_1_gram870_right.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a251425192314031431051a8439851a4403184a054a0a380a840a310431050a8439850a49381a941a041)) = box17503_1_gram872_run0 := by decide +kernel

private def box17503_1_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram872_run0.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a251425192314031431051a8439851a4403184a054a0a380a840))).map Grid.toRows)
private def box17503_1_gram872_run8 : Option (Grid 11) := box17503_1_gram872_run8Rows.map Grid.ofRows
private theorem box17503_1_gram872_run8_eq : (box17503_1_gram872_run0.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a251425192314031431051a8439851a4403184a054a0a380a840)) = box17503_1_gram872_run8 := by decide +kernel

private def box17503_1_gram872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram872_run8.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a2514251923140314310))).map Grid.toRows)
private def box17503_1_gram872_run16 : Option (Grid 11) := box17503_1_gram872_run16Rows.map Grid.ofRows
private theorem box17503_1_gram872_run16_eq : (box17503_1_gram872_run8.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a2514251923140314310)) = box17503_1_gram872_run16 := by decide +kernel

private def box17503_1_gram872_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram872_run16.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a285))).map Grid.toRows)
private def box17503_1_gram872_run24 : Option (Grid 11) := box17503_1_gram872_run24Rows.map Grid.ofRows
private theorem box17503_1_gram872_run24_eq : (box17503_1_gram872_run16.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a285)) = box17503_1_gram872_run24 := by decide +kernel

private def box17503_1_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram872_run24.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240))).map Grid.toRows)
private def box17503_1_gram872_run32 : Option (Grid 11) := box17503_1_gram872_run32Rows.map Grid.ofRows
private theorem box17503_1_gram872_run32_eq : (box17503_1_gram872_run24.bind (run row17503Orientation.signs 8 0x9761972121306120321060a86198729621938692978192313240)) = box17503_1_gram872_run32 := by decide +kernel

private def box17503_1_gram872_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram872_run32.bind (run row17503Orientation.signs 5 0x97619721213061203210))).map Grid.toRows)
private def box17503_1_gram872_run40 : Option (Grid 11) := box17503_1_gram872_run40Rows.map Grid.ofRows
private theorem box17503_1_gram872_run40_eq : (box17503_1_gram872_run32.bind (run row17503Orientation.signs 5 0x97619721213061203210)) = box17503_1_gram872_run40 := by decide +kernel

private theorem box17503_1_gram872_run : box17503_1_gram870_right.bind (run row17503Orientation.signs 45 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a251425192314031431051a8439851a4403184a054a0a380a840a310431050a8439850a49381a941a041) = box17503_1_gram872_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a251425192314031431051a8439851a4403184a054a0a380a840a310431050a8439850a49381a941a041 box17503_1_gram872_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a251425192314031431051a8439851a4403184a054a0a380a840 box17503_1_gram872_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a2514251923140314310 box17503_1_gram872_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a285 box17503_1_gram872_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9761972121306120321060a86198729621938692978192313240 box17503_1_gram872_run32_eq (box17503_1_gram872_run40_eq)))))

def box17503_1_gram872 : Tree 11 := .close 45 0x9761972121306120321060a86198729621938692978192313240431093a8429887a3a943403182a0a28582a0a8404310a251425192314031431051a8439851a4403184a054a0a380a840a310431050a8439850a49381a941a041
private theorem box17503_1_gram872_checked : box17503_1_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram870_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram872_run (by decide +kernel)

def box17503_1_gram870 : Tree 11 := .split 16 0x918484a0403143104398403184a043104031439884a04031a3804381a0818031 1 10 (156200421425244) box17503_1_gram871 box17503_1_gram872
private theorem box17503_1_gram870_checked : box17503_1_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram868_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram870_run box17503_1_gram870_left_eq box17503_1_gram870_right_eq box17503_1_gram871_checked box17503_1_gram872_checked

def box17503_1_gram868 : Tree 11 := .split 1 0x84a1 1 8 (119903842321146) box17503_1_gram869 box17503_1_gram870
private theorem box17503_1_gram868_checked : box17503_1_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram862_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram868_run box17503_1_gram868_left_eq box17503_1_gram868_right_eq box17503_1_gram869_checked box17503_1_gram870_checked

def box17503_1_gram862 : Tree 11 := .split 0 0x0 8 10 (-13651265089218) box17503_1_gram863 box17503_1_gram868
private theorem box17503_1_gram862_checked : box17503_1_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram861_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram862_run box17503_1_gram862_left_eq box17503_1_gram862_right_eq box17503_1_gram863_checked box17503_1_gram868_checked

private def box17503_1_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram861_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram873_run0 : Option (Grid 11) := box17503_1_gram873_run0Rows.map Grid.ofRows
private theorem box17503_1_gram873_run0_eq : (box17503_1_gram861_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram873_run0 := by decide +kernel

private theorem box17503_1_gram873_run : box17503_1_gram861_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram873_run0 :=
  box17503_1_gram873_run0_eq

private def box17503_1_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram873_run0 0 0 8 10 (-13651265089218) false).map Grid.toRows)
private def box17503_1_gram873_left : Option (Grid 11) := box17503_1_gram873_leftRows.map Grid.ofRows
private theorem box17503_1_gram873_left_eq : splitChild? row17503Orientation.signs box17503_1_gram873_run0 0 0 8 10 (-13651265089218) false = box17503_1_gram873_left := by decide +kernel

private def box17503_1_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram873_run0 0 0 8 10 (-13651265089218) true).map Grid.toRows)
private def box17503_1_gram873_right : Option (Grid 11) := box17503_1_gram873_rightRows.map Grid.ofRows
private theorem box17503_1_gram873_right_eq : splitChild? row17503Orientation.signs box17503_1_gram873_run0 0 0 8 10 (-13651265089218) true = box17503_1_gram873_right := by decide +kernel

private theorem box17503_1_gram874_run : box17503_1_gram873_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram873_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram873_left

private def box17503_1_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram873_left 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram874_left : Option (Grid 11) := box17503_1_gram874_leftRows.map Grid.ofRows
private theorem box17503_1_gram874_left_eq : splitChild? row17503Orientation.signs box17503_1_gram873_left 0 0 1 8 (119903842321146) false = box17503_1_gram874_left := by decide +kernel

private def box17503_1_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram873_left 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram874_right : Option (Grid 11) := box17503_1_gram874_rightRows.map Grid.ofRows
private theorem box17503_1_gram874_right_eq : splitChild? row17503Orientation.signs box17503_1_gram873_left 0 0 1 8 (119903842321146) true = box17503_1_gram874_right := by decide +kernel

private def box17503_1_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram874_left.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a032a04310a2859184938143814081904184a082a0a310918484a140a1a0818031))).map Grid.toRows)
private def box17503_1_gram875_run0 : Option (Grid 11) := box17503_1_gram875_run0Rows.map Grid.ofRows
private theorem box17503_1_gram875_run0_eq : (box17503_1_gram874_left.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a032a04310a2859184938143814081904184a082a0a310918484a140a1a0818031)) = box17503_1_gram875_run0 := by decide +kernel

private def box17503_1_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram875_run0.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a032a04310a28591849381438140819041))).map Grid.toRows)
private def box17503_1_gram875_run8 : Option (Grid 11) := box17503_1_gram875_run8Rows.map Grid.ofRows
private theorem box17503_1_gram875_run8_eq : (box17503_1_gram875_run0.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a032a04310a28591849381438140819041)) = box17503_1_gram875_run8 := by decide +kernel

private def box17503_1_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram875_run8.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a0))).map Grid.toRows)
private def box17503_1_gram875_run16 : Option (Grid 11) := box17503_1_gram875_run16Rows.map Grid.ofRows
private theorem box17503_1_gram875_run16_eq : (box17503_1_gram875_run8.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a0)) = box17503_1_gram875_run16 := by decide +kernel

private def box17503_1_gram875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram875_run16.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580a2403240431050a84298a285))).map Grid.toRows)
private def box17503_1_gram875_run24 : Option (Grid 11) := box17503_1_gram875_run24Rows.map Grid.ofRows
private theorem box17503_1_gram875_run24_eq : (box17503_1_gram875_run16.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580a2403240431050a84298a285)) = box17503_1_gram875_run24 := by decide +kernel

private def box17503_1_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram875_run24.bind (run row17503Orientation.signs 5 0x905290429231403142a0))).map Grid.toRows)
private def box17503_1_gram875_run32 : Option (Grid 11) := box17503_1_gram875_run32Rows.map Grid.ofRows
private theorem box17503_1_gram875_run32_eq : (box17503_1_gram875_run24.bind (run row17503Orientation.signs 5 0x905290429231403142a0)) = box17503_1_gram875_run32 := by decide +kernel

private theorem box17503_1_gram875_run : box17503_1_gram874_left.bind (run row17503Orientation.signs 37 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a032a04310a2859184938143814081904184a082a0a310918484a140a1a0818031) = box17503_1_gram875_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a032a04310a2859184938143814081904184a082a0a310918484a140a1a0818031 box17503_1_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a032a04310a28591849381438140819041 box17503_1_gram875_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a0 box17503_1_gram875_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x905290429231403142a021a09580a2403240431050a84298a285 box17503_1_gram875_run24_eq (box17503_1_gram875_run32_eq))))

def box17503_1_gram875 : Tree 11 := .close 37 0x905290429231403142a021a09580a2403240431050a84298a28550a4938190819231403154a082a042a032a04310a2859184938143814081904184a082a0a310918484a140a1a0818031
private theorem box17503_1_gram875_checked : box17503_1_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram874_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram875_run (by decide +kernel)

private def box17503_1_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram874_right.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031))).map Grid.toRows)
private def box17503_1_gram876_run0 : Option (Grid 11) := box17503_1_gram876_run0Rows.map Grid.ofRows
private theorem box17503_1_gram876_run0_eq : (box17503_1_gram874_right.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031)) = box17503_1_gram876_run0 := by decide +kernel

private theorem box17503_1_gram876_run : box17503_1_gram874_right.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031) = box17503_1_gram876_run0 :=
  box17503_1_gram876_run0_eq

private def box17503_1_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram876_run0 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram876_left : Option (Grid 11) := box17503_1_gram876_leftRows.map Grid.ofRows
private theorem box17503_1_gram876_left_eq : splitChild? row17503Orientation.signs box17503_1_gram876_run0 0 0 1 10 (182118449849976) false = box17503_1_gram876_left := by decide +kernel

private def box17503_1_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram876_run0 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram876_right : Option (Grid 11) := box17503_1_gram876_rightRows.map Grid.ofRows
private theorem box17503_1_gram876_right_eq : splitChild? row17503Orientation.signs box17503_1_gram876_run0 0 0 1 10 (182118449849976) true = box17503_1_gram876_right := by decide +kernel

private def box17503_1_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram876_left.bind (run row17503Orientation.signs 8 0x82a042a0a2859285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_1_gram877_run0 : Option (Grid 11) := box17503_1_gram877_run0Rows.map Grid.ofRows
private theorem box17503_1_gram877_run0_eq : (box17503_1_gram876_left.bind (run row17503Orientation.signs 8 0x82a042a0a2859285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081)) = box17503_1_gram877_run0 := by decide +kernel

private def box17503_1_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram877_run0.bind (run row17503Orientation.signs 8 0x82a042a0a2859285954382a053a8a28554a150a193814381904182a0))).map Grid.toRows)
private def box17503_1_gram877_run8 : Option (Grid 11) := box17503_1_gram877_run8Rows.map Grid.ofRows
private theorem box17503_1_gram877_run8_eq : (box17503_1_gram877_run0.bind (run row17503Orientation.signs 8 0x82a042a0a2859285954382a053a8a28554a150a193814381904182a0)) = box17503_1_gram877_run8 := by decide +kernel

private def box17503_1_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram877_run8.bind (run row17503Orientation.signs 6 0x82a042a0a2859285954382a0))).map Grid.toRows)
private def box17503_1_gram877_run16 : Option (Grid 11) := box17503_1_gram877_run16Rows.map Grid.ofRows
private theorem box17503_1_gram877_run16_eq : (box17503_1_gram877_run8.bind (run row17503Orientation.signs 6 0x82a042a0a2859285954382a0)) = box17503_1_gram877_run16 := by decide +kernel

private theorem box17503_1_gram877_run : box17503_1_gram876_left.bind (run row17503Orientation.signs 22 0x82a042a0a2859285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081) = box17503_1_gram877_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x82a042a0a2859285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081 box17503_1_gram877_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x82a042a0a2859285954382a053a8a28554a150a193814381904182a0 box17503_1_gram877_run8_eq (box17503_1_gram877_run16_eq))

private def box17503_1_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram877_run16 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram877_left : Option (Grid 11) := box17503_1_gram877_leftRows.map Grid.ofRows
private theorem box17503_1_gram877_left_eq : splitChild? row17503Orientation.signs box17503_1_gram877_run16 0 0 8 10 (-26610279301584) false = box17503_1_gram877_left := by decide +kernel

private def box17503_1_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram877_run16 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram877_right : Option (Grid 11) := box17503_1_gram877_rightRows.map Grid.ofRows
private theorem box17503_1_gram877_right_eq : splitChild? row17503Orientation.signs box17503_1_gram877_run16 0 0 8 10 (-26610279301584) true = box17503_1_gram877_right := by decide +kernel

private def box17503_1_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram877_left.bind (run row17503Orientation.signs 8 0x809490529285954354a153a851a850a8))).map Grid.toRows)
private def box17503_1_gram878_run0 : Option (Grid 11) := box17503_1_gram878_run0Rows.map Grid.ofRows
private theorem box17503_1_gram878_run0_eq : (box17503_1_gram877_left.bind (run row17503Orientation.signs 8 0x809490529285954354a153a851a850a8)) = box17503_1_gram878_run0 := by decide +kernel

private theorem box17503_1_gram878_run : box17503_1_gram877_left.bind (run row17503Orientation.signs 8 0x809490529285954354a153a851a850a8) = box17503_1_gram878_run0 :=
  box17503_1_gram878_run0_eq

def box17503_1_gram878 : Tree 11 := .close 8 0x809490529285954354a153a851a850a8
private theorem box17503_1_gram878_checked : box17503_1_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram877_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram878_run (by decide +kernel)

private def box17503_1_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram877_right.bind (run row17503Orientation.signs 8 0x80949052923121a03240431050a84298a285918484a140a1a081))).map Grid.toRows)
private def box17503_1_gram879_run0 : Option (Grid 11) := box17503_1_gram879_run0Rows.map Grid.ofRows
private theorem box17503_1_gram879_run0_eq : (box17503_1_gram877_right.bind (run row17503Orientation.signs 8 0x80949052923121a03240431050a84298a285918484a140a1a081)) = box17503_1_gram879_run0 := by decide +kernel

private def box17503_1_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram879_run0.bind (run row17503Orientation.signs 5 0x80949052923121a03240))).map Grid.toRows)
private def box17503_1_gram879_run8 : Option (Grid 11) := box17503_1_gram879_run8Rows.map Grid.ofRows
private theorem box17503_1_gram879_run8_eq : (box17503_1_gram879_run0.bind (run row17503Orientation.signs 5 0x80949052923121a03240)) = box17503_1_gram879_run8 := by decide +kernel

private theorem box17503_1_gram879_run : box17503_1_gram877_right.bind (run row17503Orientation.signs 13 0x80949052923121a03240431050a84298a285918484a140a1a081) = box17503_1_gram879_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x80949052923121a03240431050a84298a285918484a140a1a081 box17503_1_gram879_run0_eq (box17503_1_gram879_run8_eq)

def box17503_1_gram879 : Tree 11 := .close 13 0x80949052923121a03240431050a84298a285918484a140a1a081
private theorem box17503_1_gram879_checked : box17503_1_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram877_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram879_run (by decide +kernel)

def box17503_1_gram877 : Tree 11 := .split 22 0x82a042a0a2859285954382a053a8a28554a150a193814381904182a0a31051a851a4918484a154a140a1a081 8 10 (-26610279301584) box17503_1_gram878 box17503_1_gram879
private theorem box17503_1_gram877_checked : box17503_1_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram876_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram877_run box17503_1_gram877_left_eq box17503_1_gram877_right_eq box17503_1_gram878_checked box17503_1_gram879_checked

private def box17503_1_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram876_right.bind (run row17503Orientation.signs 8 0x82a0a28550a182a051a8a28551a454a193814381904182a051a851a4918484a154a140a1a371a041))).map Grid.toRows)
private def box17503_1_gram880_run0 : Option (Grid 11) := box17503_1_gram880_run0Rows.map Grid.ofRows
private theorem box17503_1_gram880_run0_eq : (box17503_1_gram876_right.bind (run row17503Orientation.signs 8 0x82a0a28550a182a051a8a28551a454a193814381904182a051a851a4918484a154a140a1a371a041)) = box17503_1_gram880_run0 := by decide +kernel

private def box17503_1_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram880_run0.bind (run row17503Orientation.signs 8 0x82a0a28550a182a051a8a28551a454a193814381904182a0))).map Grid.toRows)
private def box17503_1_gram880_run8 : Option (Grid 11) := box17503_1_gram880_run8Rows.map Grid.ofRows
private theorem box17503_1_gram880_run8_eq : (box17503_1_gram880_run0.bind (run row17503Orientation.signs 8 0x82a0a28550a182a051a8a28551a454a193814381904182a0)) = box17503_1_gram880_run8 := by decide +kernel

private def box17503_1_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram880_run8.bind (run row17503Orientation.signs 4 0x82a0a28550a182a0))).map Grid.toRows)
private def box17503_1_gram880_run16 : Option (Grid 11) := box17503_1_gram880_run16Rows.map Grid.ofRows
private theorem box17503_1_gram880_run16_eq : (box17503_1_gram880_run8.bind (run row17503Orientation.signs 4 0x82a0a28550a182a0)) = box17503_1_gram880_run16 := by decide +kernel

private theorem box17503_1_gram880_run : box17503_1_gram876_right.bind (run row17503Orientation.signs 20 0x82a0a28550a182a051a8a28551a454a193814381904182a051a851a4918484a154a140a1a371a041) = box17503_1_gram880_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a0a28550a182a051a8a28551a454a193814381904182a051a851a4918484a154a140a1a371a041 box17503_1_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a0a28550a182a051a8a28551a454a193814381904182a0 box17503_1_gram880_run8_eq (box17503_1_gram880_run16_eq))

private def box17503_1_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram880_run16 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram880_left : Option (Grid 11) := box17503_1_gram880_leftRows.map Grid.ofRows
private theorem box17503_1_gram880_left_eq : splitChild? row17503Orientation.signs box17503_1_gram880_run16 0 0 8 10 (-26610279301584) false = box17503_1_gram880_left := by decide +kernel

private def box17503_1_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram880_run16 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram880_right : Option (Grid 11) := box17503_1_gram880_rightRows.map Grid.ofRows
private theorem box17503_1_gram880_right_eq : splitChild? row17503Orientation.signs box17503_1_gram880_run16 0 0 8 10 (-26610279301584) true = box17503_1_gram880_right := by decide +kernel

private def box17503_1_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram880_left.bind (run row17503Orientation.signs 8 0x906292859543605254a153a851a850a8a285))).map Grid.toRows)
private def box17503_1_gram881_run0 : Option (Grid 11) := box17503_1_gram881_run0Rows.map Grid.ofRows
private theorem box17503_1_gram881_run0_eq : (box17503_1_gram880_left.bind (run row17503Orientation.signs 8 0x906292859543605254a153a851a850a8a285)) = box17503_1_gram881_run0 := by decide +kernel

private def box17503_1_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram881_run0.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_1_gram881_run8 : Option (Grid 11) := box17503_1_gram881_run8Rows.map Grid.ofRows
private theorem box17503_1_gram881_run8_eq : (box17503_1_gram881_run0.bind (run row17503Orientation.signs 1 0x9062)) = box17503_1_gram881_run8 := by decide +kernel

private theorem box17503_1_gram881_run : box17503_1_gram880_left.bind (run row17503Orientation.signs 9 0x906292859543605254a153a851a850a8a285) = box17503_1_gram881_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x906292859543605254a153a851a850a8a285 box17503_1_gram881_run0_eq (box17503_1_gram881_run8_eq)

private def box17503_1_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram881_run8 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram881_left : Option (Grid 11) := box17503_1_gram881_leftRows.map Grid.ofRows
private theorem box17503_1_gram881_left_eq : splitChild? row17503Orientation.signs box17503_1_gram881_run8 0 0 1 8 (132432779278012) false = box17503_1_gram881_left := by decide +kernel

private def box17503_1_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram881_run8 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram881_right : Option (Grid 11) := box17503_1_gram881_rightRows.map Grid.ofRows
private theorem box17503_1_gram881_right_eq : splitChild? row17503Orientation.signs box17503_1_gram881_run8 0 0 1 8 (132432779278012) true = box17503_1_gram881_right := by decide +kernel

private def box17503_1_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram881_left.bind (run row17503Orientation.signs 8 0xa941a9219180a230213032a993a890a89184a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram882_run0 : Option (Grid 11) := box17503_1_gram882_run0Rows.map Grid.ofRows
private theorem box17503_1_gram882_run0_eq : (box17503_1_gram881_left.bind (run row17503Orientation.signs 8 0xa941a9219180a230213032a993a890a89184a94384a1a981a38193814381a0818031)) = box17503_1_gram882_run0 := by decide +kernel

private def box17503_1_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram882_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a230213032a993a890a89184))).map Grid.toRows)
private def box17503_1_gram882_run8 : Option (Grid 11) := box17503_1_gram882_run8Rows.map Grid.ofRows
private theorem box17503_1_gram882_run8_eq : (box17503_1_gram882_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a230213032a993a890a89184)) = box17503_1_gram882_run8 := by decide +kernel

private def box17503_1_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram882_run8.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_1_gram882_run16 : Option (Grid 11) := box17503_1_gram882_run16Rows.map Grid.ofRows
private theorem box17503_1_gram882_run16_eq : (box17503_1_gram882_run8.bind (run row17503Orientation.signs 1 0xa941)) = box17503_1_gram882_run16 := by decide +kernel

private theorem box17503_1_gram882_run : box17503_1_gram881_left.bind (run row17503Orientation.signs 17 0xa941a9219180a230213032a993a890a89184a94384a1a981a38193814381a0818031) = box17503_1_gram882_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa941a9219180a230213032a993a890a89184a94384a1a981a38193814381a0818031 box17503_1_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a9219180a230213032a993a890a89184 box17503_1_gram882_run8_eq (box17503_1_gram882_run16_eq))

def box17503_1_gram882 : Tree 11 := .close 17 0xa941a9219180a230213032a993a890a89184a94384a1a981a38193814381a0818031
private theorem box17503_1_gram882_checked : box17503_1_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram881_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram882_run (by decide +kernel)

private def box17503_1_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram881_right.bind (run row17503Orientation.signs 8 0x953292a1a28132518231a92195215321a28082302130a92032a993a892a851a890a8a298928591a4a9439543a981a38193814381))).map Grid.toRows)
private def box17503_1_gram883_run0 : Option (Grid 11) := box17503_1_gram883_run0Rows.map Grid.ofRows
private theorem box17503_1_gram883_run0_eq : (box17503_1_gram881_right.bind (run row17503Orientation.signs 8 0x953292a1a28132518231a92195215321a28082302130a92032a993a892a851a890a8a298928591a4a9439543a981a38193814381)) = box17503_1_gram883_run0 := by decide +kernel

private def box17503_1_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram883_run0.bind (run row17503Orientation.signs 8 0x953292a1a28132518231a92195215321a28082302130a92032a993a892a851a890a8a298))).map Grid.toRows)
private def box17503_1_gram883_run8 : Option (Grid 11) := box17503_1_gram883_run8Rows.map Grid.ofRows
private theorem box17503_1_gram883_run8_eq : (box17503_1_gram883_run0.bind (run row17503Orientation.signs 8 0x953292a1a28132518231a92195215321a28082302130a92032a993a892a851a890a8a298)) = box17503_1_gram883_run8 := by decide +kernel

private def box17503_1_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram883_run8.bind (run row17503Orientation.signs 8 0x953292a1a28132518231a92195215321a2808230))).map Grid.toRows)
private def box17503_1_gram883_run16 : Option (Grid 11) := box17503_1_gram883_run16Rows.map Grid.ofRows
private theorem box17503_1_gram883_run16_eq : (box17503_1_gram883_run8.bind (run row17503Orientation.signs 8 0x953292a1a28132518231a92195215321a2808230)) = box17503_1_gram883_run16 := by decide +kernel

private def box17503_1_gram883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram883_run16.bind (run row17503Orientation.signs 2 0x953292a1))).map Grid.toRows)
private def box17503_1_gram883_run24 : Option (Grid 11) := box17503_1_gram883_run24Rows.map Grid.ofRows
private theorem box17503_1_gram883_run24_eq : (box17503_1_gram883_run16.bind (run row17503Orientation.signs 2 0x953292a1)) = box17503_1_gram883_run24 := by decide +kernel

private theorem box17503_1_gram883_run : box17503_1_gram881_right.bind (run row17503Orientation.signs 26 0x953292a1a28132518231a92195215321a28082302130a92032a993a892a851a890a8a298928591a4a9439543a981a38193814381) = box17503_1_gram883_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x953292a1a28132518231a92195215321a28082302130a92032a993a892a851a890a8a298928591a4a9439543a981a38193814381 box17503_1_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x953292a1a28132518231a92195215321a28082302130a92032a993a892a851a890a8a298 box17503_1_gram883_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x953292a1a28132518231a92195215321a2808230 box17503_1_gram883_run16_eq (box17503_1_gram883_run24_eq)))

def box17503_1_gram883 : Tree 11 := .close 26 0x953292a1a28132518231a92195215321a28082302130a92032a993a892a851a890a8a298928591a4a9439543a981a38193814381
private theorem box17503_1_gram883_checked : box17503_1_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram881_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram883_run (by decide +kernel)

def box17503_1_gram881 : Tree 11 := .split 9 0x906292859543605254a153a851a850a8a285 1 8 (132432779278012) box17503_1_gram882 box17503_1_gram883
private theorem box17503_1_gram881_checked : box17503_1_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram880_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram881_run box17503_1_gram881_left_eq box17503_1_gram881_right_eq box17503_1_gram882_checked box17503_1_gram883_checked

private def box17503_1_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram880_right.bind (run row17503Orientation.signs 8 0x4098809490529285954354a19381438182a053a851a850a8918484a1a081a380))).map Grid.toRows)
private def box17503_1_gram884_run0 : Option (Grid 11) := box17503_1_gram884_run0Rows.map Grid.ofRows
private theorem box17503_1_gram884_run0_eq : (box17503_1_gram880_right.bind (run row17503Orientation.signs 8 0x4098809490529285954354a19381438182a053a851a850a8918484a1a081a380)) = box17503_1_gram884_run0 := by decide +kernel

private def box17503_1_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram884_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a193814381))).map Grid.toRows)
private def box17503_1_gram884_run8 : Option (Grid 11) := box17503_1_gram884_run8Rows.map Grid.ofRows
private theorem box17503_1_gram884_run8_eq : (box17503_1_gram884_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a193814381)) = box17503_1_gram884_run8 := by decide +kernel

private theorem box17503_1_gram884_run : box17503_1_gram880_right.bind (run row17503Orientation.signs 16 0x4098809490529285954354a19381438182a053a851a850a8918484a1a081a380) = box17503_1_gram884_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4098809490529285954354a19381438182a053a851a850a8918484a1a081a380 box17503_1_gram884_run0_eq (box17503_1_gram884_run8_eq)

def box17503_1_gram884 : Tree 11 := .close 16 0x4098809490529285954354a19381438182a053a851a850a8918484a1a081a380
private theorem box17503_1_gram884_checked : box17503_1_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram880_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram884_run (by decide +kernel)

def box17503_1_gram880 : Tree 11 := .split 20 0x82a0a28550a182a051a8a28551a454a193814381904182a051a851a4918484a154a140a1a371a041 8 10 (-26610279301584) box17503_1_gram881 box17503_1_gram884
private theorem box17503_1_gram880_checked : box17503_1_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram876_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram880_run box17503_1_gram880_left_eq box17503_1_gram880_right_eq box17503_1_gram881_checked box17503_1_gram884_checked

def box17503_1_gram876 : Tree 11 := .split 6 0x51a454a151a451a8a0818031 1 10 (182118449849976) box17503_1_gram877 box17503_1_gram880
private theorem box17503_1_gram876_checked : box17503_1_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram874_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram876_run box17503_1_gram876_left_eq box17503_1_gram876_right_eq box17503_1_gram877_checked box17503_1_gram880_checked

def box17503_1_gram874 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram875 box17503_1_gram876
private theorem box17503_1_gram874_checked : box17503_1_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram873_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram874_run box17503_1_gram874_left_eq box17503_1_gram874_right_eq box17503_1_gram875_checked box17503_1_gram876_checked

private def box17503_1_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram873_right.bind (run row17503Orientation.signs 4 0x904140a1a081a083))).map Grid.toRows)
private def box17503_1_gram885_run0 : Option (Grid 11) := box17503_1_gram885_run0Rows.map Grid.ofRows
private theorem box17503_1_gram885_run0_eq : (box17503_1_gram873_right.bind (run row17503Orientation.signs 4 0x904140a1a081a083)) = box17503_1_gram885_run0 := by decide +kernel

private theorem box17503_1_gram885_run : box17503_1_gram873_right.bind (run row17503Orientation.signs 4 0x904140a1a081a083) = box17503_1_gram885_run0 :=
  box17503_1_gram885_run0_eq

private def box17503_1_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram885_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram885_left : Option (Grid 11) := box17503_1_gram885_leftRows.map Grid.ofRows
private theorem box17503_1_gram885_left_eq : splitChild? row17503Orientation.signs box17503_1_gram885_run0 0 0 1 8 (119903842321146) false = box17503_1_gram885_left := by decide +kernel

private def box17503_1_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram885_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram885_right : Option (Grid 11) := box17503_1_gram885_rightRows.map Grid.ofRows
private theorem box17503_1_gram885_right_eq : splitChild? row17503Orientation.signs box17503_1_gram885_run0 0 0 1 8 (119903842321146) true = box17503_1_gram885_right := by decide +kernel

private def box17503_1_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram885_left.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180431051a850a851a450a4938443814081a941a04184a0a180918484a1a0818031))).map Grid.toRows)
private def box17503_1_gram886_run0 : Option (Grid 11) := box17503_1_gram886_run0Rows.map Grid.ofRows
private theorem box17503_1_gram886_run0_eq : (box17503_1_gram885_left.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180431051a850a851a450a4938443814081a941a04184a0a180918484a1a0818031)) = box17503_1_gram886_run0 := by decide +kernel

private def box17503_1_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram886_run0.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180431051a850a851a450a4938443814081))).map Grid.toRows)
private def box17503_1_gram886_run8 : Option (Grid 11) := box17503_1_gram886_run8Rows.map Grid.ofRows
private theorem box17503_1_gram886_run8_eq : (box17503_1_gram886_run0.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180431051a850a851a450a4938443814081)) = box17503_1_gram886_run8 := by decide +kernel

private def box17503_1_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram886_run8.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180))).map Grid.toRows)
private def box17503_1_gram886_run16 : Option (Grid 11) := box17503_1_gram886_run16Rows.map Grid.ofRows
private theorem box17503_1_gram886_run16_eq : (box17503_1_gram886_run8.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180)) = box17503_1_gram886_run16 := by decide +kernel

private def box17503_1_gram886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram886_run16.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251))).map Grid.toRows)
private def box17503_1_gram886_run24 : Option (Grid 11) := box17503_1_gram886_run24Rows.map Grid.ofRows
private theorem box17503_1_gram886_run24_eq : (box17503_1_gram886_run16.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251)) = box17503_1_gram886_run24 := by decide +kernel

private def box17503_1_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram886_run24.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240))).map Grid.toRows)
private def box17503_1_gram886_run32 : Option (Grid 11) := box17503_1_gram886_run32Rows.map Grid.ofRows
private theorem box17503_1_gram886_run32_eq : (box17503_1_gram886_run24.bind (run row17503Orientation.signs 8 0x4093905243819231403184a095803240)) = box17503_1_gram886_run32 := by decide +kernel

private theorem box17503_1_gram886_run : box17503_1_gram885_left.bind (run row17503Orientation.signs 40 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180431051a850a851a450a4938443814081a941a04184a0a180918484a1a0818031) = box17503_1_gram886_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180431051a850a851a450a4938443814081a941a04184a0a180918484a1a0818031 box17503_1_gram886_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180431051a850a851a450a4938443814081 box17503_1_gram886_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180 box17503_1_gram886_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251 box17503_1_gram886_run24_eq (box17503_1_gram886_run32_eq))))

def box17503_1_gram886 : Tree 11 := .close 40 0x4093905243819231403184a095803240431093a890a8429850a49184a9434251a341a0419231403154a082a0a380a180431051a850a851a450a4938443814081a941a04184a0a180918484a1a0818031
private theorem box17503_1_gram886_checked : box17503_1_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram885_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram886_run (by decide +kernel)

private def box17503_1_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram885_right.bind (run row17503Orientation.signs 6 0x4381918484a09381a0818031))).map Grid.toRows)
private def box17503_1_gram887_run0 : Option (Grid 11) := box17503_1_gram887_run0Rows.map Grid.ofRows
private theorem box17503_1_gram887_run0_eq : (box17503_1_gram885_right.bind (run row17503Orientation.signs 6 0x4381918484a09381a0818031)) = box17503_1_gram887_run0 := by decide +kernel

private theorem box17503_1_gram887_run : box17503_1_gram885_right.bind (run row17503Orientation.signs 6 0x4381918484a09381a0818031) = box17503_1_gram887_run0 :=
  box17503_1_gram887_run0_eq

private def box17503_1_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram887_run0 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram887_left : Option (Grid 11) := box17503_1_gram887_leftRows.map Grid.ofRows
private theorem box17503_1_gram887_left_eq : splitChild? row17503Orientation.signs box17503_1_gram887_run0 0 0 1 10 (182118449849976) false = box17503_1_gram887_left := by decide +kernel

private def box17503_1_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram887_run0 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram887_right : Option (Grid 11) := box17503_1_gram887_rightRows.map Grid.ofRows
private theorem box17503_1_gram887_right_eq : splitChild? row17503Orientation.signs box17503_1_gram887_run0 0 0 1 10 (182118449849976) true = box17503_1_gram887_right := by decide +kernel

private def box17503_1_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram887_left.bind (run row17503Orientation.signs 8 0xa94354a1a25151a49381a94154a0a380431051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_1_gram888_run0 : Option (Grid 11) := box17503_1_gram888_run0Rows.map Grid.ofRows
private theorem box17503_1_gram888_run0_eq : (box17503_1_gram887_left.bind (run row17503Orientation.signs 8 0xa94354a1a25151a49381a94154a0a380431051a850a8918484a140a1a081)) = box17503_1_gram888_run0 := by decide +kernel

private def box17503_1_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram888_run0.bind (run row17503Orientation.signs 7 0xa94354a1a25151a49381a94154a0))).map Grid.toRows)
private def box17503_1_gram888_run8 : Option (Grid 11) := box17503_1_gram888_run8Rows.map Grid.ofRows
private theorem box17503_1_gram888_run8_eq : (box17503_1_gram888_run0.bind (run row17503Orientation.signs 7 0xa94354a1a25151a49381a94154a0)) = box17503_1_gram888_run8 := by decide +kernel

private theorem box17503_1_gram888_run : box17503_1_gram887_left.bind (run row17503Orientation.signs 15 0xa94354a1a25151a49381a94154a0a380431051a850a8918484a140a1a081) = box17503_1_gram888_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa94354a1a25151a49381a94154a0a380431051a850a8918484a140a1a081 box17503_1_gram888_run0_eq (box17503_1_gram888_run8_eq)

private def box17503_1_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram888_run8 0 0 8 10 (-692250876852) false).map Grid.toRows)
private def box17503_1_gram888_left : Option (Grid 11) := box17503_1_gram888_leftRows.map Grid.ofRows
private theorem box17503_1_gram888_left_eq : splitChild? row17503Orientation.signs box17503_1_gram888_run8 0 0 8 10 (-692250876852) false = box17503_1_gram888_left := by decide +kernel

private def box17503_1_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram888_run8 0 0 8 10 (-692250876852) true).map Grid.toRows)
private def box17503_1_gram888_right : Option (Grid 11) := box17503_1_gram888_rightRows.map Grid.ofRows
private theorem box17503_1_gram888_right_eq : splitChild? row17503Orientation.signs box17503_1_gram888_run8 0 0 8 10 (-692250876852) true = box17503_1_gram888_right := by decide +kernel

private def box17503_1_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram888_left.bind (run row17503Orientation.signs 8 0x82a992a882a5a285a293923182a032a093a8a28582a0))).map Grid.toRows)
private def box17503_1_gram889_run0 : Option (Grid 11) := box17503_1_gram889_run0Rows.map Grid.ofRows
private theorem box17503_1_gram889_run0_eq : (box17503_1_gram888_left.bind (run row17503Orientation.signs 8 0x82a992a882a5a285a293923182a032a093a8a28582a0)) = box17503_1_gram889_run0 := by decide +kernel

private def box17503_1_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram889_run0.bind (run row17503Orientation.signs 3 0x82a992a882a5))).map Grid.toRows)
private def box17503_1_gram889_run8 : Option (Grid 11) := box17503_1_gram889_run8Rows.map Grid.ofRows
private theorem box17503_1_gram889_run8_eq : (box17503_1_gram889_run0.bind (run row17503Orientation.signs 3 0x82a992a882a5)) = box17503_1_gram889_run8 := by decide +kernel

private theorem box17503_1_gram889_run : box17503_1_gram888_left.bind (run row17503Orientation.signs 11 0x82a992a882a5a285a293923182a032a093a8a28582a0) = box17503_1_gram889_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a992a882a5a285a293923182a032a093a8a28582a0 box17503_1_gram889_run0_eq (box17503_1_gram889_run8_eq)

def box17503_1_gram889 : Tree 11 := .close 11 0x82a992a882a5a285a293923182a032a093a8a28582a0
private theorem box17503_1_gram889_checked : box17503_1_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram888_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram889_run (by decide +kernel)

private def box17503_1_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram888_right.bind (run row17503Orientation.signs 8 0x43104398409880949052923184a095a893a891a840a850a4a984a94340a1a981a08184a0a380))).map Grid.toRows)
private def box17503_1_gram890_run0 : Option (Grid 11) := box17503_1_gram890_run0Rows.map Grid.ofRows
private theorem box17503_1_gram890_run0_eq : (box17503_1_gram888_right.bind (run row17503Orientation.signs 8 0x43104398409880949052923184a095a893a891a840a850a4a984a94340a1a981a08184a0a380)) = box17503_1_gram890_run0 := by decide +kernel

private def box17503_1_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram890_run0.bind (run row17503Orientation.signs 8 0x43104398409880949052923184a095a893a891a840a8))).map Grid.toRows)
private def box17503_1_gram890_run8 : Option (Grid 11) := box17503_1_gram890_run8Rows.map Grid.ofRows
private theorem box17503_1_gram890_run8_eq : (box17503_1_gram890_run0.bind (run row17503Orientation.signs 8 0x43104398409880949052923184a095a893a891a840a8)) = box17503_1_gram890_run8 := by decide +kernel

private def box17503_1_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram890_run8.bind (run row17503Orientation.signs 3 0x431043984098))).map Grid.toRows)
private def box17503_1_gram890_run16 : Option (Grid 11) := box17503_1_gram890_run16Rows.map Grid.ofRows
private theorem box17503_1_gram890_run16_eq : (box17503_1_gram890_run8.bind (run row17503Orientation.signs 3 0x431043984098)) = box17503_1_gram890_run16 := by decide +kernel

private theorem box17503_1_gram890_run : box17503_1_gram888_right.bind (run row17503Orientation.signs 19 0x43104398409880949052923184a095a893a891a840a850a4a984a94340a1a981a08184a0a380) = box17503_1_gram890_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x43104398409880949052923184a095a893a891a840a850a4a984a94340a1a981a08184a0a380 box17503_1_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x43104398409880949052923184a095a893a891a840a8 box17503_1_gram890_run8_eq (box17503_1_gram890_run16_eq))

def box17503_1_gram890 : Tree 11 := .close 19 0x43104398409880949052923184a095a893a891a840a850a4a984a94340a1a981a08184a0a380
private theorem box17503_1_gram890_checked : box17503_1_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram888_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram890_run (by decide +kernel)

def box17503_1_gram888 : Tree 11 := .split 15 0xa94354a1a25151a49381a94154a0a380431051a850a8918484a140a1a081 8 10 (-692250876852) box17503_1_gram889 box17503_1_gram890
private theorem box17503_1_gram888_checked : box17503_1_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram887_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram888_run box17503_1_gram888_left_eq box17503_1_gram888_right_eq box17503_1_gram889_checked box17503_1_gram890_checked

private def box17503_1_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram887_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a193a851a4a293a94354a193a851a4a94354a1a380431093a851a851a440a1a941a341a041))).map Grid.toRows)
private def box17503_1_gram891_run0 : Option (Grid 11) := box17503_1_gram891_run0Rows.map Grid.ofRows
private theorem box17503_1_gram891_run0_eq : (box17503_1_gram887_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a193a851a4a293a94354a193a851a4a94354a1a380431093a851a851a440a1a941a341a041)) = box17503_1_gram891_run0 := by decide +kernel

private def box17503_1_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram891_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a193a851a4a293a94354a193a851a4a94354a1a380))).map Grid.toRows)
private def box17503_1_gram891_run8 : Option (Grid 11) := box17503_1_gram891_run8Rows.map Grid.ofRows
private theorem box17503_1_gram891_run8_eq : (box17503_1_gram891_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a193a851a4a293a94354a193a851a4a94354a1a380)) = box17503_1_gram891_run8 := by decide +kernel

private def box17503_1_gram891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram891_run8.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a193a851a4))).map Grid.toRows)
private def box17503_1_gram891_run16 : Option (Grid 11) := box17503_1_gram891_run16Rows.map Grid.ofRows
private theorem box17503_1_gram891_run16_eq : (box17503_1_gram891_run8.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a193a851a4)) = box17503_1_gram891_run16 := by decide +kernel

private def box17503_1_gram891_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram891_run16.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_1_gram891_run24 : Option (Grid 11) := box17503_1_gram891_run24Rows.map Grid.ofRows
private theorem box17503_1_gram891_run24_eq : (box17503_1_gram891_run16.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_1_gram891_run24 := by decide +kernel

private theorem box17503_1_gram891_run : box17503_1_gram887_right.bind (run row17503Orientation.signs 26 0x51a454a151a454a151a454a151a454a193a851a4a293a94354a193a851a4a94354a1a380431093a851a851a440a1a941a341a041) = box17503_1_gram891_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x51a454a151a454a151a454a151a454a193a851a4a293a94354a193a851a4a94354a1a380431093a851a851a440a1a941a341a041 box17503_1_gram891_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x51a454a151a454a151a454a151a454a193a851a4a293a94354a193a851a4a94354a1a380 box17503_1_gram891_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x51a454a151a454a151a454a151a454a193a851a4 box17503_1_gram891_run16_eq (box17503_1_gram891_run24_eq)))

private def box17503_1_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram891_run24 0 0 8 10 (-692250876852) false).map Grid.toRows)
private def box17503_1_gram891_left : Option (Grid 11) := box17503_1_gram891_leftRows.map Grid.ofRows
private theorem box17503_1_gram891_left_eq : splitChild? row17503Orientation.signs box17503_1_gram891_run24 0 0 8 10 (-692250876852) false = box17503_1_gram891_left := by decide +kernel

private def box17503_1_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram891_run24 0 0 8 10 (-692250876852) true).map Grid.toRows)
private def box17503_1_gram891_right : Option (Grid 11) := box17503_1_gram891_rightRows.map Grid.ofRows
private theorem box17503_1_gram891_right_eq : splitChild? row17503Orientation.signs box17503_1_gram891_run24 0 0 8 10 (-692250876852) true = box17503_1_gram891_right := by decide +kernel

private def box17503_1_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram891_left.bind (run row17503Orientation.signs 8 0xa29882a5a28592a3a29382a032a0a28582a0))).map Grid.toRows)
private def box17503_1_gram892_run0 : Option (Grid 11) := box17503_1_gram892_run0Rows.map Grid.ofRows
private theorem box17503_1_gram892_run0_eq : (box17503_1_gram891_left.bind (run row17503Orientation.signs 8 0xa29882a5a28592a3a29382a032a0a28582a0)) = box17503_1_gram892_run0 := by decide +kernel

private def box17503_1_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram892_run0.bind (run row17503Orientation.signs 1 0xa298))).map Grid.toRows)
private def box17503_1_gram892_run8 : Option (Grid 11) := box17503_1_gram892_run8Rows.map Grid.ofRows
private theorem box17503_1_gram892_run8_eq : (box17503_1_gram892_run0.bind (run row17503Orientation.signs 1 0xa298)) = box17503_1_gram892_run8 := by decide +kernel

private theorem box17503_1_gram892_run : box17503_1_gram891_left.bind (run row17503Orientation.signs 9 0xa29882a5a28592a3a29382a032a0a28582a0) = box17503_1_gram892_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa29882a5a28592a3a29382a032a0a28582a0 box17503_1_gram892_run0_eq (box17503_1_gram892_run8_eq)

def box17503_1_gram892 : Tree 11 := .close 9 0xa29882a5a28592a3a29382a032a0a28582a0
private theorem box17503_1_gram892_checked : box17503_1_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram891_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram892_run (by decide +kernel)

private def box17503_1_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram891_right.bind (run row17503Orientation.signs 8 0x109390529231324021304310321095a893a891a842a521a550a4a984a293a94384a140a1a0814251a380))).map Grid.toRows)
private def box17503_1_gram893_run0 : Option (Grid 11) := box17503_1_gram893_run0Rows.map Grid.ofRows
private theorem box17503_1_gram893_run0_eq : (box17503_1_gram891_right.bind (run row17503Orientation.signs 8 0x109390529231324021304310321095a893a891a842a521a550a4a984a293a94384a140a1a0814251a380)) = box17503_1_gram893_run0 := by decide +kernel

private def box17503_1_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram893_run0.bind (run row17503Orientation.signs 8 0x109390529231324021304310321095a893a891a842a521a550a4))).map Grid.toRows)
private def box17503_1_gram893_run8 : Option (Grid 11) := box17503_1_gram893_run8Rows.map Grid.ofRows
private theorem box17503_1_gram893_run8_eq : (box17503_1_gram893_run0.bind (run row17503Orientation.signs 8 0x109390529231324021304310321095a893a891a842a521a550a4)) = box17503_1_gram893_run8 := by decide +kernel

private def box17503_1_gram893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram893_run8.bind (run row17503Orientation.signs 5 0x10939052923132402130))).map Grid.toRows)
private def box17503_1_gram893_run16 : Option (Grid 11) := box17503_1_gram893_run16Rows.map Grid.ofRows
private theorem box17503_1_gram893_run16_eq : (box17503_1_gram893_run8.bind (run row17503Orientation.signs 5 0x10939052923132402130)) = box17503_1_gram893_run16 := by decide +kernel

private theorem box17503_1_gram893_run : box17503_1_gram891_right.bind (run row17503Orientation.signs 21 0x109390529231324021304310321095a893a891a842a521a550a4a984a293a94384a140a1a0814251a380) = box17503_1_gram893_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x109390529231324021304310321095a893a891a842a521a550a4a984a293a94384a140a1a0814251a380 box17503_1_gram893_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x109390529231324021304310321095a893a891a842a521a550a4 box17503_1_gram893_run8_eq (box17503_1_gram893_run16_eq))

def box17503_1_gram893 : Tree 11 := .close 21 0x109390529231324021304310321095a893a891a842a521a550a4a984a293a94384a140a1a0814251a380
private theorem box17503_1_gram893_checked : box17503_1_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram891_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram893_run (by decide +kernel)

def box17503_1_gram891 : Tree 11 := .split 26 0x51a454a151a454a151a454a151a454a193a851a4a293a94354a193a851a4a94354a1a380431093a851a851a440a1a941a341a041 8 10 (-692250876852) box17503_1_gram892 box17503_1_gram893
private theorem box17503_1_gram891_checked : box17503_1_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram887_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram891_run box17503_1_gram891_left_eq box17503_1_gram891_right_eq box17503_1_gram892_checked box17503_1_gram893_checked

def box17503_1_gram887 : Tree 11 := .split 6 0x4381918484a09381a0818031 1 10 (182118449849976) box17503_1_gram888 box17503_1_gram891
private theorem box17503_1_gram887_checked : box17503_1_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram885_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram887_run box17503_1_gram887_left_eq box17503_1_gram887_right_eq box17503_1_gram888_checked box17503_1_gram891_checked

def box17503_1_gram885 : Tree 11 := .split 4 0x904140a1a081a083 1 8 (119903842321146) box17503_1_gram886 box17503_1_gram887
private theorem box17503_1_gram885_checked : box17503_1_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram873_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram885_run box17503_1_gram885_left_eq box17503_1_gram885_right_eq box17503_1_gram886_checked box17503_1_gram887_checked

def box17503_1_gram873 : Tree 11 := .split 1 0xa041 8 10 (-13651265089218) box17503_1_gram874 box17503_1_gram885
private theorem box17503_1_gram873_checked : box17503_1_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram861_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram873_run box17503_1_gram873_left_eq box17503_1_gram873_right_eq box17503_1_gram874_checked box17503_1_gram885_checked

def box17503_1_gram861 : Tree 11 := .split 0 0x0 1 10 (169159435637610) box17503_1_gram862 box17503_1_gram873
theorem box17503_1_gram861_checked : box17503_1_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram860_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram861_run box17503_1_gram861_left_eq box17503_1_gram861_right_eq box17503_1_gram862_checked box17503_1_gram873_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
