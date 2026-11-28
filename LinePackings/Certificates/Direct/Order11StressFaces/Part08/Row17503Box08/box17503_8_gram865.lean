module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram809_right.bind (run row17503Orientation.signs 2 0xa310a081))).map Grid.toRows)
private def box17503_8_gram865_run0 : Option (Grid 11) := box17503_8_gram865_run0Rows.map Grid.ofRows
private theorem box17503_8_gram865_run0_eq : (box17503_8_gram809_right.bind (run row17503Orientation.signs 2 0xa310a081)) = box17503_8_gram865_run0 := by decide +kernel

private theorem box17503_8_gram865_run : box17503_8_gram809_right.bind (run row17503Orientation.signs 2 0xa310a081) = box17503_8_gram865_run0 :=
  box17503_8_gram865_run0_eq

private def box17503_8_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram865_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram865_left : Option (Grid 11) := box17503_8_gram865_leftRows.map Grid.ofRows
private theorem box17503_8_gram865_left_eq : splitChild? row17503Orientation.signs box17503_8_gram865_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram865_left := by decide +kernel

private def box17503_8_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram865_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram865_right : Option (Grid 11) := box17503_8_gram865_rightRows.map Grid.ofRows
private theorem box17503_8_gram865_right_eq : splitChild? row17503Orientation.signs box17503_8_gram865_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram865_right := by decide +kernel

private def box17503_8_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram865_left.bind (run row17503Orientation.signs 3 0x91a891a4a183))).map Grid.toRows)
private def box17503_8_gram866_run0 : Option (Grid 11) := box17503_8_gram866_run0Rows.map Grid.ofRows
private theorem box17503_8_gram866_run0_eq : (box17503_8_gram865_left.bind (run row17503Orientation.signs 3 0x91a891a4a183)) = box17503_8_gram866_run0 := by decide +kernel

private theorem box17503_8_gram866_run : box17503_8_gram865_left.bind (run row17503Orientation.signs 3 0x91a891a4a183) = box17503_8_gram866_run0 :=
  box17503_8_gram866_run0_eq

def box17503_8_gram866 : Tree 11 := .close 3 0x91a891a4a183
private theorem box17503_8_gram866_checked : box17503_8_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram865_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram866_run (by decide +kernel)

private def box17503_8_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram865_right.bind (run row17503Orientation.signs 8 0xa941503151a4519891a4a94153a891a8))).map Grid.toRows)
private def box17503_8_gram867_run0 : Option (Grid 11) := box17503_8_gram867_run0Rows.map Grid.ofRows
private theorem box17503_8_gram867_run0_eq : (box17503_8_gram865_right.bind (run row17503Orientation.signs 8 0xa941503151a4519891a4a94153a891a8)) = box17503_8_gram867_run0 := by decide +kernel

private theorem box17503_8_gram867_run : box17503_8_gram865_right.bind (run row17503Orientation.signs 8 0xa941503151a4519891a4a94153a891a8) = box17503_8_gram867_run0 :=
  box17503_8_gram867_run0_eq

private def box17503_8_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram867_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram867_left : Option (Grid 11) := box17503_8_gram867_leftRows.map Grid.ofRows
private theorem box17503_8_gram867_left_eq : splitChild? row17503Orientation.signs box17503_8_gram867_run0 0 0 1 8 (173611780115567) false = box17503_8_gram867_left := by decide +kernel

private def box17503_8_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram867_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram867_right : Option (Grid 11) := box17503_8_gram867_rightRows.map Grid.ofRows
private theorem box17503_8_gram867_right_eq : splitChild? row17503Orientation.signs box17503_8_gram867_run0 0 0 1 8 (173611780115567) true = box17503_8_gram867_right := by decide +kernel

private def box17503_8_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram867_left.bind (run row17503Orientation.signs 8 0x91a4a183a941a31095a3a183718387a19381a0818031))).map Grid.toRows)
private def box17503_8_gram868_run0 : Option (Grid 11) := box17503_8_gram868_run0Rows.map Grid.ofRows
private theorem box17503_8_gram868_run0_eq : (box17503_8_gram867_left.bind (run row17503Orientation.signs 8 0x91a4a183a941a31095a3a183718387a19381a0818031)) = box17503_8_gram868_run0 := by decide +kernel

private def box17503_8_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram868_run0.bind (run row17503Orientation.signs 3 0x91a4a183a941))).map Grid.toRows)
private def box17503_8_gram868_run8 : Option (Grid 11) := box17503_8_gram868_run8Rows.map Grid.ofRows
private theorem box17503_8_gram868_run8_eq : (box17503_8_gram868_run0.bind (run row17503Orientation.signs 3 0x91a4a183a941)) = box17503_8_gram868_run8 := by decide +kernel

private theorem box17503_8_gram868_run : box17503_8_gram867_left.bind (run row17503Orientation.signs 11 0x91a4a183a941a31095a3a183718387a19381a0818031) = box17503_8_gram868_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a4a183a941a31095a3a183718387a19381a0818031 box17503_8_gram868_run0_eq (box17503_8_gram868_run8_eq)

private def box17503_8_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram868_run8 0 0 1 10 (168390058943260) false).map Grid.toRows)
private def box17503_8_gram868_left : Option (Grid 11) := box17503_8_gram868_leftRows.map Grid.ofRows
private theorem box17503_8_gram868_left_eq : splitChild? row17503Orientation.signs box17503_8_gram868_run8 0 0 1 10 (168390058943260) false = box17503_8_gram868_left := by decide +kernel

private def box17503_8_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram868_run8 0 0 1 10 (168390058943260) true).map Grid.toRows)
private def box17503_8_gram868_right : Option (Grid 11) := box17503_8_gram868_rightRows.map Grid.ofRows
private theorem box17503_8_gram868_right_eq : splitChild? row17503Orientation.signs box17503_8_gram868_run8 0 0 1 10 (168390058943260) true = box17503_8_gram868_right := by decide +kernel

private def box17503_8_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram868_left.bind (run row17503Orientation.signs 5 0x619464a984a140a1a941))).map Grid.toRows)
private def box17503_8_gram869_run0 : Option (Grid 11) := box17503_8_gram869_run0Rows.map Grid.ofRows
private theorem box17503_8_gram869_run0_eq : (box17503_8_gram868_left.bind (run row17503Orientation.signs 5 0x619464a984a140a1a941)) = box17503_8_gram869_run0 := by decide +kernel

private theorem box17503_8_gram869_run : box17503_8_gram868_left.bind (run row17503Orientation.signs 5 0x619464a984a140a1a941) = box17503_8_gram869_run0 :=
  box17503_8_gram869_run0_eq

private def box17503_8_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram869_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram869_left : Option (Grid 11) := box17503_8_gram869_leftRows.map Grid.ofRows
private theorem box17503_8_gram869_left_eq : splitChild? row17503Orientation.signs box17503_8_gram869_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram869_left := by decide +kernel

private def box17503_8_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram869_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram869_right : Option (Grid 11) := box17503_8_gram869_rightRows.map Grid.ofRows
private theorem box17503_8_gram869_right_eq : splitChild? row17503Orientation.signs box17503_8_gram869_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram869_right := by decide +kernel

private def box17503_8_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram869_left.bind (run row17503Orientation.signs 8 0x7261725161302130519832956194608492a36052a3919381867165716371a941503164a995a875a853a891a861a851a8a28591a487a184a1a981a381))).map Grid.toRows)
private def box17503_8_gram870_run0 : Option (Grid 11) := box17503_8_gram870_run0Rows.map Grid.ofRows
private theorem box17503_8_gram870_run0_eq : (box17503_8_gram869_left.bind (run row17503Orientation.signs 8 0x7261725161302130519832956194608492a36052a3919381867165716371a941503164a995a875a853a891a861a851a8a28591a487a184a1a981a381)) = box17503_8_gram870_run0 := by decide +kernel

private def box17503_8_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram870_run0.bind (run row17503Orientation.signs 8 0x7261725161302130519832956194608492a36052a3919381867165716371a941503164a995a875a853a891a8))).map Grid.toRows)
private def box17503_8_gram870_run8 : Option (Grid 11) := box17503_8_gram870_run8Rows.map Grid.ofRows
private theorem box17503_8_gram870_run8_eq : (box17503_8_gram870_run0.bind (run row17503Orientation.signs 8 0x7261725161302130519832956194608492a36052a3919381867165716371a941503164a995a875a853a891a8)) = box17503_8_gram870_run8 := by decide +kernel

private def box17503_8_gram870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram870_run8.bind (run row17503Orientation.signs 8 0x7261725161302130519832956194608492a36052a391938186716571))).map Grid.toRows)
private def box17503_8_gram870_run16 : Option (Grid 11) := box17503_8_gram870_run16Rows.map Grid.ofRows
private theorem box17503_8_gram870_run16_eq : (box17503_8_gram870_run8.bind (run row17503Orientation.signs 8 0x7261725161302130519832956194608492a36052a391938186716571)) = box17503_8_gram870_run16 := by decide +kernel

private def box17503_8_gram870_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram870_run16.bind (run row17503Orientation.signs 6 0x726172516130213051983295))).map Grid.toRows)
private def box17503_8_gram870_run24 : Option (Grid 11) := box17503_8_gram870_run24Rows.map Grid.ofRows
private theorem box17503_8_gram870_run24_eq : (box17503_8_gram870_run16.bind (run row17503Orientation.signs 6 0x726172516130213051983295)) = box17503_8_gram870_run24 := by decide +kernel

private theorem box17503_8_gram870_run : box17503_8_gram869_left.bind (run row17503Orientation.signs 30 0x7261725161302130519832956194608492a36052a3919381867165716371a941503164a995a875a853a891a861a851a8a28591a487a184a1a981a381) = box17503_8_gram870_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x7261725161302130519832956194608492a36052a3919381867165716371a941503164a995a875a853a891a861a851a8a28591a487a184a1a981a381 box17503_8_gram870_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x7261725161302130519832956194608492a36052a3919381867165716371a941503164a995a875a853a891a8 box17503_8_gram870_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x7261725161302130519832956194608492a36052a391938186716571 box17503_8_gram870_run16_eq (box17503_8_gram870_run24_eq)))

def box17503_8_gram870 : Tree 11 := .close 30 0x7261725161302130519832956194608492a36052a3919381867165716371a941503164a995a875a853a891a861a851a8a28591a487a184a1a981a381
private theorem box17503_8_gram870_checked : box17503_8_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram869_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram870_run (by decide +kernel)

private def box17503_8_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram869_right.bind (run row17503Orientation.signs 8 0x605264806120659860846052867161206598619464806052867195a8659891a46194a9419031648091a460528491867195a86598a94195a891a850a8))).map Grid.toRows)
private def box17503_8_gram871_run0 : Option (Grid 11) := box17503_8_gram871_run0Rows.map Grid.ofRows
private theorem box17503_8_gram871_run0_eq : (box17503_8_gram869_right.bind (run row17503Orientation.signs 8 0x605264806120659860846052867161206598619464806052867195a8659891a46194a9419031648091a460528491867195a86598a94195a891a850a8)) = box17503_8_gram871_run0 := by decide +kernel

private def box17503_8_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram871_run0.bind (run row17503Orientation.signs 8 0x605264806120659860846052867161206598619464806052867195a8659891a46194a9419031648091a46052))).map Grid.toRows)
private def box17503_8_gram871_run8 : Option (Grid 11) := box17503_8_gram871_run8Rows.map Grid.ofRows
private theorem box17503_8_gram871_run8_eq : (box17503_8_gram871_run0.bind (run row17503Orientation.signs 8 0x605264806120659860846052867161206598619464806052867195a8659891a46194a9419031648091a46052)) = box17503_8_gram871_run8 := by decide +kernel

private def box17503_8_gram871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram871_run8.bind (run row17503Orientation.signs 8 0x605264806120659860846052867161206598619464806052867195a8))).map Grid.toRows)
private def box17503_8_gram871_run16 : Option (Grid 11) := box17503_8_gram871_run16Rows.map Grid.ofRows
private theorem box17503_8_gram871_run16_eq : (box17503_8_gram871_run8.bind (run row17503Orientation.signs 8 0x605264806120659860846052867161206598619464806052867195a8)) = box17503_8_gram871_run16 := by decide +kernel

private def box17503_8_gram871_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram871_run16.bind (run row17503Orientation.signs 6 0x605264806120659860846052))).map Grid.toRows)
private def box17503_8_gram871_run24 : Option (Grid 11) := box17503_8_gram871_run24Rows.map Grid.ofRows
private theorem box17503_8_gram871_run24_eq : (box17503_8_gram871_run16.bind (run row17503Orientation.signs 6 0x605264806120659860846052)) = box17503_8_gram871_run24 := by decide +kernel

private theorem box17503_8_gram871_run : box17503_8_gram869_right.bind (run row17503Orientation.signs 30 0x605264806120659860846052867161206598619464806052867195a8659891a46194a9419031648091a460528491867195a86598a94195a891a850a8) = box17503_8_gram871_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x605264806120659860846052867161206598619464806052867195a8659891a46194a9419031648091a460528491867195a86598a94195a891a850a8 box17503_8_gram871_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x605264806120659860846052867161206598619464806052867195a8659891a46194a9419031648091a46052 box17503_8_gram871_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x605264806120659860846052867161206598619464806052867195a8 box17503_8_gram871_run16_eq (box17503_8_gram871_run24_eq)))

private def box17503_8_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram871_run24 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram871_left : Option (Grid 11) := box17503_8_gram871_leftRows.map Grid.ofRows
private theorem box17503_8_gram871_left_eq : splitChild? row17503Orientation.signs box17503_8_gram871_run24 0 0 1 8 (161374410411196) false = box17503_8_gram871_left := by decide +kernel

private def box17503_8_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram871_run24 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram871_right : Option (Grid 11) := box17503_8_gram871_rightRows.map Grid.ofRows
private theorem box17503_8_gram871_right_eq : splitChild? row17503Orientation.signs box17503_8_gram871_run24 0 0 1 8 (161374410411196) true = box17503_8_gram871_right := by decide +kernel

private def box17503_8_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram871_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121506130631075a850a8519863946084718387a184a184914381a081908186718031))).map Grid.toRows)
private def box17503_8_gram872_run0 : Option (Grid 11) := box17503_8_gram872_run0Rows.map Grid.ofRows
private theorem box17503_8_gram872_run0_eq : (box17503_8_gram871_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121506130631075a850a8519863946084718387a184a184914381a081908186718031)) = box17503_8_gram872_run0 := by decide +kernel

private def box17503_8_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram872_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121506130631075a850a85198639460847183))).map Grid.toRows)
private def box17503_8_gram872_run8 : Option (Grid 11) := box17503_8_gram872_run8Rows.map Grid.ofRows
private theorem box17503_8_gram872_run8_eq : (box17503_8_gram872_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121506130631075a850a85198639460847183)) = box17503_8_gram872_run8 := by decide +kernel

private def box17503_8_gram872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram872_run8.bind (run row17503Orientation.signs 6 0x9062605292a16571a2512150))).map Grid.toRows)
private def box17503_8_gram872_run16 : Option (Grid 11) := box17503_8_gram872_run16Rows.map Grid.ofRows
private theorem box17503_8_gram872_run16_eq : (box17503_8_gram872_run8.bind (run row17503Orientation.signs 6 0x9062605292a16571a2512150)) = box17503_8_gram872_run16 := by decide +kernel

private theorem box17503_8_gram872_run : box17503_8_gram871_left.bind (run row17503Orientation.signs 22 0x9062605292a16571a25121506130631075a850a8519863946084718387a184a184914381a081908186718031) = box17503_8_gram872_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9062605292a16571a25121506130631075a850a8519863946084718387a184a184914381a081908186718031 box17503_8_gram872_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9062605292a16571a25121506130631075a850a85198639460847183 box17503_8_gram872_run8_eq (box17503_8_gram872_run16_eq))

def box17503_8_gram872 : Tree 11 := .close 22 0x9062605292a16571a25121506130631075a850a8519863946084718387a184a184914381a081908186718031
private theorem box17503_8_gram872_checked : box17503_8_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram871_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram872_run (by decide +kernel)

private def box17503_8_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram871_right.bind (run row17503Orientation.signs 8 0x60526571607150316130652063a975a853a851a86084708387a184a170a1a681a3819381a08186718031))).map Grid.toRows)
private def box17503_8_gram873_run0 : Option (Grid 11) := box17503_8_gram873_run0Rows.map Grid.ofRows
private theorem box17503_8_gram873_run0_eq : (box17503_8_gram871_right.bind (run row17503Orientation.signs 8 0x60526571607150316130652063a975a853a851a86084708387a184a170a1a681a3819381a08186718031)) = box17503_8_gram873_run0 := by decide +kernel

private def box17503_8_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram873_run0.bind (run row17503Orientation.signs 8 0x60526571607150316130652063a975a853a851a86084708387a1))).map Grid.toRows)
private def box17503_8_gram873_run8 : Option (Grid 11) := box17503_8_gram873_run8Rows.map Grid.ofRows
private theorem box17503_8_gram873_run8_eq : (box17503_8_gram873_run0.bind (run row17503Orientation.signs 8 0x60526571607150316130652063a975a853a851a86084708387a1)) = box17503_8_gram873_run8 := by decide +kernel

private def box17503_8_gram873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram873_run8.bind (run row17503Orientation.signs 5 0x60526571607150316130))).map Grid.toRows)
private def box17503_8_gram873_run16 : Option (Grid 11) := box17503_8_gram873_run16Rows.map Grid.ofRows
private theorem box17503_8_gram873_run16_eq : (box17503_8_gram873_run8.bind (run row17503Orientation.signs 5 0x60526571607150316130)) = box17503_8_gram873_run16 := by decide +kernel

private theorem box17503_8_gram873_run : box17503_8_gram871_right.bind (run row17503Orientation.signs 21 0x60526571607150316130652063a975a853a851a86084708387a184a170a1a681a3819381a08186718031) = box17503_8_gram873_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x60526571607150316130652063a975a853a851a86084708387a184a170a1a681a3819381a08186718031 box17503_8_gram873_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x60526571607150316130652063a975a853a851a86084708387a1 box17503_8_gram873_run8_eq (box17503_8_gram873_run16_eq))

def box17503_8_gram873 : Tree 11 := .close 21 0x60526571607150316130652063a975a853a851a86084708387a184a170a1a681a3819381a08186718031
private theorem box17503_8_gram873_checked : box17503_8_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram871_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram873_run (by decide +kernel)

def box17503_8_gram871 : Tree 11 := .split 30 0x605264806120659860846052867161206598619464806052867195a8659891a46194a9419031648091a460528491867195a86598a94195a891a850a8 1 8 (161374410411196) box17503_8_gram872 box17503_8_gram873
private theorem box17503_8_gram871_checked : box17503_8_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram869_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram871_run box17503_8_gram871_left_eq box17503_8_gram871_right_eq box17503_8_gram872_checked box17503_8_gram873_checked

def box17503_8_gram869 : Tree 11 := .split 5 0x619464a984a140a1a941 8 10 (-109726581454584) box17503_8_gram870 box17503_8_gram871
private theorem box17503_8_gram869_checked : box17503_8_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram868_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram869_run box17503_8_gram869_left_eq box17503_8_gram869_right_eq box17503_8_gram870_checked box17503_8_gram871_checked

private def box17503_8_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram868_right.bind (run row17503Orientation.signs 3 0xa19891a4a981))).map Grid.toRows)
private def box17503_8_gram874_run0 : Option (Grid 11) := box17503_8_gram874_run0Rows.map Grid.ofRows
private theorem box17503_8_gram874_run0_eq : (box17503_8_gram868_right.bind (run row17503Orientation.signs 3 0xa19891a4a981)) = box17503_8_gram874_run0 := by decide +kernel

private theorem box17503_8_gram874_run : box17503_8_gram868_right.bind (run row17503Orientation.signs 3 0xa19891a4a981) = box17503_8_gram874_run0 :=
  box17503_8_gram874_run0_eq

def box17503_8_gram874 : Tree 11 := .close 3 0xa19891a4a981
private theorem box17503_8_gram874_checked : box17503_8_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram868_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram874_run (by decide +kernel)

def box17503_8_gram868 : Tree 11 := .split 11 0x91a4a183a941a31095a3a183718387a19381a0818031 1 10 (168390058943260) box17503_8_gram869 box17503_8_gram874
private theorem box17503_8_gram868_checked : box17503_8_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram867_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram868_run box17503_8_gram868_left_eq box17503_8_gram868_right_eq box17503_8_gram869_checked box17503_8_gram874_checked

private def box17503_8_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram867_right.bind (run row17503Orientation.signs 1 0xa581))).map Grid.toRows)
private def box17503_8_gram875_run0 : Option (Grid 11) := box17503_8_gram875_run0Rows.map Grid.ofRows
private theorem box17503_8_gram875_run0_eq : (box17503_8_gram867_right.bind (run row17503Orientation.signs 1 0xa581)) = box17503_8_gram875_run0 := by decide +kernel

private theorem box17503_8_gram875_run : box17503_8_gram867_right.bind (run row17503Orientation.signs 1 0xa581) = box17503_8_gram875_run0 :=
  box17503_8_gram875_run0_eq

def box17503_8_gram875 : Tree 11 := .close 1 0xa581
private theorem box17503_8_gram875_checked : box17503_8_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram867_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram875_run (by decide +kernel)

def box17503_8_gram867 : Tree 11 := .split 8 0xa941503151a4519891a4a94153a891a8 1 8 (173611780115567) box17503_8_gram868 box17503_8_gram875
private theorem box17503_8_gram867_checked : box17503_8_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram865_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram867_run box17503_8_gram867_left_eq box17503_8_gram867_right_eq box17503_8_gram868_checked box17503_8_gram875_checked

def box17503_8_gram865 : Tree 11 := .split 2 0xa310a081 8 10 (-122349429750259) box17503_8_gram866 box17503_8_gram867
theorem box17503_8_gram865_checked : box17503_8_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram809_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram865_run box17503_8_gram865_left_eq box17503_8_gram865_right_eq box17503_8_gram866_checked box17503_8_gram867_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
