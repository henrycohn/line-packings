module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1854_run : box17503_11_gram1853_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1853_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1853_left

private def box17503_11_gram1854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1853_left 0 0 8 10 (-24707699522149) false).map Grid.toRows)
private def box17503_11_gram1854_left : Option (Grid 11) := box17503_11_gram1854_leftRows.map Grid.ofRows
private theorem box17503_11_gram1854_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1853_left 0 0 8 10 (-24707699522149) false = box17503_11_gram1854_left := by decide +kernel

private def box17503_11_gram1854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1853_left 0 0 8 10 (-24707699522149) true).map Grid.toRows)
private def box17503_11_gram1854_right : Option (Grid 11) := box17503_11_gram1854_rightRows.map Grid.ofRows
private theorem box17503_11_gram1854_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1853_left 0 0 8 10 (-24707699522149) true = box17503_11_gram1854_right := by decide +kernel

private theorem box17503_11_gram1855_run : box17503_11_gram1854_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1854_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1854_left

private def box17503_11_gram1855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1854_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1855_left : Option (Grid 11) := box17503_11_gram1855_leftRows.map Grid.ofRows
private theorem box17503_11_gram1855_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1854_left 0 0 1 8 (126722505192529) false = box17503_11_gram1855_left := by decide +kernel

private def box17503_11_gram1855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1854_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1855_right : Option (Grid 11) := box17503_11_gram1855_rightRows.map Grid.ofRows
private theorem box17503_11_gram1855_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1854_left 0 0 1 8 (126722505192529) true = box17503_11_gram1855_right := by decide +kernel

private def box17503_11_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1855_left.bind (run row17503Orientation.signs 8 0x9084904184a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram1856_run0 : Option (Grid 11) := box17503_11_gram1856_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1856_run0_eq : (box17503_11_gram1855_left.bind (run row17503Orientation.signs 8 0x9084904184a0918484a140a1a0818031)) = box17503_11_gram1856_run0 := by decide +kernel

private theorem box17503_11_gram1856_run : box17503_11_gram1855_left.bind (run row17503Orientation.signs 8 0x9084904184a0918484a140a1a0818031) = box17503_11_gram1856_run0 :=
  box17503_11_gram1856_run0_eq

private def box17503_11_gram1856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1856_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1856_left : Option (Grid 11) := box17503_11_gram1856_leftRows.map Grid.ofRows
private theorem box17503_11_gram1856_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1856_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1856_left := by decide +kernel

private def box17503_11_gram1856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1856_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1856_right : Option (Grid 11) := box17503_11_gram1856_rightRows.map Grid.ofRows
private theorem box17503_11_gram1856_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1856_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1856_right := by decide +kernel

private def box17503_11_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1856_left.bind (run row17503Orientation.signs 8 0x809490626032923121a0324043104298a28593819231403182a042a032a0a28591849381438184a082a0a250a310431050a840a1a081))).map Grid.toRows)
private def box17503_11_gram1857_run0 : Option (Grid 11) := box17503_11_gram1857_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1857_run0_eq : (box17503_11_gram1856_left.bind (run row17503Orientation.signs 8 0x809490626032923121a0324043104298a28593819231403182a042a032a0a28591849381438184a082a0a250a310431050a840a1a081)) = box17503_11_gram1857_run0 := by decide +kernel

private def box17503_11_gram1857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1857_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a0324043104298a28593819231403182a042a032a0a285918493814381))).map Grid.toRows)
private def box17503_11_gram1857_run8 : Option (Grid 11) := box17503_11_gram1857_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1857_run8_eq : (box17503_11_gram1857_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a0324043104298a28593819231403182a042a032a0a285918493814381)) = box17503_11_gram1857_run8 := by decide +kernel

private def box17503_11_gram1857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1857_run8.bind (run row17503Orientation.signs 8 0x809490626032923121a0324043104298a28593819231))).map Grid.toRows)
private def box17503_11_gram1857_run16 : Option (Grid 11) := box17503_11_gram1857_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1857_run16_eq : (box17503_11_gram1857_run8.bind (run row17503Orientation.signs 8 0x809490626032923121a0324043104298a28593819231)) = box17503_11_gram1857_run16 := by decide +kernel

private def box17503_11_gram1857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1857_run16.bind (run row17503Orientation.signs 3 0x809490626032))).map Grid.toRows)
private def box17503_11_gram1857_run24 : Option (Grid 11) := box17503_11_gram1857_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1857_run24_eq : (box17503_11_gram1857_run16.bind (run row17503Orientation.signs 3 0x809490626032)) = box17503_11_gram1857_run24 := by decide +kernel

private theorem box17503_11_gram1857_run : box17503_11_gram1856_left.bind (run row17503Orientation.signs 27 0x809490626032923121a0324043104298a28593819231403182a042a032a0a28591849381438184a082a0a250a310431050a840a1a081) = box17503_11_gram1857_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490626032923121a0324043104298a28593819231403182a042a032a0a28591849381438184a082a0a250a310431050a840a1a081 box17503_11_gram1857_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490626032923121a0324043104298a28593819231403182a042a032a0a285918493814381 box17503_11_gram1857_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490626032923121a0324043104298a28593819231 box17503_11_gram1857_run16_eq (box17503_11_gram1857_run24_eq)))

def box17503_11_gram1857 : Tree 11 := .close 27 0x809490626032923121a0324043104298a28593819231403182a042a032a0a28591849381438184a082a0a250a310431050a840a1a081
private theorem box17503_11_gram1857_checked : box17503_11_gram1857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1856_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1857_run (by decide +kernel)

private def box17503_11_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1856_right.bind (run row17503Orientation.signs 8 0xa0949052a941923191803240a92043104298a28590524381923182a042a032a021a09580a2859381908182a0a285918484a082a0a250a31050a840a1a041))).map Grid.toRows)
private def box17503_11_gram1858_run0 : Option (Grid 11) := box17503_11_gram1858_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1858_run0_eq : (box17503_11_gram1856_right.bind (run row17503Orientation.signs 8 0xa0949052a941923191803240a92043104298a28590524381923182a042a032a021a09580a2859381908182a0a285918484a082a0a250a31050a840a1a041)) = box17503_11_gram1858_run0 := by decide +kernel

private def box17503_11_gram1858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1858_run0.bind (run row17503Orientation.signs 8 0xa0949052a941923191803240a92043104298a28590524381923182a042a032a021a09580a2859381908182a0a285))).map Grid.toRows)
private def box17503_11_gram1858_run8 : Option (Grid 11) := box17503_11_gram1858_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1858_run8_eq : (box17503_11_gram1858_run0.bind (run row17503Orientation.signs 8 0xa0949052a941923191803240a92043104298a28590524381923182a042a032a021a09580a2859381908182a0a285)) = box17503_11_gram1858_run8 := by decide +kernel

private def box17503_11_gram1858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1858_run8.bind (run row17503Orientation.signs 8 0xa0949052a941923191803240a92043104298a28590524381923182a042a0))).map Grid.toRows)
private def box17503_11_gram1858_run16 : Option (Grid 11) := box17503_11_gram1858_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1858_run16_eq : (box17503_11_gram1858_run8.bind (run row17503Orientation.signs 8 0xa0949052a941923191803240a92043104298a28590524381923182a042a0)) = box17503_11_gram1858_run16 := by decide +kernel

private def box17503_11_gram1858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1858_run16.bind (run row17503Orientation.signs 7 0xa0949052a941923191803240a920))).map Grid.toRows)
private def box17503_11_gram1858_run24 : Option (Grid 11) := box17503_11_gram1858_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1858_run24_eq : (box17503_11_gram1858_run16.bind (run row17503Orientation.signs 7 0xa0949052a941923191803240a920)) = box17503_11_gram1858_run24 := by decide +kernel

private theorem box17503_11_gram1858_run : box17503_11_gram1856_right.bind (run row17503Orientation.signs 31 0xa0949052a941923191803240a92043104298a28590524381923182a042a032a021a09580a2859381908182a0a285918484a082a0a250a31050a840a1a041) = box17503_11_gram1858_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa0949052a941923191803240a92043104298a28590524381923182a042a032a021a09580a2859381908182a0a285918484a082a0a250a31050a840a1a041 box17503_11_gram1858_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa0949052a941923191803240a92043104298a28590524381923182a042a032a021a09580a2859381908182a0a285 box17503_11_gram1858_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa0949052a941923191803240a92043104298a28590524381923182a042a0 box17503_11_gram1858_run16_eq (box17503_11_gram1858_run24_eq)))

def box17503_11_gram1858 : Tree 11 := .close 31 0xa0949052a941923191803240a92043104298a28590524381923182a042a032a021a09580a2859381908182a0a285918484a082a0a250a31050a840a1a041
private theorem box17503_11_gram1858_checked : box17503_11_gram1858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1856_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1858_run (by decide +kernel)

def box17503_11_gram1856 : Tree 11 := .split 8 0x9084904184a0918484a140a1a0818031 1 10 (161947168607978) box17503_11_gram1857 box17503_11_gram1858
private theorem box17503_11_gram1856_checked : box17503_11_gram1856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1855_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1856_run box17503_11_gram1856_left_eq box17503_11_gram1856_right_eq box17503_11_gram1857_checked box17503_11_gram1858_checked

private def box17503_11_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1855_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_11_gram1859_run0 : Option (Grid 11) := box17503_11_gram1859_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1859_run0_eq : (box17503_11_gram1855_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_11_gram1859_run0 := by decide +kernel

private theorem box17503_11_gram1859_run : box17503_11_gram1855_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_11_gram1859_run0 :=
  box17503_11_gram1859_run0_eq

private def box17503_11_gram1859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1859_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1859_left : Option (Grid 11) := box17503_11_gram1859_leftRows.map Grid.ofRows
private theorem box17503_11_gram1859_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1859_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1859_left := by decide +kernel

private def box17503_11_gram1859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1859_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1859_right : Option (Grid 11) := box17503_11_gram1859_rightRows.map Grid.ofRows
private theorem box17503_11_gram1859_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1859_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1859_right := by decide +kernel

private def box17503_11_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1859_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram1860_run0 : Option (Grid 11) := box17503_11_gram1860_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1860_run0_eq : (box17503_11_gram1859_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081)) = box17503_11_gram1860_run0 := by decide +kernel

private theorem box17503_11_gram1860_run : box17503_11_gram1859_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081) = box17503_11_gram1860_run0 :=
  box17503_11_gram1860_run0_eq

private def box17503_11_gram1860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1860_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1860_left : Option (Grid 11) := box17503_11_gram1860_leftRows.map Grid.ofRows
private theorem box17503_11_gram1860_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1860_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1860_left := by decide +kernel

private def box17503_11_gram1860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1860_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1860_right : Option (Grid 11) := box17503_11_gram1860_rightRows.map Grid.ofRows
private theorem box17503_11_gram1860_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1860_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1860_right := by decide +kernel

private def box17503_11_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1860_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_11_gram1861_run0 : Option (Grid 11) := box17503_11_gram1861_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1861_run0_eq : (box17503_11_gram1860_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8)) = box17503_11_gram1861_run0 := by decide +kernel

private theorem box17503_11_gram1861_run : box17503_11_gram1860_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8) = box17503_11_gram1861_run0 :=
  box17503_11_gram1861_run0_eq

private def box17503_11_gram1861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1861_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1861_left : Option (Grid 11) := box17503_11_gram1861_leftRows.map Grid.ofRows
private theorem box17503_11_gram1861_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1861_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1861_left := by decide +kernel

private def box17503_11_gram1861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1861_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1861_right : Option (Grid 11) := box17503_11_gram1861_rightRows.map Grid.ofRows
private theorem box17503_11_gram1861_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1861_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1861_right := by decide +kernel

private def box17503_11_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1861_left.bind (run row17503Orientation.signs 8 0x905290819285918490849543958254a193814381923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1862_run0 : Option (Grid 11) := box17503_11_gram1862_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1862_run0_eq : (box17503_11_gram1861_left.bind (run row17503Orientation.signs 8 0x905290819285918490849543958254a193814381923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031)) = box17503_11_gram1862_run0 := by decide +kernel

private def box17503_11_gram1862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1862_run0.bind (run row17503Orientation.signs 8 0x905290819285918490849543958254a193814381923184a082a032a021a053a851a8))).map Grid.toRows)
private def box17503_11_gram1862_run8 : Option (Grid 11) := box17503_11_gram1862_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1862_run8_eq : (box17503_11_gram1862_run0.bind (run row17503Orientation.signs 8 0x905290819285918490849543958254a193814381923184a082a032a021a053a851a8)) = box17503_11_gram1862_run8 := by decide +kernel

private def box17503_11_gram1862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1862_run8.bind (run row17503Orientation.signs 8 0x905290819285918490849543958254a19381))).map Grid.toRows)
private def box17503_11_gram1862_run16 : Option (Grid 11) := box17503_11_gram1862_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1862_run16_eq : (box17503_11_gram1862_run8.bind (run row17503Orientation.signs 8 0x905290819285918490849543958254a19381)) = box17503_11_gram1862_run16 := by decide +kernel

private def box17503_11_gram1862_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1862_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_11_gram1862_run24 : Option (Grid 11) := box17503_11_gram1862_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1862_run24_eq : (box17503_11_gram1862_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_11_gram1862_run24 := by decide +kernel

private theorem box17503_11_gram1862_run : box17503_11_gram1861_left.bind (run row17503Orientation.signs 25 0x905290819285918490849543958254a193814381923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031) = box17503_11_gram1862_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905290819285918490849543958254a193814381923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031 box17503_11_gram1862_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905290819285918490849543958254a193814381923184a082a032a021a053a851a8 box17503_11_gram1862_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905290819285918490849543958254a19381 box17503_11_gram1862_run16_eq (box17503_11_gram1862_run24_eq)))

def box17503_11_gram1862 : Tree 11 := .close 25 0x905290819285918490849543958254a193814381923184a082a032a021a053a851a850a8918484a140a1a3819381a0818031
private theorem box17503_11_gram1862_checked : box17503_11_gram1862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1861_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1862_run (by decide +kernel)

private def box17503_11_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1861_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1863_run0 : Option (Grid 11) := box17503_11_gram1863_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1863_run0_eq : (box17503_11_gram1861_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_11_gram1863_run0 := by decide +kernel

private def box17503_11_gram1863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1863_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_11_gram1863_run8 : Option (Grid 11) := box17503_11_gram1863_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1863_run8_eq : (box17503_11_gram1863_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_11_gram1863_run8 := by decide +kernel

private def box17503_11_gram1863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1863_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram1863_run16 : Option (Grid 11) := box17503_11_gram1863_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1863_run16_eq : (box17503_11_gram1863_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram1863_run16 := by decide +kernel

private theorem box17503_11_gram1863_run : box17503_11_gram1861_right.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_11_gram1863_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_11_gram1863_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_11_gram1863_run8_eq (box17503_11_gram1863_run16_eq))

def box17503_11_gram1863 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_11_gram1863_checked : box17503_11_gram1863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1861_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1863_run (by decide +kernel)

def box17503_11_gram1861 : Tree 11 := .split 6 0xa28582a0a28582a0a25151a8 1 8 (138831440114157) box17503_11_gram1862 box17503_11_gram1863
private theorem box17503_11_gram1861_checked : box17503_11_gram1861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1860_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1861_run box17503_11_gram1861_left_eq box17503_11_gram1861_right_eq box17503_11_gram1862_checked box17503_11_gram1863_checked

private def box17503_11_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1860_right.bind (run row17503Orientation.signs 8 0x32a882a04298a285928582a0a28582a0a28582a0958091849084a25184a051a850a8a081))).map Grid.toRows)
private def box17503_11_gram1864_run0 : Option (Grid 11) := box17503_11_gram1864_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1864_run0_eq : (box17503_11_gram1860_right.bind (run row17503Orientation.signs 8 0x32a882a04298a285928582a0a28582a0a28582a0958091849084a25184a051a850a8a081)) = box17503_11_gram1864_run0 := by decide +kernel

private def box17503_11_gram1864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1864_run0.bind (run row17503Orientation.signs 8 0x32a882a04298a285928582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1864_run8 : Option (Grid 11) := box17503_11_gram1864_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1864_run8_eq : (box17503_11_gram1864_run0.bind (run row17503Orientation.signs 8 0x32a882a04298a285928582a0a28582a0a28582a0)) = box17503_11_gram1864_run8 := by decide +kernel

private def box17503_11_gram1864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1864_run8.bind (run row17503Orientation.signs 2 0x32a882a0))).map Grid.toRows)
private def box17503_11_gram1864_run16 : Option (Grid 11) := box17503_11_gram1864_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1864_run16_eq : (box17503_11_gram1864_run8.bind (run row17503Orientation.signs 2 0x32a882a0)) = box17503_11_gram1864_run16 := by decide +kernel

private theorem box17503_11_gram1864_run : box17503_11_gram1860_right.bind (run row17503Orientation.signs 18 0x32a882a04298a285928582a0a28582a0a28582a0958091849084a25184a051a850a8a081) = box17503_11_gram1864_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x32a882a04298a285928582a0a28582a0a28582a0958091849084a25184a051a850a8a081 box17503_11_gram1864_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x32a882a04298a285928582a0a28582a0a28582a0 box17503_11_gram1864_run8_eq (box17503_11_gram1864_run16_eq))

private def box17503_11_gram1864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1864_run16 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1864_left : Option (Grid 11) := box17503_11_gram1864_leftRows.map Grid.ofRows
private theorem box17503_11_gram1864_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1864_run16 0 0 1 8 (138831440114157) false = box17503_11_gram1864_left := by decide +kernel

private def box17503_11_gram1864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1864_run16 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1864_right : Option (Grid 11) := box17503_11_gram1864_rightRows.map Grid.ofRows
private theorem box17503_11_gram1864_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1864_run16 0 0 1 8 (138831440114157) true = box17503_11_gram1864_right := by decide +kernel

private def box17503_11_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1864_left.bind (run row17503Orientation.signs 8 0x4310409890524081923184a032a021a0958050a8a285918484a1a38193814381a081908140818031))).map Grid.toRows)
private def box17503_11_gram1865_run0 : Option (Grid 11) := box17503_11_gram1865_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1865_run0_eq : (box17503_11_gram1864_left.bind (run row17503Orientation.signs 8 0x4310409890524081923184a032a021a0958050a8a285918484a1a38193814381a081908140818031)) = box17503_11_gram1865_run0 := by decide +kernel

private def box17503_11_gram1865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1865_run0.bind (run row17503Orientation.signs 8 0x4310409890524081923184a032a021a0958050a8a2859184))).map Grid.toRows)
private def box17503_11_gram1865_run8 : Option (Grid 11) := box17503_11_gram1865_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1865_run8_eq : (box17503_11_gram1865_run0.bind (run row17503Orientation.signs 8 0x4310409890524081923184a032a021a0958050a8a2859184)) = box17503_11_gram1865_run8 := by decide +kernel

private def box17503_11_gram1865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1865_run8.bind (run row17503Orientation.signs 4 0x4310409890524081))).map Grid.toRows)
private def box17503_11_gram1865_run16 : Option (Grid 11) := box17503_11_gram1865_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1865_run16_eq : (box17503_11_gram1865_run8.bind (run row17503Orientation.signs 4 0x4310409890524081)) = box17503_11_gram1865_run16 := by decide +kernel

private theorem box17503_11_gram1865_run : box17503_11_gram1864_left.bind (run row17503Orientation.signs 20 0x4310409890524081923184a032a021a0958050a8a285918484a1a38193814381a081908140818031) = box17503_11_gram1865_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4310409890524081923184a032a021a0958050a8a285918484a1a38193814381a081908140818031 box17503_11_gram1865_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4310409890524081923184a032a021a0958050a8a2859184 box17503_11_gram1865_run8_eq (box17503_11_gram1865_run16_eq))

def box17503_11_gram1865 : Tree 11 := .close 20 0x4310409890524081923184a032a021a0958050a8a285918484a1a38193814381a081908140818031
private theorem box17503_11_gram1865_checked : box17503_11_gram1865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1864_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1865_run (by decide +kernel)

private def box17503_11_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1864_right.bind (run row17503Orientation.signs 8 0x8094905292859543958254a14381408184a082a053a851a850a89243a38193814381a081803142a0))).map Grid.toRows)
private def box17503_11_gram1866_run0 : Option (Grid 11) := box17503_11_gram1866_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1866_run0_eq : (box17503_11_gram1864_right.bind (run row17503Orientation.signs 8 0x8094905292859543958254a14381408184a082a053a851a850a89243a38193814381a081803142a0)) = box17503_11_gram1866_run0 := by decide +kernel

private def box17503_11_gram1866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1866_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a14381408184a082a053a851a8))).map Grid.toRows)
private def box17503_11_gram1866_run8 : Option (Grid 11) := box17503_11_gram1866_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1866_run8_eq : (box17503_11_gram1866_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a14381408184a082a053a851a8)) = box17503_11_gram1866_run8 := by decide +kernel

private def box17503_11_gram1866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1866_run8.bind (run row17503Orientation.signs 4 0x8094905292859543))).map Grid.toRows)
private def box17503_11_gram1866_run16 : Option (Grid 11) := box17503_11_gram1866_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1866_run16_eq : (box17503_11_gram1866_run8.bind (run row17503Orientation.signs 4 0x8094905292859543)) = box17503_11_gram1866_run16 := by decide +kernel

private theorem box17503_11_gram1866_run : box17503_11_gram1864_right.bind (run row17503Orientation.signs 20 0x8094905292859543958254a14381408184a082a053a851a850a89243a38193814381a081803142a0) = box17503_11_gram1866_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292859543958254a14381408184a082a053a851a850a89243a38193814381a081803142a0 box17503_11_gram1866_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292859543958254a14381408184a082a053a851a8 box17503_11_gram1866_run8_eq (box17503_11_gram1866_run16_eq))

def box17503_11_gram1866 : Tree 11 := .close 20 0x8094905292859543958254a14381408184a082a053a851a850a89243a38193814381a081803142a0
private theorem box17503_11_gram1866_checked : box17503_11_gram1866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1864_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1866_run (by decide +kernel)

def box17503_11_gram1864 : Tree 11 := .split 18 0x32a882a04298a285928582a0a28582a0a28582a0958091849084a25184a051a850a8a081 1 8 (138831440114157) box17503_11_gram1865 box17503_11_gram1866
private theorem box17503_11_gram1864_checked : box17503_11_gram1864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1860_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1864_run box17503_11_gram1864_left_eq box17503_11_gram1864_right_eq box17503_11_gram1865_checked box17503_11_gram1866_checked

def box17503_11_gram1860 : Tree 11 := .split 6 0x904151a4918484a140a1a081 8 10 (-37184014893588) box17503_11_gram1861 box17503_11_gram1864
private theorem box17503_11_gram1860_checked : box17503_11_gram1860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1859_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1860_run box17503_11_gram1860_left_eq box17503_11_gram1860_right_eq box17503_11_gram1861_checked box17503_11_gram1864_checked

private def box17503_11_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1859_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_11_gram1867_run0 : Option (Grid 11) := box17503_11_gram1867_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1867_run0_eq : (box17503_11_gram1859_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_11_gram1867_run0 := by decide +kernel

private theorem box17503_11_gram1867_run : box17503_11_gram1859_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_11_gram1867_run0 :=
  box17503_11_gram1867_run0_eq

private def box17503_11_gram1867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1867_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1867_left : Option (Grid 11) := box17503_11_gram1867_leftRows.map Grid.ofRows
private theorem box17503_11_gram1867_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1867_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1867_left := by decide +kernel

private def box17503_11_gram1867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1867_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1867_right : Option (Grid 11) := box17503_11_gram1867_rightRows.map Grid.ofRows
private theorem box17503_11_gram1867_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1867_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1867_right := by decide +kernel

private def box17503_11_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1867_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_11_gram1868_run0 : Option (Grid 11) := box17503_11_gram1868_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1868_run0_eq : (box17503_11_gram1867_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8)) = box17503_11_gram1868_run0 := by decide +kernel

private theorem box17503_11_gram1868_run : box17503_11_gram1867_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8) = box17503_11_gram1868_run0 :=
  box17503_11_gram1868_run0_eq

private def box17503_11_gram1868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1868_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1868_left : Option (Grid 11) := box17503_11_gram1868_leftRows.map Grid.ofRows
private theorem box17503_11_gram1868_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1868_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1868_left := by decide +kernel

private def box17503_11_gram1868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1868_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1868_right : Option (Grid 11) := box17503_11_gram1868_rightRows.map Grid.ofRows
private theorem box17503_11_gram1868_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1868_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1868_right := by decide +kernel

private def box17503_11_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1868_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1869_run0 : Option (Grid 11) := box17503_11_gram1869_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1869_run0_eq : (box17503_11_gram1868_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_11_gram1869_run0 := by decide +kernel

private def box17503_11_gram1869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1869_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_11_gram1869_run8 : Option (Grid 11) := box17503_11_gram1869_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1869_run8_eq : (box17503_11_gram1869_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_11_gram1869_run8 := by decide +kernel

private def box17503_11_gram1869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1869_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_11_gram1869_run16 : Option (Grid 11) := box17503_11_gram1869_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1869_run16_eq : (box17503_11_gram1869_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_11_gram1869_run16 := by decide +kernel

private theorem box17503_11_gram1869_run : box17503_11_gram1868_left.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_11_gram1869_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_11_gram1869_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_11_gram1869_run8_eq (box17503_11_gram1869_run16_eq))

def box17503_11_gram1869 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_11_gram1869_checked : box17503_11_gram1869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1868_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1869_run (by decide +kernel)

private def box17503_11_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1868_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1870_run0 : Option (Grid 11) := box17503_11_gram1870_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1870_run0_eq : (box17503_11_gram1868_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_11_gram1870_run0 := by decide +kernel

private def box17503_11_gram1870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1870_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_11_gram1870_run8 : Option (Grid 11) := box17503_11_gram1870_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1870_run8_eq : (box17503_11_gram1870_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_11_gram1870_run8 := by decide +kernel

private def box17503_11_gram1870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1870_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_11_gram1870_run16 : Option (Grid 11) := box17503_11_gram1870_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1870_run16_eq : (box17503_11_gram1870_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_11_gram1870_run16 := by decide +kernel

private theorem box17503_11_gram1870_run : box17503_11_gram1868_right.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_11_gram1870_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_11_gram1870_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_11_gram1870_run8_eq (box17503_11_gram1870_run16_eq))

def box17503_11_gram1870 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_11_gram1870_checked : box17503_11_gram1870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1868_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1870_run (by decide +kernel)

def box17503_11_gram1868 : Tree 11 := .split 6 0xa28582a0a28582a0a25151a8 1 8 (138831440114157) box17503_11_gram1869 box17503_11_gram1870
private theorem box17503_11_gram1868_checked : box17503_11_gram1868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1867_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1868_run box17503_11_gram1868_left_eq box17503_11_gram1868_right_eq box17503_11_gram1869_checked box17503_11_gram1870_checked

private def box17503_11_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1867_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a8918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram1871_run0 : Option (Grid 11) := box17503_11_gram1871_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1871_run0_eq : (box17503_11_gram1867_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a8918484a140a1a081)) = box17503_11_gram1871_run0 := by decide +kernel

private def box17503_11_gram1871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1871_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1871_run8 : Option (Grid 11) := box17503_11_gram1871_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1871_run8_eq : (box17503_11_gram1871_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_11_gram1871_run8 := by decide +kernel

private theorem box17503_11_gram1871_run : box17503_11_gram1867_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a0a251904151a8918484a140a1a081) = box17503_11_gram1871_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a251904151a8918484a140a1a081 box17503_11_gram1871_run0_eq (box17503_11_gram1871_run8_eq)

private def box17503_11_gram1871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1871_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1871_left : Option (Grid 11) := box17503_11_gram1871_leftRows.map Grid.ofRows
private theorem box17503_11_gram1871_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1871_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1871_left := by decide +kernel

private def box17503_11_gram1871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1871_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1871_right : Option (Grid 11) := box17503_11_gram1871_rightRows.map Grid.ofRows
private theorem box17503_11_gram1871_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1871_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1871_right := by decide +kernel

private def box17503_11_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1871_left.bind (run row17503Orientation.signs 8 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1a9819381438184a082a0431053a851a850a89184908484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1872_run0 : Option (Grid 11) := box17503_11_gram1872_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1872_run0_eq : (box17503_11_gram1871_left.bind (run row17503Orientation.signs 8 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1a9819381438184a082a0431053a851a850a89184908484a140a1a381a0818031)) = box17503_11_gram1872_run0 := by decide +kernel

private def box17503_11_gram1872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1872_run0.bind (run row17503Orientation.signs 8 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1a9819381438184a082a0431053a851a8))).map Grid.toRows)
private def box17503_11_gram1872_run8 : Option (Grid 11) := box17503_11_gram1872_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1872_run8_eq : (box17503_11_gram1872_run0.bind (run row17503Orientation.signs 8 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1a9819381438184a082a0431053a851a8)) = box17503_11_gram1872_run8 := by decide +kernel

private def box17503_11_gram1872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1872_run8.bind (run row17503Orientation.signs 8 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1))).map Grid.toRows)
private def box17503_11_gram1872_run16 : Option (Grid 11) := box17503_11_gram1872_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1872_run16_eq : (box17503_11_gram1872_run8.bind (run row17503Orientation.signs 8 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1)) = box17503_11_gram1872_run16 := by decide +kernel

private def box17503_11_gram1872_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1872_run16.bind (run row17503Orientation.signs 8 0x5094409343925092958290529081403182a042a0a24093a892a8))).map Grid.toRows)
private def box17503_11_gram1872_run24 : Option (Grid 11) := box17503_11_gram1872_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1872_run24_eq : (box17503_11_gram1872_run16.bind (run row17503Orientation.signs 8 0x5094409343925092958290529081403182a042a0a24093a892a8)) = box17503_11_gram1872_run24 := by decide +kernel

private def box17503_11_gram1872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1872_run24.bind (run row17503Orientation.signs 5 0x50944093439250929582))).map Grid.toRows)
private def box17503_11_gram1872_run32 : Option (Grid 11) := box17503_11_gram1872_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1872_run32_eq : (box17503_11_gram1872_run24.bind (run row17503Orientation.signs 5 0x50944093439250929582)) = box17503_11_gram1872_run32 := by decide +kernel

private theorem box17503_11_gram1872_run : box17503_11_gram1871_left.bind (run row17503Orientation.signs 37 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1a9819381438184a082a0431053a851a850a89184908484a140a1a381a0818031) = box17503_11_gram1872_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1a9819381438184a082a0431053a851a850a89184908484a140a1a381a0818031 box17503_11_gram1872_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1a9819381438184a082a0431053a851a8 box17503_11_gram1872_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1 box17503_11_gram1872_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x5094409343925092958290529081403182a042a0a24093a892a8 box17503_11_gram1872_run24_eq (box17503_11_gram1872_run32_eq))))

def box17503_11_gram1872 : Tree 11 := .close 37 0x5094409343925092958290529081403182a042a0a24093a892a832a84298a28592859184a943954354a1a9819381438184a082a0431053a851a850a89184908484a140a1a381a0818031
private theorem box17503_11_gram1872_checked : box17503_11_gram1872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1871_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1872_run (by decide +kernel)

private def box17503_11_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1871_right.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1873_run0 : Option (Grid 11) := box17503_11_gram1873_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1873_run0_eq : (box17503_11_gram1871_right.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031)) = box17503_11_gram1873_run0 := by decide +kernel

private def box17503_11_gram1873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1873_run0.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_11_gram1873_run8 : Option (Grid 11) := box17503_11_gram1873_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1873_run8_eq : (box17503_11_gram1873_run0.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381438182a053a8)) = box17503_11_gram1873_run8 := by decide +kernel

private def box17503_11_gram1873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1873_run8.bind (run row17503Orientation.signs 4 0x8094905292a89285))).map Grid.toRows)
private def box17503_11_gram1873_run16 : Option (Grid 11) := box17503_11_gram1873_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1873_run16_eq : (box17503_11_gram1873_run8.bind (run row17503Orientation.signs 4 0x8094905292a89285)) = box17503_11_gram1873_run16 := by decide +kernel

private theorem box17503_11_gram1873_run : box17503_11_gram1871_right.bind (run row17503Orientation.signs 20 0x8094905292a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031) = box17503_11_gram1873_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031 box17503_11_gram1873_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a89285a943954354a1a9819381438182a053a8 box17503_11_gram1873_run8_eq (box17503_11_gram1873_run16_eq))

def box17503_11_gram1873 : Tree 11 := .close 20 0x8094905292a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031
private theorem box17503_11_gram1873_checked : box17503_11_gram1873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1871_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1873_run (by decide +kernel)

def box17503_11_gram1871 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a0a251904151a8918484a140a1a081 1 8 (138831440114157) box17503_11_gram1872 box17503_11_gram1873
private theorem box17503_11_gram1871_checked : box17503_11_gram1871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1867_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1871_run box17503_11_gram1871_left_eq box17503_11_gram1871_right_eq box17503_11_gram1872_checked box17503_11_gram1873_checked

def box17503_11_gram1867 : Tree 11 := .split 2 0x51a4a041 8 10 (-37184014893588) box17503_11_gram1868 box17503_11_gram1871
private theorem box17503_11_gram1867_checked : box17503_11_gram1867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1859_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1867_run box17503_11_gram1867_left_eq box17503_11_gram1867_right_eq box17503_11_gram1868_checked box17503_11_gram1871_checked

def box17503_11_gram1859 : Tree 11 := .split 2 0xa0818031 1 10 (161947168607978) box17503_11_gram1860 box17503_11_gram1867
private theorem box17503_11_gram1859_checked : box17503_11_gram1859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1855_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1859_run box17503_11_gram1859_left_eq box17503_11_gram1859_right_eq box17503_11_gram1860_checked box17503_11_gram1867_checked

def box17503_11_gram1855 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1856 box17503_11_gram1859
private theorem box17503_11_gram1855_checked : box17503_11_gram1855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1854_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1855_run box17503_11_gram1855_left_eq box17503_11_gram1855_right_eq box17503_11_gram1856_checked box17503_11_gram1859_checked

private def box17503_11_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1854_right.bind (run row17503Orientation.signs 5 0x9041918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram1874_run0 : Option (Grid 11) := box17503_11_gram1874_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1874_run0_eq : (box17503_11_gram1854_right.bind (run row17503Orientation.signs 5 0x9041918484a140a1a081)) = box17503_11_gram1874_run0 := by decide +kernel

private theorem box17503_11_gram1874_run : box17503_11_gram1854_right.bind (run row17503Orientation.signs 5 0x9041918484a140a1a081) = box17503_11_gram1874_run0 :=
  box17503_11_gram1874_run0_eq

private def box17503_11_gram1874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1874_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1874_left : Option (Grid 11) := box17503_11_gram1874_leftRows.map Grid.ofRows
private theorem box17503_11_gram1874_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1874_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1874_left := by decide +kernel

private def box17503_11_gram1874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1874_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1874_right : Option (Grid 11) := box17503_11_gram1874_rightRows.map Grid.ofRows
private theorem box17503_11_gram1874_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1874_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1874_right := by decide +kernel

private def box17503_11_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1874_left.bind (run row17503Orientation.signs 8 0x50a8a28591844031a8404310843140314310403143104381403184a0431093814031a98091849084438184a0a08140818031))).map Grid.toRows)
private def box17503_11_gram1875_run0 : Option (Grid 11) := box17503_11_gram1875_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1875_run0_eq : (box17503_11_gram1874_left.bind (run row17503Orientation.signs 8 0x50a8a28591844031a8404310843140314310403143104381403184a0431093814031a98091849084438184a0a08140818031)) = box17503_11_gram1875_run0 := by decide +kernel

private def box17503_11_gram1875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1875_run0.bind (run row17503Orientation.signs 8 0x50a8a28591844031a8404310843140314310403143104381403184a0431093814031))).map Grid.toRows)
private def box17503_11_gram1875_run8 : Option (Grid 11) := box17503_11_gram1875_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1875_run8_eq : (box17503_11_gram1875_run0.bind (run row17503Orientation.signs 8 0x50a8a28591844031a8404310843140314310403143104381403184a0431093814031)) = box17503_11_gram1875_run8 := by decide +kernel

private def box17503_11_gram1875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1875_run8.bind (run row17503Orientation.signs 8 0x50a8a28591844031a8404310843140314310))).map Grid.toRows)
private def box17503_11_gram1875_run16 : Option (Grid 11) := box17503_11_gram1875_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1875_run16_eq : (box17503_11_gram1875_run8.bind (run row17503Orientation.signs 8 0x50a8a28591844031a8404310843140314310)) = box17503_11_gram1875_run16 := by decide +kernel

private def box17503_11_gram1875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1875_run16.bind (run row17503Orientation.signs 1 0x50a8))).map Grid.toRows)
private def box17503_11_gram1875_run24 : Option (Grid 11) := box17503_11_gram1875_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1875_run24_eq : (box17503_11_gram1875_run16.bind (run row17503Orientation.signs 1 0x50a8)) = box17503_11_gram1875_run24 := by decide +kernel

private theorem box17503_11_gram1875_run : box17503_11_gram1874_left.bind (run row17503Orientation.signs 25 0x50a8a28591844031a8404310843140314310403143104381403184a0431093814031a98091849084438184a0a08140818031) = box17503_11_gram1875_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x50a8a28591844031a8404310843140314310403143104381403184a0431093814031a98091849084438184a0a08140818031 box17503_11_gram1875_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x50a8a28591844031a8404310843140314310403143104381403184a0431093814031 box17503_11_gram1875_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x50a8a28591844031a8404310843140314310 box17503_11_gram1875_run16_eq (box17503_11_gram1875_run24_eq)))

private def box17503_11_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1875_run24 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1875_left : Option (Grid 11) := box17503_11_gram1875_leftRows.map Grid.ofRows
private theorem box17503_11_gram1875_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1875_run24 0 0 1 10 (161947168607978) false = box17503_11_gram1875_left := by decide +kernel

private def box17503_11_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1875_run24 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1875_right : Option (Grid 11) := box17503_11_gram1875_rightRows.map Grid.ofRows
private theorem box17503_11_gram1875_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1875_run24 0 0 1 10 (161947168607978) true = box17503_11_gram1875_right := by decide +kernel

private def box17503_11_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1875_left.bind (run row17503Orientation.signs 8 0x90626032329132a021a0a290a2502130321090a850a891849084a081804184319231403184a081a021a0a840431093a8a943a981a081a341))).map Grid.toRows)
private def box17503_11_gram1876_run0 : Option (Grid 11) := box17503_11_gram1876_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1876_run0_eq : (box17503_11_gram1875_left.bind (run row17503Orientation.signs 8 0x90626032329132a021a0a290a2502130321090a850a891849084a081804184319231403184a081a021a0a840431093a8a943a981a081a341)) = box17503_11_gram1876_run0 := by decide +kernel

private def box17503_11_gram1876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1876_run0.bind (run row17503Orientation.signs 8 0x90626032329132a021a0a290a2502130321090a850a891849084a081804184319231403184a081a0))).map Grid.toRows)
private def box17503_11_gram1876_run8 : Option (Grid 11) := box17503_11_gram1876_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1876_run8_eq : (box17503_11_gram1876_run0.bind (run row17503Orientation.signs 8 0x90626032329132a021a0a290a2502130321090a850a891849084a081804184319231403184a081a0)) = box17503_11_gram1876_run8 := by decide +kernel

private def box17503_11_gram1876_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1876_run8.bind (run row17503Orientation.signs 8 0x90626032329132a021a0a290a2502130321090a850a89184))).map Grid.toRows)
private def box17503_11_gram1876_run16 : Option (Grid 11) := box17503_11_gram1876_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1876_run16_eq : (box17503_11_gram1876_run8.bind (run row17503Orientation.signs 8 0x90626032329132a021a0a290a2502130321090a850a89184)) = box17503_11_gram1876_run16 := by decide +kernel

private def box17503_11_gram1876_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1876_run16.bind (run row17503Orientation.signs 4 0x90626032329132a0))).map Grid.toRows)
private def box17503_11_gram1876_run24 : Option (Grid 11) := box17503_11_gram1876_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1876_run24_eq : (box17503_11_gram1876_run16.bind (run row17503Orientation.signs 4 0x90626032329132a0)) = box17503_11_gram1876_run24 := by decide +kernel

private theorem box17503_11_gram1876_run : box17503_11_gram1875_left.bind (run row17503Orientation.signs 28 0x90626032329132a021a0a290a2502130321090a850a891849084a081804184319231403184a081a021a0a840431093a8a943a981a081a341) = box17503_11_gram1876_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90626032329132a021a0a290a2502130321090a850a891849084a081804184319231403184a081a021a0a840431093a8a943a981a081a341 box17503_11_gram1876_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90626032329132a021a0a290a2502130321090a850a891849084a081804184319231403184a081a0 box17503_11_gram1876_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90626032329132a021a0a290a2502130321090a850a89184 box17503_11_gram1876_run16_eq (box17503_11_gram1876_run24_eq)))

def box17503_11_gram1876 : Tree 11 := .close 28 0x90626032329132a021a0a290a2502130321090a850a891849084a081804184319231403184a081a021a0a840431093a8a943a981a081a341
private theorem box17503_11_gram1876_checked : box17503_11_gram1876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1875_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1876_run (by decide +kernel)

private def box17503_11_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1875_right.bind (run row17503Orientation.signs 8 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a0958021304310321093a851a890a851a450a4a943a341a0419031403154a021a04310))).map Grid.toRows)
private def box17503_11_gram1877_run0 : Option (Grid 11) := box17503_11_gram1877_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1877_run0_eq : (box17503_11_gram1875_right.bind (run row17503Orientation.signs 8 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a0958021304310321093a851a890a851a450a4a943a341a0419031403154a021a04310)) = box17503_11_gram1877_run0 := by decide +kernel

private def box17503_11_gram1877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1877_run0.bind (run row17503Orientation.signs 8 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a0958021304310321093a851a890a851a450a4))).map Grid.toRows)
private def box17503_11_gram1877_run8 : Option (Grid 11) := box17503_11_gram1877_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1877_run8_eq : (box17503_11_gram1877_run0.bind (run row17503Orientation.signs 8 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a0958021304310321093a851a890a851a450a4)) = box17503_11_gram1877_run8 := by decide +kernel

private def box17503_11_gram1877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1877_run8.bind (run row17503Orientation.signs 8 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a09580))).map Grid.toRows)
private def box17503_11_gram1877_run16 : Option (Grid 11) := box17503_11_gram1877_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1877_run16_eq : (box17503_11_gram1877_run8.bind (run row17503Orientation.signs 8 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a09580)) = box17503_11_gram1877_run16 := by decide +kernel

private def box17503_11_gram1877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1877_run16.bind (run row17503Orientation.signs 8 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a293))).map Grid.toRows)
private def box17503_11_gram1877_run24 : Option (Grid 11) := box17503_11_gram1877_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1877_run24_eq : (box17503_11_gram1877_run16.bind (run row17503Orientation.signs 8 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a293)) = box17503_11_gram1877_run24 := by decide +kernel

private def box17503_11_gram1877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1877_run24.bind (run row17503Orientation.signs 7 0x6073639260929052923132a0a290))).map Grid.toRows)
private def box17503_11_gram1877_run32 : Option (Grid 11) := box17503_11_gram1877_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1877_run32_eq : (box17503_11_gram1877_run24.bind (run row17503Orientation.signs 7 0x6073639260929052923132a0a290)) = box17503_11_gram1877_run32 := by decide +kernel

private theorem box17503_11_gram1877_run : box17503_11_gram1875_right.bind (run row17503Orientation.signs 39 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a0958021304310321093a851a890a851a450a4a943a341a0419031403154a021a04310) = box17503_11_gram1877_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a0958021304310321093a851a890a851a450a4a943a341a0419031403154a021a04310 box17503_11_gram1877_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a0958021304310321093a851a890a851a450a4 box17503_11_gram1877_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a09580 box17503_11_gram1877_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a293 box17503_11_gram1877_run24_eq (box17503_11_gram1877_run32_eq))))

def box17503_11_gram1877 : Tree 11 := .close 39 0x6073639260929052923132a0a2902130321070a850a49184a25487a3a29342518431923184a054a042a021a0958021304310321093a851a890a851a450a4a943a341a0419031403154a021a04310
private theorem box17503_11_gram1877_checked : box17503_11_gram1877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1875_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1877_run (by decide +kernel)

def box17503_11_gram1875 : Tree 11 := .split 25 0x50a8a28591844031a8404310843140314310403143104381403184a0431093814031a98091849084438184a0a08140818031 1 10 (161947168607978) box17503_11_gram1876 box17503_11_gram1877
private theorem box17503_11_gram1875_checked : box17503_11_gram1875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1874_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1875_run box17503_11_gram1875_left_eq box17503_11_gram1875_right_eq box17503_11_gram1876_checked box17503_11_gram1877_checked

private def box17503_11_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1874_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_11_gram1878_run0 : Option (Grid 11) := box17503_11_gram1878_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1878_run0_eq : (box17503_11_gram1874_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_11_gram1878_run0 := by decide +kernel

private theorem box17503_11_gram1878_run : box17503_11_gram1874_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_11_gram1878_run0 :=
  box17503_11_gram1878_run0_eq

private def box17503_11_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1878_run0 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1878_left : Option (Grid 11) := box17503_11_gram1878_leftRows.map Grid.ofRows
private theorem box17503_11_gram1878_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1878_run0 0 0 8 10 (-12231384150710) false = box17503_11_gram1878_left := by decide +kernel

private def box17503_11_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1878_run0 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1878_right : Option (Grid 11) := box17503_11_gram1878_rightRows.map Grid.ofRows
private theorem box17503_11_gram1878_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1878_run0 0 0 8 10 (-12231384150710) true = box17503_11_gram1878_right := by decide +kernel

private def box17503_11_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1878_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_11_gram1879_run0 : Option (Grid 11) := box17503_11_gram1879_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1879_run0_eq : (box17503_11_gram1878_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_11_gram1879_run0 := by decide +kernel

private theorem box17503_11_gram1879_run : box17503_11_gram1878_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_11_gram1879_run0 :=
  box17503_11_gram1879_run0_eq

private def box17503_11_gram1879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1879_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1879_left : Option (Grid 11) := box17503_11_gram1879_leftRows.map Grid.ofRows
private theorem box17503_11_gram1879_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1879_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1879_left := by decide +kernel

private def box17503_11_gram1879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1879_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1879_right : Option (Grid 11) := box17503_11_gram1879_rightRows.map Grid.ofRows
private theorem box17503_11_gram1879_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1879_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1879_right := by decide +kernel

private def box17503_11_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1879_left.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a28582a0a28582a032a8a28582a0a285938182a09184a25184a0431051a840a1a081))).map Grid.toRows)
private def box17503_11_gram1880_run0 : Option (Grid 11) := box17503_11_gram1880_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1880_run0_eq : (box17503_11_gram1879_left.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a28582a0a28582a032a8a28582a0a285938182a09184a25184a0431051a840a1a081)) = box17503_11_gram1880_run0 := by decide +kernel

private def box17503_11_gram1880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1880_run0.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a28582a0a28582a032a8a28582a0a2859381))).map Grid.toRows)
private def box17503_11_gram1880_run8 : Option (Grid 11) := box17503_11_gram1880_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1880_run8_eq : (box17503_11_gram1880_run0.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a28582a0a28582a032a8a28582a0a2859381)) = box17503_11_gram1880_run8 := by decide +kernel

private def box17503_11_gram1880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1880_run8.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1880_run16 : Option (Grid 11) := box17503_11_gram1880_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1880_run16_eq : (box17503_11_gram1880_run8.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a285)) = box17503_11_gram1880_run16 := by decide +kernel

private def box17503_11_gram1880_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1880_run16.bind (run row17503Orientation.signs 5 0x4298a28582a042a0a285))).map Grid.toRows)
private def box17503_11_gram1880_run24 : Option (Grid 11) := box17503_11_gram1880_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1880_run24_eq : (box17503_11_gram1880_run16.bind (run row17503Orientation.signs 5 0x4298a28582a042a0a285)) = box17503_11_gram1880_run24 := by decide +kernel

private theorem box17503_11_gram1880_run : box17503_11_gram1879_left.bind (run row17503Orientation.signs 29 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a28582a0a28582a032a8a28582a0a285938182a09184a25184a0431051a840a1a081) = box17503_11_gram1880_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a28582a0a28582a032a8a28582a0a285938182a09184a25184a0431051a840a1a081 box17503_11_gram1880_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a28582a0a28582a032a8a28582a0a2859381 box17503_11_gram1880_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a285 box17503_11_gram1880_run16_eq (box17503_11_gram1880_run24_eq)))

private def box17503_11_gram1880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1880_run24 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1880_left : Option (Grid 11) := box17503_11_gram1880_leftRows.map Grid.ofRows
private theorem box17503_11_gram1880_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1880_run24 0 0 1 8 (138831440114157) false = box17503_11_gram1880_left := by decide +kernel

private def box17503_11_gram1880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1880_run24 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1880_right : Option (Grid 11) := box17503_11_gram1880_rightRows.map Grid.ofRows
private theorem box17503_11_gram1880_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1880_run24 0 0 1 8 (138831440114157) true = box17503_11_gram1880_right := by decide +kernel

private def box17503_11_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1880_left.bind (run row17503Orientation.signs 8 0x809490626032923184a032a021a0a380a08140818031))).map Grid.toRows)
private def box17503_11_gram1881_run0 : Option (Grid 11) := box17503_11_gram1881_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1881_run0_eq : (box17503_11_gram1880_left.bind (run row17503Orientation.signs 8 0x809490626032923184a032a021a0a380a08140818031)) = box17503_11_gram1881_run0 := by decide +kernel

private def box17503_11_gram1881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1881_run0.bind (run row17503Orientation.signs 3 0x809490626032))).map Grid.toRows)
private def box17503_11_gram1881_run8 : Option (Grid 11) := box17503_11_gram1881_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1881_run8_eq : (box17503_11_gram1881_run0.bind (run row17503Orientation.signs 3 0x809490626032)) = box17503_11_gram1881_run8 := by decide +kernel

private theorem box17503_11_gram1881_run : box17503_11_gram1880_left.bind (run row17503Orientation.signs 11 0x809490626032923184a032a021a0a380a08140818031) = box17503_11_gram1881_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x809490626032923184a032a021a0a380a08140818031 box17503_11_gram1881_run0_eq (box17503_11_gram1881_run8_eq)

def box17503_11_gram1881 : Tree 11 := .close 11 0x809490626032923184a032a021a0a380a08140818031
private theorem box17503_11_gram1881_checked : box17503_11_gram1881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1880_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1881_run (by decide +kernel)

private def box17503_11_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1880_right.bind (run row17503Orientation.signs 8 0x321021a432944293438184a042a0324093a892a8a285a9439243a981a38193814381a08140819231803182a03240))).map Grid.toRows)
private def box17503_11_gram1882_run0 : Option (Grid 11) := box17503_11_gram1882_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1882_run0_eq : (box17503_11_gram1880_right.bind (run row17503Orientation.signs 8 0x321021a432944293438184a042a0324093a892a8a285a9439243a981a38193814381a08140819231803182a03240)) = box17503_11_gram1882_run0 := by decide +kernel

private def box17503_11_gram1882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1882_run0.bind (run row17503Orientation.signs 8 0x321021a432944293438184a042a0324093a892a8a285a9439243a981a381))).map Grid.toRows)
private def box17503_11_gram1882_run8 : Option (Grid 11) := box17503_11_gram1882_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1882_run8_eq : (box17503_11_gram1882_run0.bind (run row17503Orientation.signs 8 0x321021a432944293438184a042a0324093a892a8a285a9439243a981a381)) = box17503_11_gram1882_run8 := by decide +kernel

private def box17503_11_gram1882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1882_run8.bind (run row17503Orientation.signs 7 0x321021a432944293438184a042a0))).map Grid.toRows)
private def box17503_11_gram1882_run16 : Option (Grid 11) := box17503_11_gram1882_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1882_run16_eq : (box17503_11_gram1882_run8.bind (run row17503Orientation.signs 7 0x321021a432944293438184a042a0)) = box17503_11_gram1882_run16 := by decide +kernel

private theorem box17503_11_gram1882_run : box17503_11_gram1880_right.bind (run row17503Orientation.signs 23 0x321021a432944293438184a042a0324093a892a8a285a9439243a981a38193814381a08140819231803182a03240) = box17503_11_gram1882_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321021a432944293438184a042a0324093a892a8a285a9439243a981a38193814381a08140819231803182a03240 box17503_11_gram1882_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a432944293438184a042a0324093a892a8a285a9439243a981a381 box17503_11_gram1882_run8_eq (box17503_11_gram1882_run16_eq))

def box17503_11_gram1882 : Tree 11 := .close 23 0x321021a432944293438184a042a0324093a892a8a285a9439243a981a38193814381a08140819231803182a03240
private theorem box17503_11_gram1882_checked : box17503_11_gram1882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1880_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1882_run (by decide +kernel)

def box17503_11_gram1880 : Tree 11 := .split 29 0x4298a28582a042a0a285923182a0a28582a02130a28582a0a28582a0a28582a032a8a28582a0a285938182a09184a25184a0431051a840a1a081 1 8 (138831440114157) box17503_11_gram1881 box17503_11_gram1882
private theorem box17503_11_gram1880_checked : box17503_11_gram1880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1879_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1880_run box17503_11_gram1880_left_eq box17503_11_gram1880_right_eq box17503_11_gram1881_checked box17503_11_gram1882_checked

private def box17503_11_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1879_right.bind (run row17503Orientation.signs 8 0x4298a285923182a0213032a8a28582a0a28582a0a28582a0a28582a09381918450a1a25184a051a851a454a1a341a041))).map Grid.toRows)
private def box17503_11_gram1883_run0 : Option (Grid 11) := box17503_11_gram1883_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1883_run0_eq : (box17503_11_gram1879_right.bind (run row17503Orientation.signs 8 0x4298a285923182a0213032a8a28582a0a28582a0a28582a0a28582a09381918450a1a25184a051a851a454a1a341a041)) = box17503_11_gram1883_run0 := by decide +kernel

private def box17503_11_gram1883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1883_run0.bind (run row17503Orientation.signs 8 0x4298a285923182a0213032a8a28582a0a28582a0a28582a0a28582a093819184))).map Grid.toRows)
private def box17503_11_gram1883_run8 : Option (Grid 11) := box17503_11_gram1883_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1883_run8_eq : (box17503_11_gram1883_run0.bind (run row17503Orientation.signs 8 0x4298a285923182a0213032a8a28582a0a28582a0a28582a0a28582a093819184)) = box17503_11_gram1883_run8 := by decide +kernel

private def box17503_11_gram1883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1883_run8.bind (run row17503Orientation.signs 8 0x4298a285923182a0213032a8a28582a0))).map Grid.toRows)
private def box17503_11_gram1883_run16 : Option (Grid 11) := box17503_11_gram1883_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1883_run16_eq : (box17503_11_gram1883_run8.bind (run row17503Orientation.signs 8 0x4298a285923182a0213032a8a28582a0)) = box17503_11_gram1883_run16 := by decide +kernel

private theorem box17503_11_gram1883_run : box17503_11_gram1879_right.bind (run row17503Orientation.signs 24 0x4298a285923182a0213032a8a28582a0a28582a0a28582a0a28582a09381918450a1a25184a051a851a454a1a341a041) = box17503_11_gram1883_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4298a285923182a0213032a8a28582a0a28582a0a28582a0a28582a09381918450a1a25184a051a851a454a1a341a041 box17503_11_gram1883_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4298a285923182a0213032a8a28582a0a28582a0a28582a0a28582a093819184 box17503_11_gram1883_run8_eq (box17503_11_gram1883_run16_eq))

private def box17503_11_gram1883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1883_run16 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1883_left : Option (Grid 11) := box17503_11_gram1883_leftRows.map Grid.ofRows
private theorem box17503_11_gram1883_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1883_run16 0 0 1 8 (138831440114157) false = box17503_11_gram1883_left := by decide +kernel

private def box17503_11_gram1883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1883_run16 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1883_right : Option (Grid 11) := box17503_11_gram1883_rightRows.map Grid.ofRows
private theorem box17503_11_gram1883_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1883_run16 0 0 1 8 (138831440114157) true = box17503_11_gram1883_right := by decide +kernel

private def box17503_11_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1883_left.bind (run row17503Orientation.signs 8 0x43104098905243814081923184a032a021a0958095a850a8a2859184908484a140a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_11_gram1884_run0 : Option (Grid 11) := box17503_11_gram1884_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1884_run0_eq : (box17503_11_gram1883_left.bind (run row17503Orientation.signs 8 0x43104098905243814081923184a032a021a0958095a850a8a2859184908484a140a1a3819381a081803182a0)) = box17503_11_gram1884_run0 := by decide +kernel

private def box17503_11_gram1884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1884_run0.bind (run row17503Orientation.signs 8 0x43104098905243814081923184a032a021a0958095a850a8a2859184))).map Grid.toRows)
private def box17503_11_gram1884_run8 : Option (Grid 11) := box17503_11_gram1884_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1884_run8_eq : (box17503_11_gram1884_run0.bind (run row17503Orientation.signs 8 0x43104098905243814081923184a032a021a0958095a850a8a2859184)) = box17503_11_gram1884_run8 := by decide +kernel

private def box17503_11_gram1884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1884_run8.bind (run row17503Orientation.signs 6 0x431040989052438140819231))).map Grid.toRows)
private def box17503_11_gram1884_run16 : Option (Grid 11) := box17503_11_gram1884_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1884_run16_eq : (box17503_11_gram1884_run8.bind (run row17503Orientation.signs 6 0x431040989052438140819231)) = box17503_11_gram1884_run16 := by decide +kernel

private theorem box17503_11_gram1884_run : box17503_11_gram1883_left.bind (run row17503Orientation.signs 22 0x43104098905243814081923184a032a021a0958095a850a8a2859184908484a140a1a3819381a081803182a0) = box17503_11_gram1884_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x43104098905243814081923184a032a021a0958095a850a8a2859184908484a140a1a3819381a081803182a0 box17503_11_gram1884_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098905243814081923184a032a021a0958095a850a8a2859184 box17503_11_gram1884_run8_eq (box17503_11_gram1884_run16_eq))

def box17503_11_gram1884 : Tree 11 := .close 22 0x43104098905243814081923184a032a021a0958095a850a8a2859184908484a140a1a3819381a081803182a0
private theorem box17503_11_gram1884_checked : box17503_11_gram1884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1883_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1884_run (by decide +kernel)

private def box17503_11_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1883_right.bind (run row17503Orientation.signs 8 0x4210409821a44293905284a042a09580324093a892a890a850a84298a943924384a140a1a981a38193814381a081803142a0))).map Grid.toRows)
private def box17503_11_gram1885_run0 : Option (Grid 11) := box17503_11_gram1885_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1885_run0_eq : (box17503_11_gram1883_right.bind (run row17503Orientation.signs 8 0x4210409821a44293905284a042a09580324093a892a890a850a84298a943924384a140a1a981a38193814381a081803142a0)) = box17503_11_gram1885_run0 := by decide +kernel

private def box17503_11_gram1885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1885_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905284a042a09580324093a892a890a850a84298a943924384a1))).map Grid.toRows)
private def box17503_11_gram1885_run8 : Option (Grid 11) := box17503_11_gram1885_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1885_run8_eq : (box17503_11_gram1885_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905284a042a09580324093a892a890a850a84298a943924384a1)) = box17503_11_gram1885_run8 := by decide +kernel

private def box17503_11_gram1885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1885_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905284a042a095803240))).map Grid.toRows)
private def box17503_11_gram1885_run16 : Option (Grid 11) := box17503_11_gram1885_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1885_run16_eq : (box17503_11_gram1885_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905284a042a095803240)) = box17503_11_gram1885_run16 := by decide +kernel

private def box17503_11_gram1885_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1885_run16.bind (run row17503Orientation.signs 1 0x4210))).map Grid.toRows)
private def box17503_11_gram1885_run24 : Option (Grid 11) := box17503_11_gram1885_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1885_run24_eq : (box17503_11_gram1885_run16.bind (run row17503Orientation.signs 1 0x4210)) = box17503_11_gram1885_run24 := by decide +kernel

private theorem box17503_11_gram1885_run : box17503_11_gram1883_right.bind (run row17503Orientation.signs 25 0x4210409821a44293905284a042a09580324093a892a890a850a84298a943924384a140a1a981a38193814381a081803142a0) = box17503_11_gram1885_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4210409821a44293905284a042a09580324093a892a890a850a84298a943924384a140a1a981a38193814381a081803142a0 box17503_11_gram1885_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4210409821a44293905284a042a09580324093a892a890a850a84298a943924384a1 box17503_11_gram1885_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4210409821a44293905284a042a095803240 box17503_11_gram1885_run16_eq (box17503_11_gram1885_run24_eq)))

def box17503_11_gram1885 : Tree 11 := .close 25 0x4210409821a44293905284a042a09580324093a892a890a850a84298a943924384a140a1a981a38193814381a081803142a0
private theorem box17503_11_gram1885_checked : box17503_11_gram1885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1883_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1885_run (by decide +kernel)

def box17503_11_gram1883 : Tree 11 := .split 24 0x4298a285923182a0213032a8a28582a0a28582a0a28582a0a28582a09381918450a1a25184a051a851a454a1a341a041 1 8 (138831440114157) box17503_11_gram1884 box17503_11_gram1885
private theorem box17503_11_gram1883_checked : box17503_11_gram1883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1879_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1883_run box17503_11_gram1883_left_eq box17503_11_gram1883_right_eq box17503_11_gram1884_checked box17503_11_gram1885_checked

def box17503_11_gram1879 : Tree 11 := .split 1 0x51a4 1 10 (161947168607978) box17503_11_gram1880 box17503_11_gram1883
private theorem box17503_11_gram1879_checked : box17503_11_gram1879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1878_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1879_run box17503_11_gram1879_left_eq box17503_11_gram1879_right_eq box17503_11_gram1880_checked box17503_11_gram1883_checked

private def box17503_11_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1878_right.bind (run row17503Orientation.signs 4 0x51a454a8a285a081))).map Grid.toRows)
private def box17503_11_gram1886_run0 : Option (Grid 11) := box17503_11_gram1886_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1886_run0_eq : (box17503_11_gram1878_right.bind (run row17503Orientation.signs 4 0x51a454a8a285a081)) = box17503_11_gram1886_run0 := by decide +kernel

private theorem box17503_11_gram1886_run : box17503_11_gram1878_right.bind (run row17503Orientation.signs 4 0x51a454a8a285a081) = box17503_11_gram1886_run0 :=
  box17503_11_gram1886_run0_eq

private def box17503_11_gram1886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1886_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1886_left : Option (Grid 11) := box17503_11_gram1886_leftRows.map Grid.ofRows
private theorem box17503_11_gram1886_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1886_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1886_left := by decide +kernel

private def box17503_11_gram1886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1886_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1886_right : Option (Grid 11) := box17503_11_gram1886_rightRows.map Grid.ofRows
private theorem box17503_11_gram1886_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1886_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1886_right := by decide +kernel

private def box17503_11_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1886_left.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031213051a4918432544381425184a054a0a380431053a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_11_gram1887_run0 : Option (Grid 11) := box17503_11_gram1887_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1887_run0_eq : (box17503_11_gram1886_left.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031213051a4918432544381425184a054a0a380431053a851a850a840a1a381a081)) = box17503_11_gram1887_run0 := by decide +kernel

private def box17503_11_gram1887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1887_run0.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031213051a4918432544381425184a054a0))).map Grid.toRows)
private def box17503_11_gram1887_run8 : Option (Grid 11) := box17503_11_gram1887_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1887_run8_eq : (box17503_11_gram1887_run0.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031213051a4918432544381425184a054a0)) = box17503_11_gram1887_run8 := by decide +kernel

private def box17503_11_gram1887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1887_run8.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031))).map Grid.toRows)
private def box17503_11_gram1887_run16 : Option (Grid 11) := box17503_11_gram1887_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1887_run16_eq : (box17503_11_gram1887_run8.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031)) = box17503_11_gram1887_run16 := by decide +kernel

private def box17503_11_gram1887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1887_run16.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a02130))).map Grid.toRows)
private def box17503_11_gram1887_run24 : Option (Grid 11) := box17503_11_gram1887_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1887_run24_eq : (box17503_11_gram1887_run16.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a02130)) = box17503_11_gram1887_run24 := by decide +kernel

private def box17503_11_gram1887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1887_run24.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a4))).map Grid.toRows)
private def box17503_11_gram1887_run32 : Option (Grid 11) := box17503_11_gram1887_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1887_run32_eq : (box17503_11_gram1887_run24.bind (run row17503Orientation.signs 8 0xa25140312130431032a0a25140312130431051a4)) = box17503_11_gram1887_run32 := by decide +kernel

private def box17503_11_gram1887_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1887_run32.bind (run row17503Orientation.signs 2 0xa2514031))).map Grid.toRows)
private def box17503_11_gram1887_run40 : Option (Grid 11) := box17503_11_gram1887_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1887_run40_eq : (box17503_11_gram1887_run32.bind (run row17503Orientation.signs 2 0xa2514031)) = box17503_11_gram1887_run40 := by decide +kernel

private theorem box17503_11_gram1887_run : box17503_11_gram1886_left.bind (run row17503Orientation.signs 42 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031213051a4918432544381425184a054a0a380431053a851a850a840a1a381a081) = box17503_11_gram1887_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031213051a4918432544381425184a054a0a380431053a851a850a840a1a381a081 box17503_11_gram1887_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031213051a4918432544381425184a054a0 box17503_11_gram1887_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031 box17503_11_gram1887_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a02130 box17503_11_gram1887_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa25140312130431032a0a25140312130431051a4 box17503_11_gram1887_run32_eq (box17503_11_gram1887_run40_eq)))))

private def box17503_11_gram1887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1887_run40 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1887_left : Option (Grid 11) := box17503_11_gram1887_leftRows.map Grid.ofRows
private theorem box17503_11_gram1887_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1887_run40 0 0 1 8 (138831440114157) false = box17503_11_gram1887_left := by decide +kernel

private def box17503_11_gram1887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1887_run40 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1887_right : Option (Grid 11) := box17503_11_gram1887_rightRows.map Grid.ofRows
private theorem box17503_11_gram1887_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1887_run40 0 0 1 8 (138831440114157) true = box17503_11_gram1887_right := by decide +kernel

private def box17503_11_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1887_left.bind (run row17503Orientation.signs 8 0x607363926092906260329231903132a093a870a891a487a3a943a981a3819381a081))).map Grid.toRows)
private def box17503_11_gram1888_run0 : Option (Grid 11) := box17503_11_gram1888_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1888_run0_eq : (box17503_11_gram1887_left.bind (run row17503Orientation.signs 8 0x607363926092906260329231903132a093a870a891a487a3a943a981a3819381a081)) = box17503_11_gram1888_run0 := by decide +kernel

private def box17503_11_gram1888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1888_run0.bind (run row17503Orientation.signs 8 0x607363926092906260329231903132a093a8))).map Grid.toRows)
private def box17503_11_gram1888_run8 : Option (Grid 11) := box17503_11_gram1888_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1888_run8_eq : (box17503_11_gram1888_run0.bind (run row17503Orientation.signs 8 0x607363926092906260329231903132a093a8)) = box17503_11_gram1888_run8 := by decide +kernel

private def box17503_11_gram1888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1888_run8.bind (run row17503Orientation.signs 1 0x6073))).map Grid.toRows)
private def box17503_11_gram1888_run16 : Option (Grid 11) := box17503_11_gram1888_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1888_run16_eq : (box17503_11_gram1888_run8.bind (run row17503Orientation.signs 1 0x6073)) = box17503_11_gram1888_run16 := by decide +kernel

private theorem box17503_11_gram1888_run : box17503_11_gram1887_left.bind (run row17503Orientation.signs 17 0x607363926092906260329231903132a093a870a891a487a3a943a981a3819381a081) = box17503_11_gram1888_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x607363926092906260329231903132a093a870a891a487a3a943a981a3819381a081 box17503_11_gram1888_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x607363926092906260329231903132a093a8 box17503_11_gram1888_run8_eq (box17503_11_gram1888_run16_eq))

def box17503_11_gram1888 : Tree 11 := .close 17 0x607363926092906260329231903132a093a870a891a487a3a943a981a3819381a081
private theorem box17503_11_gram1888_checked : box17503_11_gram1888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1887_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1888_run (by decide +kernel)

private def box17503_11_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1887_right.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a851a870a850a8429851a487a3a943a981a3814381a08140819231803154a082a0))).map Grid.toRows)
private def box17503_11_gram1889_run0 : Option (Grid 11) := box17503_11_gram1889_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1889_run0_eq : (box17503_11_gram1887_right.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a851a870a850a8429851a487a3a943a981a3814381a08140819231803154a082a0)) = box17503_11_gram1889_run0 := by decide +kernel

private def box17503_11_gram1889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1889_run0.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a851a870a850a8429851a487a3a943a981))).map Grid.toRows)
private def box17503_11_gram1889_run8 : Option (Grid 11) := box17503_11_gram1889_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1889_run8_eq : (box17503_11_gram1889_run0.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a851a870a850a8429851a487a3a943a981)) = box17503_11_gram1889_run8 := by decide +kernel

private def box17503_11_gram1889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1889_run8.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a8))).map Grid.toRows)
private def box17503_11_gram1889_run16 : Option (Grid 11) := box17503_11_gram1889_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1889_run16_eq : (box17503_11_gram1889_run8.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a8)) = box17503_11_gram1889_run16 := by decide +kernel

private def box17503_11_gram1889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1889_run16.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a4918490842154605442938692659297819581))).map Grid.toRows)
private def box17503_11_gram1889_run24 : Option (Grid 11) := box17503_11_gram1889_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1889_run24_eq : (box17503_11_gram1889_run16.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a4918490842154605442938692659297819581)) = box17503_11_gram1889_run24 := by decide +kernel

private def box17503_11_gram1889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1889_run24.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a49184))).map Grid.toRows)
private def box17503_11_gram1889_run32 : Option (Grid 11) := box17503_11_gram1889_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1889_run32_eq : (box17503_11_gram1889_run24.bind (run row17503Orientation.signs 8 0x96519521652195802130612032106198907651a49184)) = box17503_11_gram1889_run32 := by decide +kernel

private def box17503_11_gram1889_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1889_run32.bind (run row17503Orientation.signs 3 0x965195216521))).map Grid.toRows)
private def box17503_11_gram1889_run40 : Option (Grid 11) := box17503_11_gram1889_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1889_run40_eq : (box17503_11_gram1889_run32.bind (run row17503Orientation.signs 3 0x965195216521)) = box17503_11_gram1889_run40 := by decide +kernel

private theorem box17503_11_gram1889_run : box17503_11_gram1887_right.bind (run row17503Orientation.signs 43 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a851a870a850a8429851a487a3a943a981a3814381a08140819231803154a082a0) = box17503_11_gram1889_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a851a870a850a8429851a487a3a943a981a3814381a08140819231803154a082a0 box17503_11_gram1889_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a851a870a850a8429851a487a3a943a981 box17503_11_gram1889_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a8 box17503_11_gram1889_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x96519521652195802130612032106198907651a4918490842154605442938692659297819581 box17503_11_gram1889_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x96519521652195802130612032106198907651a49184 box17503_11_gram1889_run32_eq (box17503_11_gram1889_run40_eq)))))

def box17503_11_gram1889 : Tree 11 := .close 43 0x96519521652195802130612032106198907651a49184908421546054429386926592978195819231403184a054a032a0a38095a893a851a870a850a8429851a487a3a943a981a3814381a08140819231803154a082a0
private theorem box17503_11_gram1889_checked : box17503_11_gram1889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1887_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1889_run (by decide +kernel)

def box17503_11_gram1887 : Tree 11 := .split 42 0xa25140312130431032a0a25140312130431051a49184328554a082a0a251403184a021304310328551a454a082a09381a2514031213051a4918432544381425184a054a0a380431053a851a850a840a1a381a081 1 8 (138831440114157) box17503_11_gram1888 box17503_11_gram1889
private theorem box17503_11_gram1887_checked : box17503_11_gram1887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1886_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1887_run box17503_11_gram1887_left_eq box17503_11_gram1887_right_eq box17503_11_gram1888_checked box17503_11_gram1889_checked

private def box17503_11_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1886_right.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a2512130328551a454a182a0a2512130328582a0a25153a851a4918454a184a0a38051a851a4a041))).map Grid.toRows)
private def box17503_11_gram1890_run0 : Option (Grid 11) := box17503_11_gram1890_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1890_run0_eq : (box17503_11_gram1886_right.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a2512130328551a454a182a0a2512130328582a0a25153a851a4918454a184a0a38051a851a4a041)) = box17503_11_gram1890_run0 := by decide +kernel

private def box17503_11_gram1890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1890_run0.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a2512130328551a454a182a0a2512130328582a0a25153a8))).map Grid.toRows)
private def box17503_11_gram1890_run8 : Option (Grid 11) := box17503_11_gram1890_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1890_run8_eq : (box17503_11_gram1890_run0.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a2512130328551a454a182a0a2512130328582a0a25153a8)) = box17503_11_gram1890_run8 := by decide +kernel

private def box17503_11_gram1890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1890_run8.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a2512130328551a4))).map Grid.toRows)
private def box17503_11_gram1890_run16 : Option (Grid 11) := box17503_11_gram1890_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1890_run16_eq : (box17503_11_gram1890_run8.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a2512130328551a4)) = box17503_11_gram1890_run16 := by decide +kernel

private theorem box17503_11_gram1890_run : box17503_11_gram1886_right.bind (run row17503Orientation.signs 24 0x32a0a251213032a0a2512130328551a454a182a0a2512130328582a0a25153a851a4918454a184a0a38051a851a4a041) = box17503_11_gram1890_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x32a0a251213032a0a2512130328551a454a182a0a2512130328582a0a25153a851a4918454a184a0a38051a851a4a041 box17503_11_gram1890_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x32a0a251213032a0a2512130328551a454a182a0a2512130328582a0a25153a8 box17503_11_gram1890_run8_eq (box17503_11_gram1890_run16_eq))

private def box17503_11_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1890_run16 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1890_left : Option (Grid 11) := box17503_11_gram1890_leftRows.map Grid.ofRows
private theorem box17503_11_gram1890_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1890_run16 0 0 1 8 (138831440114157) false = box17503_11_gram1890_left := by decide +kernel

private def box17503_11_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1890_run16 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1890_right : Option (Grid 11) := box17503_11_gram1890_rightRows.map Grid.ofRows
private theorem box17503_11_gram1890_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1890_run16 0 0 1 8 (138831440114157) true = box17503_11_gram1890_right := by decide +kernel

private def box17503_11_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1890_left.bind (run row17503Orientation.signs 8 0x40988094906260329231403184a032a0a380431093a89184a94384a140a1a981a38193814381a081a25180312130))).map Grid.toRows)
private def box17503_11_gram1891_run0 : Option (Grid 11) := box17503_11_gram1891_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1891_run0_eq : (box17503_11_gram1890_left.bind (run row17503Orientation.signs 8 0x40988094906260329231403184a032a0a380431093a89184a94384a140a1a981a38193814381a081a25180312130)) = box17503_11_gram1891_run0 := by decide +kernel

private def box17503_11_gram1891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1891_run0.bind (run row17503Orientation.signs 8 0x40988094906260329231403184a032a0a380431093a89184a94384a140a1))).map Grid.toRows)
private def box17503_11_gram1891_run8 : Option (Grid 11) := box17503_11_gram1891_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1891_run8_eq : (box17503_11_gram1891_run0.bind (run row17503Orientation.signs 8 0x40988094906260329231403184a032a0a380431093a89184a94384a140a1)) = box17503_11_gram1891_run8 := by decide +kernel

private def box17503_11_gram1891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1891_run8.bind (run row17503Orientation.signs 7 0x40988094906260329231403184a0))).map Grid.toRows)
private def box17503_11_gram1891_run16 : Option (Grid 11) := box17503_11_gram1891_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1891_run16_eq : (box17503_11_gram1891_run8.bind (run row17503Orientation.signs 7 0x40988094906260329231403184a0)) = box17503_11_gram1891_run16 := by decide +kernel

private theorem box17503_11_gram1891_run : box17503_11_gram1890_left.bind (run row17503Orientation.signs 23 0x40988094906260329231403184a032a0a380431093a89184a94384a140a1a981a38193814381a081a25180312130) = box17503_11_gram1891_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x40988094906260329231403184a032a0a380431093a89184a94384a140a1a981a38193814381a081a25180312130 box17503_11_gram1891_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094906260329231403184a032a0a380431093a89184a94384a140a1 box17503_11_gram1891_run8_eq (box17503_11_gram1891_run16_eq))

def box17503_11_gram1891 : Tree 11 := .close 23 0x40988094906260329231403184a032a0a380431093a89184a94384a140a1a981a38193814381a081a25180312130
private theorem box17503_11_gram1891_checked : box17503_11_gram1891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1890_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1891_run (by decide +kernel)

private def box17503_11_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1890_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a8219332a093a8a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1892_run0 : Option (Grid 11) := box17503_11_gram1892_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1892_run0_eq : (box17503_11_gram1890_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a8219332a093a8a943a981a38193814381a0818031)) = box17503_11_gram1892_run0 := by decide +kernel

private def box17503_11_gram1892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1892_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a8219332a0))).map Grid.toRows)
private def box17503_11_gram1892_run8 : Option (Grid 11) := box17503_11_gram1892_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1892_run8_eq : (box17503_11_gram1892_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a8219332a0)) = box17503_11_gram1892_run8 := by decide +kernel

private theorem box17503_11_gram1892_run : box17503_11_gram1890_right.bind (run row17503Orientation.signs 16 0x9062603292312130321090a8219332a093a8a943a981a38193814381a0818031) = box17503_11_gram1892_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9062603292312130321090a8219332a093a8a943a981a38193814381a0818031 box17503_11_gram1892_run0_eq (box17503_11_gram1892_run8_eq)

def box17503_11_gram1892 : Tree 11 := .close 16 0x9062603292312130321090a8219332a093a8a943a981a38193814381a0818031
private theorem box17503_11_gram1892_checked : box17503_11_gram1892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1890_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1892_run (by decide +kernel)

def box17503_11_gram1890 : Tree 11 := .split 24 0x32a0a251213032a0a2512130328551a454a182a0a2512130328582a0a25153a851a4918454a184a0a38051a851a4a041 1 8 (138831440114157) box17503_11_gram1891 box17503_11_gram1892
private theorem box17503_11_gram1890_checked : box17503_11_gram1890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1886_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1890_run box17503_11_gram1890_left_eq box17503_11_gram1890_right_eq box17503_11_gram1891_checked box17503_11_gram1892_checked

def box17503_11_gram1886 : Tree 11 := .split 4 0x51a454a8a285a081 1 10 (161947168607978) box17503_11_gram1887 box17503_11_gram1890
private theorem box17503_11_gram1886_checked : box17503_11_gram1886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1878_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1886_run box17503_11_gram1886_left_eq box17503_11_gram1886_right_eq box17503_11_gram1887_checked box17503_11_gram1890_checked

def box17503_11_gram1878 : Tree 11 := .split 2 0xa0818031 8 10 (-12231384150710) box17503_11_gram1879 box17503_11_gram1886
private theorem box17503_11_gram1878_checked : box17503_11_gram1878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1874_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1878_run box17503_11_gram1878_left_eq box17503_11_gram1878_right_eq box17503_11_gram1879_checked box17503_11_gram1886_checked

def box17503_11_gram1874 : Tree 11 := .split 5 0x9041918484a140a1a081 1 8 (126722505192529) box17503_11_gram1875 box17503_11_gram1878
private theorem box17503_11_gram1874_checked : box17503_11_gram1874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1854_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1874_run box17503_11_gram1874_left_eq box17503_11_gram1874_right_eq box17503_11_gram1875_checked box17503_11_gram1878_checked

def box17503_11_gram1854 : Tree 11 := .split 0 0x0 8 10 (-24707699522149) box17503_11_gram1855 box17503_11_gram1874
theorem box17503_11_gram1854_checked : box17503_11_gram1854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1853_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1854_run box17503_11_gram1854_left_eq box17503_11_gram1854_right_eq box17503_11_gram1855_checked box17503_11_gram1874_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
