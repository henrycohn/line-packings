module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1582_left.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_12_gram1583_run0 : Option (Grid 11) := box17503_12_gram1583_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1583_run0_eq : (box17503_12_gram1582_left.bind (run row17503Orientation.signs 1 0xa083)) = box17503_12_gram1583_run0 := by decide +kernel

private theorem box17503_12_gram1583_run : box17503_12_gram1582_left.bind (run row17503Orientation.signs 1 0xa083) = box17503_12_gram1583_run0 :=
  box17503_12_gram1583_run0_eq

private def box17503_12_gram1583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1583_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
private def box17503_12_gram1583_left : Option (Grid 11) := box17503_12_gram1583_leftRows.map Grid.ofRows
private theorem box17503_12_gram1583_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1583_run0 0 0 1 10 (125243122861795) false = box17503_12_gram1583_left := by decide +kernel

private def box17503_12_gram1583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1583_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
private def box17503_12_gram1583_right : Option (Grid 11) := box17503_12_gram1583_rightRows.map Grid.ofRows
private theorem box17503_12_gram1583_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1583_run0 0 0 1 10 (125243122861795) true = box17503_12_gram1583_right := by decide +kernel

private theorem box17503_12_gram1584_run : box17503_12_gram1583_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1583_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1583_left

private def box17503_12_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1583_left 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1584_left : Option (Grid 11) := box17503_12_gram1584_leftRows.map Grid.ofRows
private theorem box17503_12_gram1584_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1583_left 0 0 1 8 (127412003606019) false = box17503_12_gram1584_left := by decide +kernel

private def box17503_12_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1583_left 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1584_right : Option (Grid 11) := box17503_12_gram1584_rightRows.map Grid.ofRows
private theorem box17503_12_gram1584_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1583_left 0 0 1 8 (127412003606019) true = box17503_12_gram1584_right := by decide +kernel

private def box17503_12_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1584_left.bind (run row17503Orientation.signs 3 0x87a3a3818731))).map Grid.toRows)
private def box17503_12_gram1585_run0 : Option (Grid 11) := box17503_12_gram1585_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1585_run0_eq : (box17503_12_gram1584_left.bind (run row17503Orientation.signs 3 0x87a3a3818731)) = box17503_12_gram1585_run0 := by decide +kernel

private theorem box17503_12_gram1585_run : box17503_12_gram1584_left.bind (run row17503Orientation.signs 3 0x87a3a3818731) = box17503_12_gram1585_run0 :=
  box17503_12_gram1585_run0_eq

private def box17503_12_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1585_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1585_left : Option (Grid 11) := box17503_12_gram1585_leftRows.map Grid.ofRows
private theorem box17503_12_gram1585_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1585_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1585_left := by decide +kernel

private def box17503_12_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1585_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1585_right : Option (Grid 11) := box17503_12_gram1585_rightRows.map Grid.ofRows
private theorem box17503_12_gram1585_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1585_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1585_right := by decide +kernel

private def box17503_12_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1585_left.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_12_gram1586_run0 : Option (Grid 11) := box17503_12_gram1586_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1586_run0_eq : (box17503_12_gram1585_left.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_12_gram1586_run0 := by decide +kernel

private theorem box17503_12_gram1586_run : box17503_12_gram1585_left.bind (run row17503Orientation.signs 2 0x87a1a871) = box17503_12_gram1586_run0 :=
  box17503_12_gram1586_run0_eq

def box17503_12_gram1586 : Tree 11 := .close 2 0x87a1a871
private theorem box17503_12_gram1586_checked : box17503_12_gram1586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1585_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1586_run (by decide +kernel)

private def box17503_12_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1585_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_12_gram1587_run0 : Option (Grid 11) := box17503_12_gram1587_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1587_run0_eq : (box17503_12_gram1585_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_12_gram1587_run0 := by decide +kernel

private theorem box17503_12_gram1587_run : box17503_12_gram1585_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_12_gram1587_run0 :=
  box17503_12_gram1587_run0_eq

def box17503_12_gram1587 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_12_gram1587_checked : box17503_12_gram1587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1585_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1587_run (by decide +kernel)

def box17503_12_gram1585 : Tree 11 := .split 3 0x87a3a3818731 1 10 (112815980040712) box17503_12_gram1586 box17503_12_gram1587
private theorem box17503_12_gram1585_checked : box17503_12_gram1585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1584_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1585_run box17503_12_gram1585_left_eq box17503_12_gram1585_right_eq box17503_12_gram1586_checked box17503_12_gram1587_checked

private def box17503_12_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1584_right.bind (run row17503Orientation.signs 8 0x90315183938153a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1588_run0 : Option (Grid 11) := box17503_12_gram1588_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1588_run0_eq : (box17503_12_gram1584_right.bind (run row17503Orientation.signs 8 0x90315183938153a8918484a1a381a0818031)) = box17503_12_gram1588_run0 := by decide +kernel

private def box17503_12_gram1588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1588_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_12_gram1588_run8 : Option (Grid 11) := box17503_12_gram1588_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1588_run8_eq : (box17503_12_gram1588_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_12_gram1588_run8 := by decide +kernel

private theorem box17503_12_gram1588_run : box17503_12_gram1584_right.bind (run row17503Orientation.signs 9 0x90315183938153a8918484a1a381a0818031) = box17503_12_gram1588_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90315183938153a8918484a1a381a0818031 box17503_12_gram1588_run0_eq (box17503_12_gram1588_run8_eq)

private def box17503_12_gram1588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1588_run8 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1588_left : Option (Grid 11) := box17503_12_gram1588_leftRows.map Grid.ofRows
private theorem box17503_12_gram1588_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1588_run8 0 0 1 10 (112815980040712) false = box17503_12_gram1588_left := by decide +kernel

private def box17503_12_gram1588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1588_run8 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1588_right : Option (Grid 11) := box17503_12_gram1588_rightRows.map Grid.ofRows
private theorem box17503_12_gram1588_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1588_run8 0 0 1 10 (112815980040712) true = box17503_12_gram1588_right := by decide +kernel

private def box17503_12_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1588_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a05187a08771837083817387a175a1a25171a851a887a340a1a381))).map Grid.toRows)
private def box17503_12_gram1589_run0 : Option (Grid 11) := box17503_12_gram1589_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1589_run0_eq : (box17503_12_gram1588_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a05187a08771837083817387a175a1a25171a851a887a340a1a381)) = box17503_12_gram1589_run0 := by decide +kernel

private def box17503_12_gram1589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1589_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a05187a087718370838173))).map Grid.toRows)
private def box17503_12_gram1589_run8 : Option (Grid 11) := box17503_12_gram1589_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1589_run8_eq : (box17503_12_gram1589_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a05187a087718370838173)) = box17503_12_gram1589_run8 := by decide +kernel

private def box17503_12_gram1589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1589_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371))).map Grid.toRows)
private def box17503_12_gram1589_run16 : Option (Grid 11) := box17503_12_gram1589_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1589_run16_eq : (box17503_12_gram1589_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371)) = box17503_12_gram1589_run16 := by decide +kernel

private def box17503_12_gram1589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1589_run16.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_12_gram1589_run24 : Option (Grid 11) := box17503_12_gram1589_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1589_run24_eq : (box17503_12_gram1589_run16.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_12_gram1589_run24 := by decide +kernel

private theorem box17503_12_gram1589_run : box17503_12_gram1588_left.bind (run row17503Orientation.signs 26 0x927692857285954375a154a19781938143815371873184a082a05187a08771837083817387a175a1a25171a851a887a340a1a381) = box17503_12_gram1589_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x927692857285954375a154a19781938143815371873184a082a05187a08771837083817387a175a1a25171a851a887a340a1a381 box17503_12_gram1589_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x927692857285954375a154a19781938143815371873184a082a05187a087718370838173 box17503_12_gram1589_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x927692857285954375a154a19781938143815371 box17503_12_gram1589_run16_eq (box17503_12_gram1589_run24_eq)))

def box17503_12_gram1589 : Tree 11 := .close 26 0x927692857285954375a154a19781938143815371873184a082a05187a08771837083817387a175a1a25171a851a887a340a1a381
private theorem box17503_12_gram1589_checked : box17503_12_gram1589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1588_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1589_run (by decide +kernel)

private def box17503_12_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1588_right.bind (run row17503Orientation.signs 8 0x82a0a25151a8518353a840a1a381a041))).map Grid.toRows)
private def box17503_12_gram1590_run0 : Option (Grid 11) := box17503_12_gram1590_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1590_run0_eq : (box17503_12_gram1588_right.bind (run row17503Orientation.signs 8 0x82a0a25151a8518353a840a1a381a041)) = box17503_12_gram1590_run0 := by decide +kernel

private theorem box17503_12_gram1590_run : box17503_12_gram1588_right.bind (run row17503Orientation.signs 8 0x82a0a25151a8518353a840a1a381a041) = box17503_12_gram1590_run0 :=
  box17503_12_gram1590_run0_eq

private def box17503_12_gram1590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1590_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1590_left : Option (Grid 11) := box17503_12_gram1590_leftRows.map Grid.ofRows
private theorem box17503_12_gram1590_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1590_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1590_left := by decide +kernel

private def box17503_12_gram1590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1590_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1590_right : Option (Grid 11) := box17503_12_gram1590_rightRows.map Grid.ofRows
private theorem box17503_12_gram1590_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1590_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1590_right := by decide +kernel

private def box17503_12_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1590_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a19781748182a042a0958075a850a8a087a28591849084718387a184a082a0a28587a3a381))).map Grid.toRows)
private def box17503_12_gram1591_run0 : Option (Grid 11) := box17503_12_gram1591_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1591_run0_eq : (box17503_12_gram1590_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a19781748182a042a0958075a850a8a087a28591849084718387a184a082a0a28587a3a381)) = box17503_12_gram1591_run0 := by decide +kernel

private def box17503_12_gram1591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1591_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a19781748182a042a0958075a850a8a087a2859184))).map Grid.toRows)
private def box17503_12_gram1591_run8 : Option (Grid 11) := box17503_12_gram1591_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1591_run8_eq : (box17503_12_gram1591_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a19781748182a042a0958075a850a8a087a2859184)) = box17503_12_gram1591_run8 := by decide +kernel

private def box17503_12_gram1591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1591_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a197817481))).map Grid.toRows)
private def box17503_12_gram1591_run16 : Option (Grid 11) := box17503_12_gram1591_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1591_run16_eq : (box17503_12_gram1591_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285728574a197817481)) = box17503_12_gram1591_run16 := by decide +kernel

private def box17503_12_gram1591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1591_run16.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_12_gram1591_run24 : Option (Grid 11) := box17503_12_gram1591_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1591_run24_eq : (box17503_12_gram1591_run16.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_12_gram1591_run24 := by decide +kernel

private theorem box17503_12_gram1591_run : box17503_12_gram1590_left.bind (run row17503Orientation.signs 27 0x429882a742a772969276a2859285728574a19781748182a042a0958075a850a8a087a28591849084718387a184a082a0a28587a3a381) = box17503_12_gram1591_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429882a742a772969276a2859285728574a19781748182a042a0958075a850a8a087a28591849084718387a184a082a0a28587a3a381 box17503_12_gram1591_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a772969276a2859285728574a19781748182a042a0958075a850a8a087a2859184 box17503_12_gram1591_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a772969276a2859285728574a197817481 box17503_12_gram1591_run16_eq (box17503_12_gram1591_run24_eq)))

def box17503_12_gram1591 : Tree 11 := .close 27 0x429882a742a772969276a2859285728574a19781748182a042a0958075a850a8a087a28591849084718387a184a082a0a28587a3a381
private theorem box17503_12_gram1591_checked : box17503_12_gram1591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1590_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1591_run (by decide +kernel)

private def box17503_12_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1590_right.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a0a38032702150723075a851a870a850a8a08791847183817387a19381a25184a051a8918487a340a1a08184a0))).map Grid.toRows)
private def box17503_12_gram1592_run0 : Option (Grid 11) := box17503_12_gram1592_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1592_run0_eq : (box17503_12_gram1590_right.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a0a38032702150723075a851a870a850a8a08791847183817387a19381a25184a051a8918487a340a1a08184a0)) = box17503_12_gram1592_run0 := by decide +kernel

private def box17503_12_gram1592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1592_run0.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a0a38032702150723075a851a870a850a8a08791847183817387a19381))).map Grid.toRows)
private def box17503_12_gram1592_run8 : Option (Grid 11) := box17503_12_gram1592_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1592_run8_eq : (box17503_12_gram1592_run0.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a0a38032702150723075a851a870a850a8a08791847183817387a19381)) = box17503_12_gram1592_run8 := by decide +kernel

private def box17503_12_gram1592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1592_run8.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a0a38032702150723075a851a8))).map Grid.toRows)
private def box17503_12_gram1592_run16 : Option (Grid 11) := box17503_12_gram1592_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1592_run16_eq : (box17503_12_gram1592_run8.bind (run row17503Orientation.signs 8 0x9276728597818731923182a032a0a38032702150723075a851a8)) = box17503_12_gram1592_run16 := by decide +kernel

private def box17503_12_gram1592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1592_run16.bind (run row17503Orientation.signs 5 0x92767285978187319231))).map Grid.toRows)
private def box17503_12_gram1592_run24 : Option (Grid 11) := box17503_12_gram1592_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1592_run24_eq : (box17503_12_gram1592_run16.bind (run row17503Orientation.signs 5 0x92767285978187319231)) = box17503_12_gram1592_run24 := by decide +kernel

private theorem box17503_12_gram1592_run : box17503_12_gram1590_right.bind (run row17503Orientation.signs 29 0x9276728597818731923182a032a0a38032702150723075a851a870a850a8a08791847183817387a19381a25184a051a8918487a340a1a08184a0) = box17503_12_gram1592_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276728597818731923182a032a0a38032702150723075a851a870a850a8a08791847183817387a19381a25184a051a8918487a340a1a08184a0 box17503_12_gram1592_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276728597818731923182a032a0a38032702150723075a851a870a850a8a08791847183817387a19381 box17503_12_gram1592_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276728597818731923182a032a0a38032702150723075a851a8 box17503_12_gram1592_run16_eq (box17503_12_gram1592_run24_eq)))

def box17503_12_gram1592 : Tree 11 := .close 29 0x9276728597818731923182a032a0a38032702150723075a851a870a850a8a08791847183817387a19381a25184a051a8918487a340a1a08184a0
private theorem box17503_12_gram1592_checked : box17503_12_gram1592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1590_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1592_run (by decide +kernel)

def box17503_12_gram1590 : Tree 11 := .split 8 0x82a0a25151a8518353a840a1a381a041 8 10 (-38253123114219) box17503_12_gram1591 box17503_12_gram1592
private theorem box17503_12_gram1590_checked : box17503_12_gram1590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1588_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1590_run box17503_12_gram1590_left_eq box17503_12_gram1590_right_eq box17503_12_gram1591_checked box17503_12_gram1592_checked

def box17503_12_gram1588 : Tree 11 := .split 9 0x90315183938153a8918484a1a381a0818031 1 10 (112815980040712) box17503_12_gram1589 box17503_12_gram1590
private theorem box17503_12_gram1588_checked : box17503_12_gram1588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1584_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1588_run box17503_12_gram1588_left_eq box17503_12_gram1588_right_eq box17503_12_gram1589_checked box17503_12_gram1590_checked

def box17503_12_gram1584 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1585 box17503_12_gram1588
private theorem box17503_12_gram1584_checked : box17503_12_gram1584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1583_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1584_run box17503_12_gram1584_left_eq box17503_12_gram1584_right_eq box17503_12_gram1585_checked box17503_12_gram1588_checked

private def box17503_12_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1583_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_12_gram1593_run0 : Option (Grid 11) := box17503_12_gram1593_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1593_run0_eq : (box17503_12_gram1583_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_12_gram1593_run0 := by decide +kernel

private theorem box17503_12_gram1593_run : box17503_12_gram1583_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_12_gram1593_run0 :=
  box17503_12_gram1593_run0_eq

private def box17503_12_gram1593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1593_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1593_left : Option (Grid 11) := box17503_12_gram1593_leftRows.map Grid.ofRows
private theorem box17503_12_gram1593_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1593_run0 0 0 1 8 (127412003606019) false = box17503_12_gram1593_left := by decide +kernel

private def box17503_12_gram1593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1593_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1593_right : Option (Grid 11) := box17503_12_gram1593_rightRows.map Grid.ofRows
private theorem box17503_12_gram1593_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1593_run0 0 0 1 8 (127412003606019) true = box17503_12_gram1593_right := by decide +kernel

private def box17503_12_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1593_left.bind (run row17503Orientation.signs 8 0x438184a0403143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a040a1a08187318031))).map Grid.toRows)
private def box17503_12_gram1594_run0 : Option (Grid 11) := box17503_12_gram1594_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1594_run0_eq : (box17503_12_gram1593_left.bind (run row17503Orientation.signs 8 0x438184a0403143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a040a1a08187318031)) = box17503_12_gram1594_run0 := by decide +kernel

private def box17503_12_gram1594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1594_run0.bind (run row17503Orientation.signs 8 0x438184a0403143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04310))).map Grid.toRows)
private def box17503_12_gram1594_run8 : Option (Grid 11) := box17503_12_gram1594_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1594_run8_eq : (box17503_12_gram1594_run0.bind (run row17503Orientation.signs 8 0x438184a0403143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04310)) = box17503_12_gram1594_run8 := by decide +kernel

private def box17503_12_gram1594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1594_run8.bind (run row17503Orientation.signs 8 0x438184a0403143104381403184a043104381403184a043104381403184a04310))).map Grid.toRows)
private def box17503_12_gram1594_run16 : Option (Grid 11) := box17503_12_gram1594_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1594_run16_eq : (box17503_12_gram1594_run8.bind (run row17503Orientation.signs 8 0x438184a0403143104381403184a043104381403184a043104381403184a04310)) = box17503_12_gram1594_run16 := by decide +kernel

private def box17503_12_gram1594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1594_run16.bind (run row17503Orientation.signs 8 0x438184a0403143104381403184a04310))).map Grid.toRows)
private def box17503_12_gram1594_run24 : Option (Grid 11) := box17503_12_gram1594_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1594_run24_eq : (box17503_12_gram1594_run16.bind (run row17503Orientation.signs 8 0x438184a0403143104381403184a04310)) = box17503_12_gram1594_run24 := by decide +kernel

private theorem box17503_12_gram1594_run : box17503_12_gram1593_left.bind (run row17503Orientation.signs 32 0x438184a0403143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a040a1a08187318031) = box17503_12_gram1594_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x438184a0403143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a040a1a08187318031 box17503_12_gram1594_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x438184a0403143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04310 box17503_12_gram1594_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x438184a0403143104381403184a043104381403184a043104381403184a04310 box17503_12_gram1594_run16_eq (box17503_12_gram1594_run24_eq)))

private def box17503_12_gram1594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1594_run24 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1594_left : Option (Grid 11) := box17503_12_gram1594_leftRows.map Grid.ofRows
private theorem box17503_12_gram1594_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1594_run24 0 0 1 10 (137670265682877) false = box17503_12_gram1594_left := by decide +kernel

private def box17503_12_gram1594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1594_run24 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1594_right : Option (Grid 11) := box17503_12_gram1594_rightRows.map Grid.ofRows
private theorem box17503_12_gram1594_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1594_run24 0 0 1 10 (137670265682877) true = box17503_12_gram1594_right := by decide +kernel

private def box17503_12_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1594_left.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0213043103210a28591844381403184a082a021a0a250431050a8a08140314310))).map Grid.toRows)
private def box17503_12_gram1595_run0 : Option (Grid 11) := box17503_12_gram1595_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1595_run0_eq : (box17503_12_gram1594_left.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0213043103210a28591844381403184a082a021a0a250431050a8a08140314310)) = box17503_12_gram1595_run0 := by decide +kernel

private def box17503_12_gram1595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1595_run0.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0213043103210a28591844381403184a0))).map Grid.toRows)
private def box17503_12_gram1595_run8 : Option (Grid 11) := box17503_12_gram1595_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1595_run8_eq : (box17503_12_gram1595_run0.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0213043103210a28591844381403184a0)) = box17503_12_gram1595_run8 := by decide +kernel

private def box17503_12_gram1595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1595_run8.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0))).map Grid.toRows)
private def box17503_12_gram1595_run16 : Option (Grid 11) := box17503_12_gram1595_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1595_run16_eq : (box17503_12_gram1595_run8.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0)) = box17503_12_gram1595_run16 := by decide +kernel

private def box17503_12_gram1595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1595_run16.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210))).map Grid.toRows)
private def box17503_12_gram1595_run24 : Option (Grid 11) := box17503_12_gram1595_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1595_run24_eq : (box17503_12_gram1595_run16.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210)) = box17503_12_gram1595_run24 := by decide +kernel

private def box17503_12_gram1595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1595_run24.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a1))).map Grid.toRows)
private def box17503_12_gram1595_run32 : Option (Grid 11) := box17503_12_gram1595_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1595_run32_eq : (box17503_12_gram1595_run24.bind (run row17503Orientation.signs 8 0xa180a14081408430841043104098a0879062603287a1)) = box17503_12_gram1595_run32 := by decide +kernel

private def box17503_12_gram1595_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1595_run32.bind (run row17503Orientation.signs 3 0xa180a1408140))).map Grid.toRows)
private def box17503_12_gram1595_run40 : Option (Grid 11) := box17503_12_gram1595_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1595_run40_eq : (box17503_12_gram1595_run32.bind (run row17503Orientation.signs 3 0xa180a1408140)) = box17503_12_gram1595_run40 := by decide +kernel

private theorem box17503_12_gram1595_run : box17503_12_gram1594_left.bind (run row17503Orientation.signs 43 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0213043103210a28591844381403184a082a021a0a250431050a8a08140314310) = box17503_12_gram1595_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0213043103210a28591844381403184a082a021a0a250431050a8a08140314310 box17503_12_gram1595_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0213043103210a28591844381403184a0 box17503_12_gram1595_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0 box17503_12_gram1595_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210 box17503_12_gram1595_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa180a14081408430841043104098a0879062603287a1 box17503_12_gram1595_run32_eq (box17503_12_gram1595_run40_eq)))))

def box17503_12_gram1595 : Tree 11 := .close 43 0xa180a14081408430841043104098a0879062603287a143819231403184a032a0213043103210a285918487a39381a341403184a082a0213043103210a28591844381403184a082a021a0a250431050a8a08140314310
private theorem box17503_12_gram1595_checked : box17503_12_gram1595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1594_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1595_run (by decide +kernel)

private def box17503_12_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1594_right.bind (run row17503Orientation.signs 8 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a28591849084a98193814381403184a082a032a05180a250321050a89184a341a04121a0))).map Grid.toRows)
private def box17503_12_gram1596_run0 : Option (Grid 11) := box17503_12_gram1596_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1596_run0_eq : (box17503_12_gram1594_right.bind (run row17503Orientation.signs 8 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a28591849084a98193814381403184a082a032a05180a250321050a89184a341a04121a0)) = box17503_12_gram1596_run0 := by decide +kernel

private def box17503_12_gram1596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1596_run0.bind (run row17503Orientation.signs 8 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a28591849084a98193814381403184a082a032a0))).map Grid.toRows)
private def box17503_12_gram1596_run8 : Option (Grid 11) := box17503_12_gram1596_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1596_run8_eq : (box17503_12_gram1596_run0.bind (run row17503Orientation.signs 8 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a28591849084a98193814381403184a082a032a0)) = box17503_12_gram1596_run8 := by decide +kernel

private def box17503_12_gram1596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1596_run8.bind (run row17503Orientation.signs 8 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a2859184))).map Grid.toRows)
private def box17503_12_gram1596_run16 : Option (Grid 11) := box17503_12_gram1596_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1596_run16_eq : (box17503_12_gram1596_run8.bind (run row17503Orientation.signs 8 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a2859184)) = box17503_12_gram1596_run16 := by decide +kernel

private def box17503_12_gram1596_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1596_run16.bind (run row17503Orientation.signs 8 0x8094905295a184a095809180a94091845092905292314031))).map Grid.toRows)
private def box17503_12_gram1596_run24 : Option (Grid 11) := box17503_12_gram1596_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1596_run24_eq : (box17503_12_gram1596_run16.bind (run row17503Orientation.signs 8 0x8094905295a184a095809180a94091845092905292314031)) = box17503_12_gram1596_run24 := by decide +kernel

private def box17503_12_gram1596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1596_run24.bind (run row17503Orientation.signs 4 0x8094905295a184a0))).map Grid.toRows)
private def box17503_12_gram1596_run32 : Option (Grid 11) := box17503_12_gram1596_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1596_run32_eq : (box17503_12_gram1596_run24.bind (run row17503Orientation.signs 4 0x8094905295a184a0)) = box17503_12_gram1596_run32 := by decide +kernel

private theorem box17503_12_gram1596_run : box17503_12_gram1594_right.bind (run row17503Orientation.signs 36 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a28591849084a98193814381403184a082a032a05180a250321050a89184a341a04121a0) = box17503_12_gram1596_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a28591849084a98193814381403184a082a032a05180a250321050a89184a341a04121a0 box17503_12_gram1596_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a28591849084a98193814381403184a082a032a0 box17503_12_gram1596_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a2859184 box17503_12_gram1596_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905295a184a095809180a94091845092905292314031 box17503_12_gram1596_run24_eq (box17503_12_gram1596_run32_eq))))

def box17503_12_gram1596 : Tree 11 := .close 36 0x8094905295a184a095809180a9409184509290529231403184a032a095802130431051a8a28591849084a98193814381403184a082a032a05180a250321050a89184a341a04121a0
private theorem box17503_12_gram1596_checked : box17503_12_gram1596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1594_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1596_run (by decide +kernel)

def box17503_12_gram1594 : Tree 11 := .split 32 0x438184a0403143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a040a1a08187318031 1 10 (137670265682877) box17503_12_gram1595 box17503_12_gram1596
private theorem box17503_12_gram1594_checked : box17503_12_gram1594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1593_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1594_run box17503_12_gram1594_left_eq box17503_12_gram1594_right_eq box17503_12_gram1595_checked box17503_12_gram1596_checked

private def box17503_12_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1593_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_12_gram1597_run0 : Option (Grid 11) := box17503_12_gram1597_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1597_run0_eq : (box17503_12_gram1593_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_12_gram1597_run0 := by decide +kernel

private theorem box17503_12_gram1597_run : box17503_12_gram1593_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_12_gram1597_run0 :=
  box17503_12_gram1597_run0_eq

private def box17503_12_gram1597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1597_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1597_left : Option (Grid 11) := box17503_12_gram1597_leftRows.map Grid.ofRows
private theorem box17503_12_gram1597_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1597_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1597_left := by decide +kernel

private def box17503_12_gram1597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1597_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1597_right : Option (Grid 11) := box17503_12_gram1597_rightRows.map Grid.ofRows
private theorem box17503_12_gram1597_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1597_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1597_right := by decide +kernel

private def box17503_12_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1597_left.bind (run row17503Orientation.signs 2 0x40a1a081))).map Grid.toRows)
private def box17503_12_gram1598_run0 : Option (Grid 11) := box17503_12_gram1598_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1598_run0_eq : (box17503_12_gram1597_left.bind (run row17503Orientation.signs 2 0x40a1a081)) = box17503_12_gram1598_run0 := by decide +kernel

private theorem box17503_12_gram1598_run : box17503_12_gram1597_left.bind (run row17503Orientation.signs 2 0x40a1a081) = box17503_12_gram1598_run0 :=
  box17503_12_gram1598_run0_eq

private def box17503_12_gram1598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1598_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1598_left : Option (Grid 11) := box17503_12_gram1598_leftRows.map Grid.ofRows
private theorem box17503_12_gram1598_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1598_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1598_left := by decide +kernel

private def box17503_12_gram1598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1598_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1598_right : Option (Grid 11) := box17503_12_gram1598_rightRows.map Grid.ofRows
private theorem box17503_12_gram1598_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1598_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1598_right := by decide +kernel

private def box17503_12_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1598_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a042a0a28582a0a28582a054a1a25151a8918484a0))).map Grid.toRows)
private def box17503_12_gram1599_run0 : Option (Grid 11) := box17503_12_gram1599_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1599_run0_eq : (box17503_12_gram1598_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a042a0a28582a0a28582a054a1a25151a8918484a0)) = box17503_12_gram1599_run0 := by decide +kernel

private def box17503_12_gram1599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1599_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a042a0a285))).map Grid.toRows)
private def box17503_12_gram1599_run8 : Option (Grid 11) := box17503_12_gram1599_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1599_run8_eq : (box17503_12_gram1599_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a042a0a285)) = box17503_12_gram1599_run8 := by decide +kernel

private theorem box17503_12_gram1599_run : box17503_12_gram1598_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a042a0a28582a0a28582a054a1a25151a8918484a0) = box17503_12_gram1599_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a042a0a28582a0a28582a054a1a25151a8918484a0 box17503_12_gram1599_run0_eq (box17503_12_gram1599_run8_eq)

private def box17503_12_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1599_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1599_left : Option (Grid 11) := box17503_12_gram1599_leftRows.map Grid.ofRows
private theorem box17503_12_gram1599_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1599_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1599_left := by decide +kernel

private def box17503_12_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1599_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1599_right : Option (Grid 11) := box17503_12_gram1599_rightRows.map Grid.ofRows
private theorem box17503_12_gram1599_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1599_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1599_right := by decide +kernel

private def box17503_12_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1599_left.bind (run row17503Orientation.signs 8 0x927697a472a442939243a93274a17481938142a032a04298a285918487a384a192a1a981a3814381a0814081803182a0))).map Grid.toRows)
private def box17503_12_gram1600_run0 : Option (Grid 11) := box17503_12_gram1600_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1600_run0_eq : (box17503_12_gram1599_left.bind (run row17503Orientation.signs 8 0x927697a472a442939243a93274a17481938142a032a04298a285918487a384a192a1a981a3814381a0814081803182a0)) = box17503_12_gram1600_run0 := by decide +kernel

private def box17503_12_gram1600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1600_run0.bind (run row17503Orientation.signs 8 0x927697a472a442939243a93274a17481938142a032a04298a285918487a384a1))).map Grid.toRows)
private def box17503_12_gram1600_run8 : Option (Grid 11) := box17503_12_gram1600_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1600_run8_eq : (box17503_12_gram1600_run0.bind (run row17503Orientation.signs 8 0x927697a472a442939243a93274a17481938142a032a04298a285918487a384a1)) = box17503_12_gram1600_run8 := by decide +kernel

private def box17503_12_gram1600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1600_run8.bind (run row17503Orientation.signs 8 0x927697a472a442939243a93274a17481))).map Grid.toRows)
private def box17503_12_gram1600_run16 : Option (Grid 11) := box17503_12_gram1600_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1600_run16_eq : (box17503_12_gram1600_run8.bind (run row17503Orientation.signs 8 0x927697a472a442939243a93274a17481)) = box17503_12_gram1600_run16 := by decide +kernel

private theorem box17503_12_gram1600_run : box17503_12_gram1599_left.bind (run row17503Orientation.signs 24 0x927697a472a442939243a93274a17481938142a032a04298a285918487a384a192a1a981a3814381a0814081803182a0) = box17503_12_gram1600_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x927697a472a442939243a93274a17481938142a032a04298a285918487a384a192a1a981a3814381a0814081803182a0 box17503_12_gram1600_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x927697a472a442939243a93274a17481938142a032a04298a285918487a384a1 box17503_12_gram1600_run8_eq (box17503_12_gram1600_run16_eq))

def box17503_12_gram1600 : Tree 11 := .close 24 0x927697a472a442939243a93274a17481938142a032a04298a285918487a384a192a1a981a3814381a0814081803182a0
private theorem box17503_12_gram1600_checked : box17503_12_gram1600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1599_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1600_run (by decide +kernel)

private def box17503_12_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1599_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a0324075a851a84298a285918487a384a192a1a981a38193814381a0814081803182a0))).map Grid.toRows)
private def box17503_12_gram1601_run0 : Option (Grid 11) := box17503_12_gram1601_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1601_run0_eq : (box17503_12_gram1599_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a0324075a851a84298a285918487a384a192a1a981a38193814381a0814081803182a0)) = box17503_12_gram1601_run0 := by decide +kernel

private def box17503_12_gram1601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1601_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a0324075a851a84298a285918487a384a192a1))).map Grid.toRows)
private def box17503_12_gram1601_run8 : Option (Grid 11) := box17503_12_gram1601_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1601_run8_eq : (box17503_12_gram1601_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a0324075a851a84298a285918487a384a192a1)) = box17503_12_gram1601_run8 := by decide +kernel

private def box17503_12_gram1601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1601_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a03240))).map Grid.toRows)
private def box17503_12_gram1601_run16 : Option (Grid 11) := box17503_12_gram1601_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1601_run16_eq : (box17503_12_gram1601_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a03240)) = box17503_12_gram1601_run16 := by decide +kernel

private def box17503_12_gram1601_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1601_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28597a472a421a442939243a98274a1))).map Grid.toRows)
private def box17503_12_gram1601_run24 : Option (Grid 11) := box17503_12_gram1601_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1601_run24_eq : (box17503_12_gram1601_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28597a472a421a442939243a98274a1)) = box17503_12_gram1601_run24 := by decide +kernel

private def box17503_12_gram1601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1601_run24.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_12_gram1601_run32 : Option (Grid 11) := box17503_12_gram1601_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1601_run32_eq : (box17503_12_gram1601_run24.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_12_gram1601_run32 := by decide +kernel

private theorem box17503_12_gram1601_run : box17503_12_gram1599_right.bind (run row17503Orientation.signs 35 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a0324075a851a84298a285918487a384a192a1a981a38193814381a0814081803182a0) = box17503_12_gram1601_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a0324075a851a84298a285918487a384a192a1a981a38193814381a0814081803182a0 box17503_12_gram1601_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a0324075a851a84298a285918487a384a192a1 box17503_12_gram1601_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a03240 box17503_12_gram1601_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a772969276a28597a472a421a442939243a98274a1 box17503_12_gram1601_run24_eq (box17503_12_gram1601_run32_eq))))

def box17503_12_gram1601 : Tree 11 := .close 35 0x21a772969276a28597a472a421a442939243a98274a143817451923184a082a042a021a0324075a851a84298a285918487a384a192a1a981a38193814381a0814081803182a0
private theorem box17503_12_gram1601_checked : box17503_12_gram1601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1599_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1601_run (by decide +kernel)

def box17503_12_gram1599 : Tree 11 := .split 14 0xa28582a0a28582a042a0a28582a0a28582a054a1a25151a8918484a0 1 8 (139477666303064) box17503_12_gram1600 box17503_12_gram1601
private theorem box17503_12_gram1599_checked : box17503_12_gram1599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1598_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1599_run box17503_12_gram1599_left_eq box17503_12_gram1599_right_eq box17503_12_gram1600_checked box17503_12_gram1601_checked

private def box17503_12_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1598_right.bind (run row17503Orientation.signs 8 0x4298a285923182a021a0a28582a0a28582a0a285328582a0a28582a0918454a19381a25184a053a851a8918440a1a381a08184a0))).map Grid.toRows)
private def box17503_12_gram1602_run0 : Option (Grid 11) := box17503_12_gram1602_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1602_run0_eq : (box17503_12_gram1598_right.bind (run row17503Orientation.signs 8 0x4298a285923182a021a0a28582a0a28582a0a285328582a0a28582a0918454a19381a25184a053a851a8918440a1a381a08184a0)) = box17503_12_gram1602_run0 := by decide +kernel

private def box17503_12_gram1602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1602_run0.bind (run row17503Orientation.signs 8 0x4298a285923182a021a0a28582a0a28582a0a285328582a0a28582a0918454a19381a251))).map Grid.toRows)
private def box17503_12_gram1602_run8 : Option (Grid 11) := box17503_12_gram1602_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1602_run8_eq : (box17503_12_gram1602_run0.bind (run row17503Orientation.signs 8 0x4298a285923182a021a0a28582a0a28582a0a285328582a0a28582a0918454a19381a251)) = box17503_12_gram1602_run8 := by decide +kernel

private def box17503_12_gram1602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1602_run8.bind (run row17503Orientation.signs 8 0x4298a285923182a021a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1602_run16 : Option (Grid 11) := box17503_12_gram1602_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1602_run16_eq : (box17503_12_gram1602_run8.bind (run row17503Orientation.signs 8 0x4298a285923182a021a0a28582a0a28582a0a285)) = box17503_12_gram1602_run16 := by decide +kernel

private def box17503_12_gram1602_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1602_run16.bind (run row17503Orientation.signs 2 0x4298a285))).map Grid.toRows)
private def box17503_12_gram1602_run24 : Option (Grid 11) := box17503_12_gram1602_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1602_run24_eq : (box17503_12_gram1602_run16.bind (run row17503Orientation.signs 2 0x4298a285)) = box17503_12_gram1602_run24 := by decide +kernel

private theorem box17503_12_gram1602_run : box17503_12_gram1598_right.bind (run row17503Orientation.signs 26 0x4298a285923182a021a0a28582a0a28582a0a285328582a0a28582a0918454a19381a25184a053a851a8918440a1a381a08184a0) = box17503_12_gram1602_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4298a285923182a021a0a28582a0a28582a0a285328582a0a28582a0918454a19381a25184a053a851a8918440a1a381a08184a0 box17503_12_gram1602_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4298a285923182a021a0a28582a0a28582a0a285328582a0a28582a0918454a19381a251 box17503_12_gram1602_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4298a285923182a021a0a28582a0a28582a0a285 box17503_12_gram1602_run16_eq (box17503_12_gram1602_run24_eq)))

private def box17503_12_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1602_run24 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1602_left : Option (Grid 11) := box17503_12_gram1602_leftRows.map Grid.ofRows
private theorem box17503_12_gram1602_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1602_run24 0 0 1 8 (139477666303064) false = box17503_12_gram1602_left := by decide +kernel

private def box17503_12_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1602_run24 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1602_right : Option (Grid 11) := box17503_12_gram1602_rightRows.map Grid.ofRows
private theorem box17503_12_gram1602_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1602_run24 0 0 1 8 (139477666303064) true = box17503_12_gram1602_right := by decide +kernel

private def box17503_12_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1602_left.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a0a381a0818031))).map Grid.toRows)
private def box17503_12_gram1603_run0 : Option (Grid 11) := box17503_12_gram1603_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1603_run0_eq : (box17503_12_gram1602_left.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a0a381a0818031)) = box17503_12_gram1603_run0 := by decide +kernel

private def box17503_12_gram1603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1603_run0.bind (run row17503Orientation.signs 3 0x809490626032))).map Grid.toRows)
private def box17503_12_gram1603_run8 : Option (Grid 11) := box17503_12_gram1603_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1603_run8_eq : (box17503_12_gram1603_run0.bind (run row17503Orientation.signs 3 0x809490626032)) = box17503_12_gram1603_run8 := by decide +kernel

private theorem box17503_12_gram1603_run : box17503_12_gram1602_left.bind (run row17503Orientation.signs 11 0x80949062603290814081923184a032a0a381a0818031) = box17503_12_gram1603_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x80949062603290814081923184a032a0a381a0818031 box17503_12_gram1603_run0_eq (box17503_12_gram1603_run8_eq)

def box17503_12_gram1603 : Tree 11 := .close 11 0x80949062603290814081923184a032a0a381a0818031
private theorem box17503_12_gram1603_checked : box17503_12_gram1603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1602_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1603_run (by decide +kernel)

private def box17503_12_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1602_right.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a03240743075a851a84298a28587a39243a38193814381a0814081803182a042a0))).map Grid.toRows)
private def box17503_12_gram1604_run0 : Option (Grid 11) := box17503_12_gram1604_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1604_run0_eq : (box17503_12_gram1602_right.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a03240743075a851a84298a28587a39243a38193814381a0814081803182a042a0)) = box17503_12_gram1604_run0 := by decide +kernel

private def box17503_12_gram1604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1604_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a03240743075a851a84298a28587a39243))).map Grid.toRows)
private def box17503_12_gram1604_run8 : Option (Grid 11) := box17503_12_gram1604_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1604_run8_eq : (box17503_12_gram1604_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a03240743075a851a84298a28587a39243)) = box17503_12_gram1604_run8 := by decide +kernel

private def box17503_12_gram1604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1604_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a0))).map Grid.toRows)
private def box17503_12_gram1604_run16 : Option (Grid 11) := box17503_12_gram1604_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1604_run16_eq : (box17503_12_gram1604_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a0)) = box17503_12_gram1604_run16 := by decide +kernel

private def box17503_12_gram1604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1604_run16.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a442939243a98287a1))).map Grid.toRows)
private def box17503_12_gram1604_run24 : Option (Grid 11) := box17503_12_gram1604_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1604_run24_eq : (box17503_12_gram1604_run16.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a442939243a98287a1)) = box17503_12_gram1604_run24 := by decide +kernel

private def box17503_12_gram1604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1604_run24.bind (run row17503Orientation.signs 4 0x21a7a28772969276))).map Grid.toRows)
private def box17503_12_gram1604_run32 : Option (Grid 11) := box17503_12_gram1604_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1604_run32_eq : (box17503_12_gram1604_run24.bind (run row17503Orientation.signs 4 0x21a7a28772969276)) = box17503_12_gram1604_run32 := by decide +kernel

private theorem box17503_12_gram1604_run : box17503_12_gram1602_right.bind (run row17503Orientation.signs 36 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a03240743075a851a84298a28587a39243a38193814381a0814081803182a042a0) = box17503_12_gram1604_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a03240743075a851a84298a28587a39243a38193814381a0814081803182a042a0 box17503_12_gram1604_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a03240743075a851a84298a28587a39243 box17503_12_gram1604_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a0 box17503_12_gram1604_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7a28772969276a28597a472a421a442939243a98287a1 box17503_12_gram1604_run24_eq (box17503_12_gram1604_run32_eq))))

def box17503_12_gram1604 : Tree 11 := .close 36 0x21a7a28772969276a28597a472a421a442939243a98287a174a143817451923184a082a042a021a03240743075a851a84298a28587a39243a38193814381a0814081803182a042a0
private theorem box17503_12_gram1604_checked : box17503_12_gram1604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1602_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1604_run (by decide +kernel)

def box17503_12_gram1602 : Tree 11 := .split 26 0x4298a285923182a021a0a28582a0a28582a0a285328582a0a28582a0918454a19381a25184a053a851a8918440a1a381a08184a0 1 8 (139477666303064) box17503_12_gram1603 box17503_12_gram1604
private theorem box17503_12_gram1602_checked : box17503_12_gram1602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1598_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1602_run box17503_12_gram1602_left_eq box17503_12_gram1602_right_eq box17503_12_gram1603_checked box17503_12_gram1604_checked

def box17503_12_gram1598 : Tree 11 := .split 2 0x40a1a081 8 10 (-38253123114219) box17503_12_gram1599 box17503_12_gram1602
private theorem box17503_12_gram1598_checked : box17503_12_gram1598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1597_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1598_run box17503_12_gram1598_left_eq box17503_12_gram1598_right_eq box17503_12_gram1599_checked box17503_12_gram1602_checked

private def box17503_12_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1597_right.bind (run row17503Orientation.signs 3 0x51a484a1a041))).map Grid.toRows)
private def box17503_12_gram1605_run0 : Option (Grid 11) := box17503_12_gram1605_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1605_run0_eq : (box17503_12_gram1597_right.bind (run row17503Orientation.signs 3 0x51a484a1a041)) = box17503_12_gram1605_run0 := by decide +kernel

private theorem box17503_12_gram1605_run : box17503_12_gram1597_right.bind (run row17503Orientation.signs 3 0x51a484a1a041) = box17503_12_gram1605_run0 :=
  box17503_12_gram1605_run0_eq

private def box17503_12_gram1605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1605_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1605_left : Option (Grid 11) := box17503_12_gram1605_leftRows.map Grid.ofRows
private theorem box17503_12_gram1605_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1605_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1605_left := by decide +kernel

private def box17503_12_gram1605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1605_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1605_right : Option (Grid 11) := box17503_12_gram1605_rightRows.map Grid.ofRows
private theorem box17503_12_gram1605_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1605_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1605_right := by decide +kernel

private def box17503_12_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1605_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_12_gram1606_run0 : Option (Grid 11) := box17503_12_gram1606_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1606_run0_eq : (box17503_12_gram1605_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8)) = box17503_12_gram1606_run0 := by decide +kernel

private theorem box17503_12_gram1606_run : box17503_12_gram1605_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8) = box17503_12_gram1606_run0 :=
  box17503_12_gram1606_run0_eq

private def box17503_12_gram1606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1606_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1606_left : Option (Grid 11) := box17503_12_gram1606_leftRows.map Grid.ofRows
private theorem box17503_12_gram1606_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1606_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1606_left := by decide +kernel

private def box17503_12_gram1606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1606_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1606_right : Option (Grid 11) := box17503_12_gram1606_rightRows.map Grid.ofRows
private theorem box17503_12_gram1606_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1606_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1606_right := by decide +kernel

private def box17503_12_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1606_left.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a28591844081923184a082a042a032a021a0a285918484a1a38193814381a0814081803182a0))).map Grid.toRows)
private def box17503_12_gram1607_run0 : Option (Grid 11) := box17503_12_gram1607_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1607_run0_eq : (box17503_12_gram1606_left.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a28591844081923184a082a042a032a021a0a285918484a1a38193814381a0814081803182a0)) = box17503_12_gram1607_run0 := by decide +kernel

private def box17503_12_gram1607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1607_run0.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a28591844081923184a082a042a032a021a0a2859184))).map Grid.toRows)
private def box17503_12_gram1607_run8 : Option (Grid 11) := box17503_12_gram1607_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1607_run8_eq : (box17503_12_gram1607_run0.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a28591844081923184a082a042a032a021a0a2859184)) = box17503_12_gram1607_run8 := by decide +kernel

private def box17503_12_gram1607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1607_run8.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a28591844081))).map Grid.toRows)
private def box17503_12_gram1607_run16 : Option (Grid 11) := box17503_12_gram1607_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1607_run16_eq : (box17503_12_gram1607_run8.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a28591844081)) = box17503_12_gram1607_run16 := by decide +kernel

private def box17503_12_gram1607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1607_run16.bind (run row17503Orientation.signs 2 0x93429381))).map Grid.toRows)
private def box17503_12_gram1607_run24 : Option (Grid 11) := box17503_12_gram1607_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1607_run24_eq : (box17503_12_gram1607_run16.bind (run row17503Orientation.signs 2 0x93429381)) = box17503_12_gram1607_run24 := by decide +kernel

private theorem box17503_12_gram1607_run : box17503_12_gram1606_left.bind (run row17503Orientation.signs 26 0x93429381438184a042a032404298a28591844081923184a082a042a032a021a0a285918484a1a38193814381a0814081803182a0) = box17503_12_gram1607_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93429381438184a042a032404298a28591844081923184a082a042a032a021a0a285918484a1a38193814381a0814081803182a0 box17503_12_gram1607_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93429381438184a042a032404298a28591844081923184a082a042a032a021a0a2859184 box17503_12_gram1607_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93429381438184a042a032404298a28591844081 box17503_12_gram1607_run16_eq (box17503_12_gram1607_run24_eq)))

def box17503_12_gram1607 : Tree 11 := .close 26 0x93429381438184a042a032404298a28591844081923184a082a042a032a021a0a285918484a1a38193814381a0814081803182a0
private theorem box17503_12_gram1607_checked : box17503_12_gram1607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1606_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1607_run (by decide +kernel)

private def box17503_12_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1606_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_12_gram1608_run0 : Option (Grid 11) := box17503_12_gram1608_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1608_run0_eq : (box17503_12_gram1606_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_12_gram1608_run0 := by decide +kernel

private def box17503_12_gram1608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1608_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a8))).map Grid.toRows)
private def box17503_12_gram1608_run8 : Option (Grid 11) := box17503_12_gram1608_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1608_run8_eq : (box17503_12_gram1608_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a8)) = box17503_12_gram1608_run8 := by decide +kernel

private def box17503_12_gram1608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1608_run8.bind (run row17503Orientation.signs 5 0x809490529285954354a1))).map Grid.toRows)
private def box17503_12_gram1608_run16 : Option (Grid 11) := box17503_12_gram1608_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1608_run16_eq : (box17503_12_gram1608_run8.bind (run row17503Orientation.signs 5 0x809490529285954354a1)) = box17503_12_gram1608_run16 := by decide +kernel

private theorem box17503_12_gram1608_run : box17503_12_gram1606_right.bind (run row17503Orientation.signs 21 0x809490529285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_12_gram1608_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490529285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0 box17503_12_gram1608_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490529285954354a193814381408184a082a053a851a850a8 box17503_12_gram1608_run8_eq (box17503_12_gram1608_run16_eq))

def box17503_12_gram1608 : Tree 11 := .close 21 0x809490529285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0
private theorem box17503_12_gram1608_checked : box17503_12_gram1608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1606_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1608_run (by decide +kernel)

def box17503_12_gram1606 : Tree 11 := .split 6 0xa28582a0a28582a0a25151a8 1 8 (139477666303064) box17503_12_gram1607 box17503_12_gram1608
private theorem box17503_12_gram1606_checked : box17503_12_gram1606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1605_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1606_run box17503_12_gram1606_left_eq box17503_12_gram1606_right_eq box17503_12_gram1607_checked box17503_12_gram1608_checked

private def box17503_12_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1605_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09184a25184a051a840a1a081))).map Grid.toRows)
private def box17503_12_gram1609_run0 : Option (Grid 11) := box17503_12_gram1609_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1609_run0_eq : (box17503_12_gram1605_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09184a25184a051a840a1a081)) = box17503_12_gram1609_run0 := by decide +kernel

private def box17503_12_gram1609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1609_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1609_run8 : Option (Grid 11) := box17503_12_gram1609_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1609_run8_eq : (box17503_12_gram1609_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_12_gram1609_run8 := by decide +kernel

private def box17503_12_gram1609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1609_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_12_gram1609_run16 : Option (Grid 11) := box17503_12_gram1609_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1609_run16_eq : (box17503_12_gram1609_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_12_gram1609_run16 := by decide +kernel

private theorem box17503_12_gram1609_run : box17503_12_gram1605_right.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09184a25184a051a840a1a081) = box17503_12_gram1609_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09184a25184a051a840a1a081 box17503_12_gram1609_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_12_gram1609_run8_eq (box17503_12_gram1609_run16_eq))

private def box17503_12_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1609_run16 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1609_left : Option (Grid 11) := box17503_12_gram1609_leftRows.map Grid.ofRows
private theorem box17503_12_gram1609_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1609_run16 0 0 1 8 (139477666303064) false = box17503_12_gram1609_left := by decide +kernel

private def box17503_12_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1609_run16 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1609_right : Option (Grid 11) := box17503_12_gram1609_rightRows.map Grid.ofRows
private theorem box17503_12_gram1609_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1609_run16 0 0 1 8 (139477666303064) true = box17503_12_gram1609_right := by decide +kernel

private def box17503_12_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1609_left.bind (run row17503Orientation.signs 8 0x409880949062603290814081923184a032a021a0a285918484a140a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_12_gram1610_run0 : Option (Grid 11) := box17503_12_gram1610_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1610_run0_eq : (box17503_12_gram1609_left.bind (run row17503Orientation.signs 8 0x409880949062603290814081923184a032a021a0a285918484a140a1a3819381a081803182a0)) = box17503_12_gram1610_run0 := by decide +kernel

private def box17503_12_gram1610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1610_run0.bind (run row17503Orientation.signs 8 0x409880949062603290814081923184a032a021a0a285))).map Grid.toRows)
private def box17503_12_gram1610_run8 : Option (Grid 11) := box17503_12_gram1610_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1610_run8_eq : (box17503_12_gram1610_run0.bind (run row17503Orientation.signs 8 0x409880949062603290814081923184a032a021a0a285)) = box17503_12_gram1610_run8 := by decide +kernel

private def box17503_12_gram1610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1610_run8.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_12_gram1610_run16 : Option (Grid 11) := box17503_12_gram1610_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1610_run16_eq : (box17503_12_gram1610_run8.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_12_gram1610_run16 := by decide +kernel

private theorem box17503_12_gram1610_run : box17503_12_gram1609_left.bind (run row17503Orientation.signs 19 0x409880949062603290814081923184a032a021a0a285918484a140a1a3819381a081803182a0) = box17503_12_gram1610_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x409880949062603290814081923184a032a021a0a285918484a140a1a3819381a081803182a0 box17503_12_gram1610_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x409880949062603290814081923184a032a021a0a285 box17503_12_gram1610_run8_eq (box17503_12_gram1610_run16_eq))

def box17503_12_gram1610 : Tree 11 := .close 19 0x409880949062603290814081923184a032a021a0a285918484a140a1a3819381a081803182a0
private theorem box17503_12_gram1610_checked : box17503_12_gram1610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1609_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1610_run (by decide +kernel)

private def box17503_12_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1609_right.bind (run row17503Orientation.signs 8 0x809490626032923184a021a03240429892859184954354a193814381408184a082a042a053a8a381a08140818031))).map Grid.toRows)
private def box17503_12_gram1611_run0 : Option (Grid 11) := box17503_12_gram1611_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1611_run0_eq : (box17503_12_gram1609_right.bind (run row17503Orientation.signs 8 0x809490626032923184a021a03240429892859184954354a193814381408184a082a042a053a8a381a08140818031)) = box17503_12_gram1611_run0 := by decide +kernel

private def box17503_12_gram1611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1611_run0.bind (run row17503Orientation.signs 8 0x809490626032923184a021a03240429892859184954354a1938143814081))).map Grid.toRows)
private def box17503_12_gram1611_run8 : Option (Grid 11) := box17503_12_gram1611_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1611_run8_eq : (box17503_12_gram1611_run0.bind (run row17503Orientation.signs 8 0x809490626032923184a021a03240429892859184954354a1938143814081)) = box17503_12_gram1611_run8 := by decide +kernel

private def box17503_12_gram1611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1611_run8.bind (run row17503Orientation.signs 7 0x809490626032923184a021a03240))).map Grid.toRows)
private def box17503_12_gram1611_run16 : Option (Grid 11) := box17503_12_gram1611_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1611_run16_eq : (box17503_12_gram1611_run8.bind (run row17503Orientation.signs 7 0x809490626032923184a021a03240)) = box17503_12_gram1611_run16 := by decide +kernel

private theorem box17503_12_gram1611_run : box17503_12_gram1609_right.bind (run row17503Orientation.signs 23 0x809490626032923184a021a03240429892859184954354a193814381408184a082a042a053a8a381a08140818031) = box17503_12_gram1611_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490626032923184a021a03240429892859184954354a193814381408184a082a042a053a8a381a08140818031 box17503_12_gram1611_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490626032923184a021a03240429892859184954354a1938143814081 box17503_12_gram1611_run8_eq (box17503_12_gram1611_run16_eq))

def box17503_12_gram1611 : Tree 11 := .close 23 0x809490626032923184a021a03240429892859184954354a193814381408184a082a042a053a8a381a08140818031
private theorem box17503_12_gram1611_checked : box17503_12_gram1611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1609_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1611_run (by decide +kernel)

def box17503_12_gram1609 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a09184a25184a051a840a1a081 1 8 (139477666303064) box17503_12_gram1610 box17503_12_gram1611
private theorem box17503_12_gram1609_checked : box17503_12_gram1609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1605_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1609_run box17503_12_gram1609_left_eq box17503_12_gram1609_right_eq box17503_12_gram1610_checked box17503_12_gram1611_checked

def box17503_12_gram1605 : Tree 11 := .split 3 0x51a484a1a041 8 10 (-38253123114219) box17503_12_gram1606 box17503_12_gram1609
private theorem box17503_12_gram1605_checked : box17503_12_gram1605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1597_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1605_run box17503_12_gram1605_left_eq box17503_12_gram1605_right_eq box17503_12_gram1606_checked box17503_12_gram1609_checked

def box17503_12_gram1597 : Tree 11 := .split 2 0xa0818031 1 10 (137670265682877) box17503_12_gram1598 box17503_12_gram1605
private theorem box17503_12_gram1597_checked : box17503_12_gram1597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1593_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1597_run box17503_12_gram1597_left_eq box17503_12_gram1597_right_eq box17503_12_gram1598_checked box17503_12_gram1605_checked

def box17503_12_gram1593 : Tree 11 := .split 2 0x51a4a041 1 8 (127412003606019) box17503_12_gram1594 box17503_12_gram1597
private theorem box17503_12_gram1593_checked : box17503_12_gram1593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1583_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1593_run box17503_12_gram1593_left_eq box17503_12_gram1593_right_eq box17503_12_gram1594_checked box17503_12_gram1597_checked

def box17503_12_gram1583 : Tree 11 := .split 1 0xa083 1 10 (125243122861795) box17503_12_gram1584 box17503_12_gram1593
theorem box17503_12_gram1583_checked : box17503_12_gram1583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1582_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1583_run box17503_12_gram1583_left_eq box17503_12_gram1583_right_eq box17503_12_gram1584_checked box17503_12_gram1593_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
