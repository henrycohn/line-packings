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
private theorem box17503_12_gram2028_run : box17503_12_gram2027_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram2027_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram2027_left

private def box17503_12_gram2028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2027_left 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram2028_left : Option (Grid 11) := box17503_12_gram2028_leftRows.map Grid.ofRows
private theorem box17503_12_gram2028_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2027_left 0 0 1 8 (127412003606019) false = box17503_12_gram2028_left := by decide +kernel

private def box17503_12_gram2028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2027_left 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram2028_right : Option (Grid 11) := box17503_12_gram2028_rightRows.map Grid.ofRows
private theorem box17503_12_gram2028_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2027_left 0 0 1 8 (127412003606019) true = box17503_12_gram2028_right := by decide +kernel

private def box17503_12_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2028_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_12_gram2029_run0 : Option (Grid 11) := box17503_12_gram2029_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2029_run0_eq : (box17503_12_gram2028_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_12_gram2029_run0 := by decide +kernel

private theorem box17503_12_gram2029_run : box17503_12_gram2028_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_12_gram2029_run0 :=
  box17503_12_gram2029_run0_eq

private def box17503_12_gram2029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2029_run0 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram2029_left : Option (Grid 11) := box17503_12_gram2029_leftRows.map Grid.ofRows
private theorem box17503_12_gram2029_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2029_run0 0 0 1 10 (187378836967208) false = box17503_12_gram2029_left := by decide +kernel

private def box17503_12_gram2029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2029_run0 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram2029_right : Option (Grid 11) := box17503_12_gram2029_rightRows.map Grid.ofRows
private theorem box17503_12_gram2029_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2029_run0 0 0 1 10 (187378836967208) true = box17503_12_gram2029_right := by decide +kernel

private def box17503_12_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2029_left.bind (run row17503Orientation.signs 8 0x51a482a0a28582a09580a285908182a0a2854381904184a054a082a0a310431050a850a4918484a140a1a081))).map Grid.toRows)
private def box17503_12_gram2030_run0 : Option (Grid 11) := box17503_12_gram2030_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2030_run0_eq : (box17503_12_gram2029_left.bind (run row17503Orientation.signs 8 0x51a482a0a28582a09580a285908182a0a2854381904184a054a082a0a310431050a850a4918484a140a1a081)) = box17503_12_gram2030_run0 := by decide +kernel

private def box17503_12_gram2030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2030_run0.bind (run row17503Orientation.signs 8 0x51a482a0a28582a09580a285908182a0a2854381904184a054a082a0))).map Grid.toRows)
private def box17503_12_gram2030_run8 : Option (Grid 11) := box17503_12_gram2030_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2030_run8_eq : (box17503_12_gram2030_run0.bind (run row17503Orientation.signs 8 0x51a482a0a28582a09580a285908182a0a2854381904184a054a082a0)) = box17503_12_gram2030_run8 := by decide +kernel

private def box17503_12_gram2030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2030_run8.bind (run row17503Orientation.signs 6 0x51a482a0a28582a09580a285))).map Grid.toRows)
private def box17503_12_gram2030_run16 : Option (Grid 11) := box17503_12_gram2030_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2030_run16_eq : (box17503_12_gram2030_run8.bind (run row17503Orientation.signs 6 0x51a482a0a28582a09580a285)) = box17503_12_gram2030_run16 := by decide +kernel

private theorem box17503_12_gram2030_run : box17503_12_gram2029_left.bind (run row17503Orientation.signs 22 0x51a482a0a28582a09580a285908182a0a2854381904184a054a082a0a310431050a850a4918484a140a1a081) = box17503_12_gram2030_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x51a482a0a28582a09580a285908182a0a2854381904184a054a082a0a310431050a850a4918484a140a1a081 box17503_12_gram2030_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x51a482a0a28582a09580a285908182a0a2854381904184a054a082a0 box17503_12_gram2030_run8_eq (box17503_12_gram2030_run16_eq))

private def box17503_12_gram2030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2030_run16 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2030_left : Option (Grid 11) := box17503_12_gram2030_leftRows.map Grid.ofRows
private theorem box17503_12_gram2030_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2030_run16 0 0 8 10 (-38253123114219) false = box17503_12_gram2030_left := by decide +kernel

private def box17503_12_gram2030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2030_run16 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2030_right : Option (Grid 11) := box17503_12_gram2030_rightRows.map Grid.ofRows
private theorem box17503_12_gram2030_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2030_run16 0 0 8 10 (-38253123114219) true = box17503_12_gram2030_right := by decide +kernel

private def box17503_12_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2030_left.bind (run row17503Orientation.signs 8 0x90a2905292a190a1a941a041a9809180409890529285954354a1938121a053a851a850a8918484a0))).map Grid.toRows)
private def box17503_12_gram2031_run0 : Option (Grid 11) := box17503_12_gram2031_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2031_run0_eq : (box17503_12_gram2030_left.bind (run row17503Orientation.signs 8 0x90a2905292a190a1a941a041a9809180409890529285954354a1938121a053a851a850a8918484a0)) = box17503_12_gram2031_run0 := by decide +kernel

private def box17503_12_gram2031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2031_run0.bind (run row17503Orientation.signs 8 0x90a2905292a190a1a941a041a98091804098905292859543))).map Grid.toRows)
private def box17503_12_gram2031_run8 : Option (Grid 11) := box17503_12_gram2031_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2031_run8_eq : (box17503_12_gram2031_run0.bind (run row17503Orientation.signs 8 0x90a2905292a190a1a941a041a98091804098905292859543)) = box17503_12_gram2031_run8 := by decide +kernel

private def box17503_12_gram2031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2031_run8.bind (run row17503Orientation.signs 4 0x90a2905292a190a1))).map Grid.toRows)
private def box17503_12_gram2031_run16 : Option (Grid 11) := box17503_12_gram2031_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2031_run16_eq : (box17503_12_gram2031_run8.bind (run row17503Orientation.signs 4 0x90a2905292a190a1)) = box17503_12_gram2031_run16 := by decide +kernel

private theorem box17503_12_gram2031_run : box17503_12_gram2030_left.bind (run row17503Orientation.signs 20 0x90a2905292a190a1a941a041a9809180409890529285954354a1938121a053a851a850a8918484a0) = box17503_12_gram2031_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a2905292a190a1a941a041a9809180409890529285954354a1938121a053a851a850a8918484a0 box17503_12_gram2031_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2905292a190a1a941a041a98091804098905292859543 box17503_12_gram2031_run8_eq (box17503_12_gram2031_run16_eq))

def box17503_12_gram2031 : Tree 11 := .close 20 0x90a2905292a190a1a941a041a9809180409890529285954354a1938121a053a851a850a8918484a0
private theorem box17503_12_gram2031_checked : box17503_12_gram2031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2030_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2031_run (by decide +kernel)

private def box17503_12_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2030_right.bind (run row17503Orientation.signs 8 0x8094905292859543958254a19381438184a082a053a851a850a89285918440a1a08184a0))).map Grid.toRows)
private def box17503_12_gram2032_run0 : Option (Grid 11) := box17503_12_gram2032_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2032_run0_eq : (box17503_12_gram2030_right.bind (run row17503Orientation.signs 8 0x8094905292859543958254a19381438184a082a053a851a850a89285918440a1a08184a0)) = box17503_12_gram2032_run0 := by decide +kernel

private def box17503_12_gram2032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2032_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a19381438184a082a0))).map Grid.toRows)
private def box17503_12_gram2032_run8 : Option (Grid 11) := box17503_12_gram2032_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2032_run8_eq : (box17503_12_gram2032_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a19381438184a082a0)) = box17503_12_gram2032_run8 := by decide +kernel

private def box17503_12_gram2032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2032_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_12_gram2032_run16 : Option (Grid 11) := box17503_12_gram2032_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2032_run16_eq : (box17503_12_gram2032_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_12_gram2032_run16 := by decide +kernel

private theorem box17503_12_gram2032_run : box17503_12_gram2030_right.bind (run row17503Orientation.signs 18 0x8094905292859543958254a19381438184a082a053a851a850a89285918440a1a08184a0) = box17503_12_gram2032_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905292859543958254a19381438184a082a053a851a850a89285918440a1a08184a0 box17503_12_gram2032_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292859543958254a19381438184a082a0 box17503_12_gram2032_run8_eq (box17503_12_gram2032_run16_eq))

def box17503_12_gram2032 : Tree 11 := .close 18 0x8094905292859543958254a19381438184a082a053a851a850a89285918440a1a08184a0
private theorem box17503_12_gram2032_checked : box17503_12_gram2032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2030_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2032_run (by decide +kernel)

def box17503_12_gram2030 : Tree 11 := .split 22 0x51a482a0a28582a09580a285908182a0a2854381904184a054a082a0a310431050a850a4918484a140a1a081 8 10 (-38253123114219) box17503_12_gram2031 box17503_12_gram2032
private theorem box17503_12_gram2030_checked : box17503_12_gram2030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2029_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2030_run box17503_12_gram2030_left_eq box17503_12_gram2030_right_eq box17503_12_gram2031_checked box17503_12_gram2032_checked

private def box17503_12_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2029_right.bind (run row17503Orientation.signs 5 0x82a050a440a1a271a041))).map Grid.toRows)
private def box17503_12_gram2033_run0 : Option (Grid 11) := box17503_12_gram2033_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2033_run0_eq : (box17503_12_gram2029_right.bind (run row17503Orientation.signs 5 0x82a050a440a1a271a041)) = box17503_12_gram2033_run0 := by decide +kernel

private theorem box17503_12_gram2033_run : box17503_12_gram2029_right.bind (run row17503Orientation.signs 5 0x82a050a440a1a271a041) = box17503_12_gram2033_run0 :=
  box17503_12_gram2033_run0_eq

private def box17503_12_gram2033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2033_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2033_left : Option (Grid 11) := box17503_12_gram2033_leftRows.map Grid.ofRows
private theorem box17503_12_gram2033_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2033_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram2033_left := by decide +kernel

private def box17503_12_gram2033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2033_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2033_right : Option (Grid 11) := box17503_12_gram2033_rightRows.map Grid.ofRows
private theorem box17503_12_gram2033_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2033_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram2033_right := by decide +kernel

private def box17503_12_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2033_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram2034_run0 : Option (Grid 11) := box17503_12_gram2034_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2034_run0_eq : (box17503_12_gram2033_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram2034_run0 := by decide +kernel

private theorem box17503_12_gram2034_run : box17503_12_gram2033_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_12_gram2034_run0 :=
  box17503_12_gram2034_run0_eq

private def box17503_12_gram2034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2034_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram2034_left : Option (Grid 11) := box17503_12_gram2034_leftRows.map Grid.ofRows
private theorem box17503_12_gram2034_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2034_run0 0 0 1 8 (115346340908974) false = box17503_12_gram2034_left := by decide +kernel

private def box17503_12_gram2034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2034_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram2034_right : Option (Grid 11) := box17503_12_gram2034_rightRows.map Grid.ofRows
private theorem box17503_12_gram2034_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2034_run0 0 0 1 8 (115346340908974) true = box17503_12_gram2034_right := by decide +kernel

private def box17503_12_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2034_left.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2035_run0 : Option (Grid 11) := box17503_12_gram2035_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2035_run0_eq : (box17503_12_gram2034_left.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031)) = box17503_12_gram2035_run0 := by decide +kernel

private def box17503_12_gram2035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2035_run0.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a98193814381))).map Grid.toRows)
private def box17503_12_gram2035_run8 : Option (Grid 11) := box17503_12_gram2035_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2035_run8_eq : (box17503_12_gram2035_run0.bind (run row17503Orientation.signs 8 0x82a992a8a28592a3a943a98193814381)) = box17503_12_gram2035_run8 := by decide +kernel

private theorem box17503_12_gram2035_run : box17503_12_gram2034_left.bind (run row17503Orientation.signs 16 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031) = box17503_12_gram2035_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031 box17503_12_gram2035_run0_eq (box17503_12_gram2035_run8_eq)

def box17503_12_gram2035 : Tree 11 := .close 16 0x82a992a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031
private theorem box17503_12_gram2035_checked : box17503_12_gram2035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2034_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2035_run (by decide +kernel)

private def box17503_12_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2034_right.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a9819381438182a053a850a8918484a1a3818031))).map Grid.toRows)
private def box17503_12_gram2036_run0 : Option (Grid 11) := box17503_12_gram2036_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2036_run0_eq : (box17503_12_gram2034_right.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a9819381438182a053a850a8918484a1a3818031)) = box17503_12_gram2036_run0 := by decide +kernel

private def box17503_12_gram2036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2036_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a9819381))).map Grid.toRows)
private def box17503_12_gram2036_run8 : Option (Grid 11) := box17503_12_gram2036_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2036_run8_eq : (box17503_12_gram2036_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a943a9819381)) = box17503_12_gram2036_run8 := by decide +kernel

private def box17503_12_gram2036_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2036_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram2036_run16 : Option (Grid 11) := box17503_12_gram2036_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2036_run16_eq : (box17503_12_gram2036_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram2036_run16 := by decide +kernel

private theorem box17503_12_gram2036_run : box17503_12_gram2034_right.bind (run row17503Orientation.signs 17 0x8094905292a8a285928595a3a943a9819381438182a053a850a8918484a1a3818031) = box17503_12_gram2036_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a8a285928595a3a943a9819381438182a053a850a8918484a1a3818031 box17503_12_gram2036_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a8a285928595a3a943a9819381 box17503_12_gram2036_run8_eq (box17503_12_gram2036_run16_eq))

def box17503_12_gram2036 : Tree 11 := .close 17 0x8094905292a8a285928595a3a943a9819381438182a053a850a8918484a1a3818031
private theorem box17503_12_gram2036_checked : box17503_12_gram2036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2034_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2036_run (by decide +kernel)

def box17503_12_gram2034 : Tree 11 := .split 1 0xa285 1 8 (115346340908974) box17503_12_gram2035 box17503_12_gram2036
private theorem box17503_12_gram2034_checked : box17503_12_gram2034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2033_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2034_run box17503_12_gram2034_left_eq box17503_12_gram2034_right_eq box17503_12_gram2035_checked box17503_12_gram2036_checked

private def box17503_12_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2033_right.bind (run row17503Orientation.signs 8 0x8094905292a895a392a3a943a981938153a8a285918484a082a0a310431050a8a28540a14381a08184a0))).map Grid.toRows)
private def box17503_12_gram2037_run0 : Option (Grid 11) := box17503_12_gram2037_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2037_run0_eq : (box17503_12_gram2033_right.bind (run row17503Orientation.signs 8 0x8094905292a895a392a3a943a981938153a8a285918484a082a0a310431050a8a28540a14381a08184a0)) = box17503_12_gram2037_run0 := by decide +kernel

private def box17503_12_gram2037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2037_run0.bind (run row17503Orientation.signs 8 0x8094905292a895a392a3a943a981938153a8a285918484a082a0))).map Grid.toRows)
private def box17503_12_gram2037_run8 : Option (Grid 11) := box17503_12_gram2037_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2037_run8_eq : (box17503_12_gram2037_run0.bind (run row17503Orientation.signs 8 0x8094905292a895a392a3a943a981938153a8a285918484a082a0)) = box17503_12_gram2037_run8 := by decide +kernel

private def box17503_12_gram2037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2037_run8.bind (run row17503Orientation.signs 5 0x8094905292a895a392a3))).map Grid.toRows)
private def box17503_12_gram2037_run16 : Option (Grid 11) := box17503_12_gram2037_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2037_run16_eq : (box17503_12_gram2037_run8.bind (run row17503Orientation.signs 5 0x8094905292a895a392a3)) = box17503_12_gram2037_run16 := by decide +kernel

private theorem box17503_12_gram2037_run : box17503_12_gram2033_right.bind (run row17503Orientation.signs 21 0x8094905292a895a392a3a943a981938153a8a285918484a082a0a310431050a8a28540a14381a08184a0) = box17503_12_gram2037_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a895a392a3a943a981938153a8a285918484a082a0a310431050a8a28540a14381a08184a0 box17503_12_gram2037_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a895a392a3a943a981938153a8a285918484a082a0 box17503_12_gram2037_run8_eq (box17503_12_gram2037_run16_eq))

def box17503_12_gram2037 : Tree 11 := .close 21 0x8094905292a895a392a3a943a981938153a8a285918484a082a0a310431050a8a28540a14381a08184a0
private theorem box17503_12_gram2037_checked : box17503_12_gram2037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2033_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2037_run (by decide +kernel)

def box17503_12_gram2033 : Tree 11 := .split 5 0x82a050a440a1a271a041 8 10 (-38253123114219) box17503_12_gram2034 box17503_12_gram2037
private theorem box17503_12_gram2033_checked : box17503_12_gram2033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2029_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2033_run box17503_12_gram2033_left_eq box17503_12_gram2033_right_eq box17503_12_gram2034_checked box17503_12_gram2037_checked

def box17503_12_gram2029 : Tree 11 := .split 2 0xa0818031 1 10 (187378836967208) box17503_12_gram2030 box17503_12_gram2033
private theorem box17503_12_gram2029_checked : box17503_12_gram2029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2028_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2029_run box17503_12_gram2029_left_eq box17503_12_gram2029_right_eq box17503_12_gram2030_checked box17503_12_gram2033_checked

private def box17503_12_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2028_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram2038_run0 : Option (Grid 11) := box17503_12_gram2038_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2038_run0_eq : (box17503_12_gram2028_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram2038_run0 := by decide +kernel

private theorem box17503_12_gram2038_run : box17503_12_gram2028_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram2038_run0 :=
  box17503_12_gram2038_run0_eq

private def box17503_12_gram2038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2038_run0 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram2038_left : Option (Grid 11) := box17503_12_gram2038_leftRows.map Grid.ofRows
private theorem box17503_12_gram2038_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2038_run0 0 0 1 10 (187378836967208) false = box17503_12_gram2038_left := by decide +kernel

private def box17503_12_gram2038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2038_run0 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram2038_right : Option (Grid 11) := box17503_12_gram2038_rightRows.map Grid.ofRows
private theorem box17503_12_gram2038_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2038_run0 0 0 1 10 (187378836967208) true = box17503_12_gram2038_right := by decide +kernel

private def box17503_12_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2038_left.bind (run row17503Orientation.signs 3 0x51a454a151a4))).map Grid.toRows)
private def box17503_12_gram2039_run0 : Option (Grid 11) := box17503_12_gram2039_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2039_run0_eq : (box17503_12_gram2038_left.bind (run row17503Orientation.signs 3 0x51a454a151a4)) = box17503_12_gram2039_run0 := by decide +kernel

private theorem box17503_12_gram2039_run : box17503_12_gram2038_left.bind (run row17503Orientation.signs 3 0x51a454a151a4) = box17503_12_gram2039_run0 :=
  box17503_12_gram2039_run0_eq

private def box17503_12_gram2039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2039_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2039_left : Option (Grid 11) := box17503_12_gram2039_leftRows.map Grid.ofRows
private theorem box17503_12_gram2039_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2039_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram2039_left := by decide +kernel

private def box17503_12_gram2039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2039_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2039_right : Option (Grid 11) := box17503_12_gram2039_rightRows.map Grid.ofRows
private theorem box17503_12_gram2039_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2039_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram2039_right := by decide +kernel

private def box17503_12_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2039_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_12_gram2040_run0 : Option (Grid 11) := box17503_12_gram2040_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2040_run0_eq : (box17503_12_gram2039_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_12_gram2040_run0 := by decide +kernel

private theorem box17503_12_gram2040_run : box17503_12_gram2039_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_12_gram2040_run0 :=
  box17503_12_gram2040_run0_eq

private def box17503_12_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2040_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2040_left : Option (Grid 11) := box17503_12_gram2040_leftRows.map Grid.ofRows
private theorem box17503_12_gram2040_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2040_run0 0 0 1 8 (139477666303064) false = box17503_12_gram2040_left := by decide +kernel

private def box17503_12_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2040_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2040_right : Option (Grid 11) := box17503_12_gram2040_rightRows.map Grid.ofRows
private theorem box17503_12_gram2040_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2040_run0 0 0 1 8 (139477666303064) true = box17503_12_gram2040_right := by decide +kernel

private def box17503_12_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2040_left.bind (run row17503Orientation.signs 8 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a94382a093a8a285a943a98193814381904182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2041_run0 : Option (Grid 11) := box17503_12_gram2041_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2041_run0_eq : (box17503_12_gram2040_left.bind (run row17503Orientation.signs 8 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a94382a093a8a285a943a98193814381904182a053a850a8918484a1a381a0818031)) = box17503_12_gram2041_run0 := by decide +kernel

private def box17503_12_gram2041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2041_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a94382a093a8a285a943a981938143819041))).map Grid.toRows)
private def box17503_12_gram2041_run8 : Option (Grid 11) := box17503_12_gram2041_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2041_run8_eq : (box17503_12_gram2041_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a94382a093a8a285a943a981938143819041)) = box17503_12_gram2041_run8 := by decide +kernel

private def box17503_12_gram2041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2041_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a943))).map Grid.toRows)
private def box17503_12_gram2041_run16 : Option (Grid 11) := box17503_12_gram2041_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2041_run16_eq : (box17503_12_gram2041_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a943)) = box17503_12_gram2041_run16 := by decide +kernel

private def box17503_12_gram2041_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2041_run16.bind (run row17503Orientation.signs 8 0x90a29081a941a041a980918092a84098a285))).map Grid.toRows)
private def box17503_12_gram2041_run24 : Option (Grid 11) := box17503_12_gram2041_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2041_run24_eq : (box17503_12_gram2041_run16.bind (run row17503Orientation.signs 8 0x90a29081a941a041a980918092a84098a285)) = box17503_12_gram2041_run24 := by decide +kernel

private def box17503_12_gram2041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2041_run24.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_12_gram2041_run32 : Option (Grid 11) := box17503_12_gram2041_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2041_run32_eq : (box17503_12_gram2041_run24.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_12_gram2041_run32 := by decide +kernel

private theorem box17503_12_gram2041_run : box17503_12_gram2040_left.bind (run row17503Orientation.signs 33 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a94382a093a8a285a943a98193814381904182a053a850a8918484a1a381a0818031) = box17503_12_gram2041_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a94382a093a8a285a943a98193814381904182a053a850a8918484a1a381a0818031 box17503_12_gram2041_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a94382a093a8a285a943a981938143819041 box17503_12_gram2041_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a943 box17503_12_gram2041_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x90a29081a941a041a980918092a84098a285 box17503_12_gram2041_run24_eq (box17503_12_gram2041_run32_eq))))

def box17503_12_gram2041 : Tree 11 := .close 33 0x90a29081a941a041a980918092a84098a285905282a092a890a8a285928595a3a94382a093a8a285a943a98193814381904182a053a850a8918484a1a381a0818031
private theorem box17503_12_gram2041_checked : box17503_12_gram2041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2040_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2041_run (by decide +kernel)

private def box17503_12_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2040_right.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a28595a3a94382a093a8a94393814381a251a94153a891a851a850a891a484a150a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2042_run0 : Option (Grid 11) := box17503_12_gram2042_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2042_run0_eq : (box17503_12_gram2040_right.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a28595a3a94382a093a8a94393814381a251a94153a891a851a850a891a484a150a1a381a0818031)) = box17503_12_gram2042_run0 := by decide +kernel

private def box17503_12_gram2042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2042_run0.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a28595a3a94382a093a8a94393814381a251a94153a891a8))).map Grid.toRows)
private def box17503_12_gram2042_run8 : Option (Grid 11) := box17503_12_gram2042_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2042_run8_eq : (box17503_12_gram2042_run0.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a28595a3a94382a093a8a94393814381a251a94153a891a8)) = box17503_12_gram2042_run8 := by decide +kernel

private def box17503_12_gram2042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2042_run8.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a28595a3a94382a0))).map Grid.toRows)
private def box17503_12_gram2042_run16 : Option (Grid 11) := box17503_12_gram2042_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2042_run16_eq : (box17503_12_gram2042_run8.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a28595a3a94382a0)) = box17503_12_gram2042_run16 := by decide +kernel

private def box17503_12_gram2042_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2042_run16.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_12_gram2042_run24 : Option (Grid 11) := box17503_12_gram2042_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2042_run24_eq : (box17503_12_gram2042_run16.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_12_gram2042_run24 := by decide +kernel

private theorem box17503_12_gram2042_run : box17503_12_gram2040_right.bind (run row17503Orientation.signs 27 0x8410409890524081928582a095a8a28595a3a94382a093a8a94393814381a251a94153a891a851a850a891a484a150a1a381a0818031) = box17503_12_gram2042_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8410409890524081928582a095a8a28595a3a94382a093a8a94393814381a251a94153a891a851a850a891a484a150a1a381a0818031 box17503_12_gram2042_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8410409890524081928582a095a8a28595a3a94382a093a8a94393814381a251a94153a891a8 box17503_12_gram2042_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890524081928582a095a8a28595a3a94382a0 box17503_12_gram2042_run16_eq (box17503_12_gram2042_run24_eq)))

def box17503_12_gram2042 : Tree 11 := .close 27 0x8410409890524081928582a095a8a28595a3a94382a093a8a94393814381a251a94153a891a851a850a891a484a150a1a381a0818031
private theorem box17503_12_gram2042_checked : box17503_12_gram2042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2040_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2042_run (by decide +kernel)

def box17503_12_gram2040 : Tree 11 := .split 2 0xa25151a8 1 8 (139477666303064) box17503_12_gram2041 box17503_12_gram2042
private theorem box17503_12_gram2040_checked : box17503_12_gram2040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2039_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2040_run box17503_12_gram2040_left_eq box17503_12_gram2040_right_eq box17503_12_gram2041_checked box17503_12_gram2042_checked

private def box17503_12_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2039_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a050a1a25151a8a081))).map Grid.toRows)
private def box17503_12_gram2043_run0 : Option (Grid 11) := box17503_12_gram2043_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2043_run0_eq : (box17503_12_gram2039_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a050a1a25151a8a081)) = box17503_12_gram2043_run0 := by decide +kernel

private def box17503_12_gram2043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2043_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram2043_run8 : Option (Grid 11) := box17503_12_gram2043_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2043_run8_eq : (box17503_12_gram2043_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_12_gram2043_run8 := by decide +kernel

private def box17503_12_gram2043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2043_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_12_gram2043_run16 : Option (Grid 11) := box17503_12_gram2043_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2043_run16_eq : (box17503_12_gram2043_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_12_gram2043_run16 := by decide +kernel

private theorem box17503_12_gram2043_run : box17503_12_gram2039_right.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a050a1a25151a8a081) = box17503_12_gram2043_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a050a1a25151a8a081 box17503_12_gram2043_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_12_gram2043_run8_eq (box17503_12_gram2043_run16_eq))

private def box17503_12_gram2043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2043_run16 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2043_left : Option (Grid 11) := box17503_12_gram2043_leftRows.map Grid.ofRows
private theorem box17503_12_gram2043_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2043_run16 0 0 1 8 (139477666303064) false = box17503_12_gram2043_left := by decide +kernel

private def box17503_12_gram2043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2043_run16 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2043_right : Option (Grid 11) := box17503_12_gram2043_rightRows.map Grid.ofRows
private theorem box17503_12_gram2043_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2043_run16 0 0 1 8 (139477666303064) true = box17503_12_gram2043_right := by decide +kernel

private def box17503_12_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2043_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2044_run0 : Option (Grid 11) := box17503_12_gram2044_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2044_run0_eq : (box17503_12_gram2043_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031)) = box17503_12_gram2044_run0 := by decide +kernel

private def box17503_12_gram2044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2044_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_12_gram2044_run8 : Option (Grid 11) := box17503_12_gram2044_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2044_run8_eq : (box17503_12_gram2044_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a8)) = box17503_12_gram2044_run8 := by decide +kernel

private def box17503_12_gram2044_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2044_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285))).map Grid.toRows)
private def box17503_12_gram2044_run16 : Option (Grid 11) := box17503_12_gram2044_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2044_run16_eq : (box17503_12_gram2044_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285)) = box17503_12_gram2044_run16 := by decide +kernel

private theorem box17503_12_gram2044_run : box17503_12_gram2043_left.bind (run row17503Orientation.signs 21 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031) = box17503_12_gram2044_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031 box17503_12_gram2044_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a8a2859285a943954354a1a9819381438182a053a8 box17503_12_gram2044_run8_eq (box17503_12_gram2044_run16_eq))

def box17503_12_gram2044 : Tree 11 := .close 21 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031
private theorem box17503_12_gram2044_checked : box17503_12_gram2044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2043_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2044_run (by decide +kernel)

private def box17503_12_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2043_right.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram2045_run0 : Option (Grid 11) := box17503_12_gram2045_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2045_run0_eq : (box17503_12_gram2043_right.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_12_gram2045_run0 := by decide +kernel

private def box17503_12_gram2045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2045_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_12_gram2045_run8 : Option (Grid 11) := box17503_12_gram2045_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2045_run8_eq : (box17503_12_gram2045_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954354a1a981938143814081903182a053a8)) = box17503_12_gram2045_run8 := by decide +kernel

private def box17503_12_gram2045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2045_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a9439543))).map Grid.toRows)
private def box17503_12_gram2045_run16 : Option (Grid 11) := box17503_12_gram2045_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2045_run16_eq : (box17503_12_gram2045_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a9439543)) = box17503_12_gram2045_run16 := by decide +kernel

private def box17503_12_gram2045_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2045_run16.bind (run row17503Orientation.signs 1 0xa840))).map Grid.toRows)
private def box17503_12_gram2045_run24 : Option (Grid 11) := box17503_12_gram2045_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2045_run24_eq : (box17503_12_gram2045_run16.bind (run row17503Orientation.signs 1 0xa840)) = box17503_12_gram2045_run24 := by decide +kernel

private theorem box17503_12_gram2045_run : box17503_12_gram2043_right.bind (run row17503Orientation.signs 25 0xa84084104098905292a8a2859285a943954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_12_gram2045_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa84084104098905292a8a2859285a943954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_12_gram2045_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa84084104098905292a8a2859285a943954354a1a981938143814081903182a053a8 box17503_12_gram2045_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa84084104098905292a8a2859285a9439543 box17503_12_gram2045_run16_eq (box17503_12_gram2045_run24_eq)))

def box17503_12_gram2045 : Tree 11 := .close 25 0xa84084104098905292a8a2859285a943954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_12_gram2045_checked : box17503_12_gram2045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2043_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2045_run (by decide +kernel)

def box17503_12_gram2043 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a050a1a25151a8a081 1 8 (139477666303064) box17503_12_gram2044 box17503_12_gram2045
private theorem box17503_12_gram2043_checked : box17503_12_gram2043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2039_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2043_run box17503_12_gram2043_left_eq box17503_12_gram2043_right_eq box17503_12_gram2044_checked box17503_12_gram2045_checked

def box17503_12_gram2039 : Tree 11 := .split 3 0x51a454a151a4 8 10 (-38253123114219) box17503_12_gram2040 box17503_12_gram2043
private theorem box17503_12_gram2039_checked : box17503_12_gram2039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2038_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2039_run box17503_12_gram2039_left_eq box17503_12_gram2039_right_eq box17503_12_gram2040_checked box17503_12_gram2043_checked

private def box17503_12_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2038_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a454a182a051a487a354a1a371a27184a051a4718387a140a1a041a031))).map Grid.toRows)
private def box17503_12_gram2046_run0 : Option (Grid 11) := box17503_12_gram2046_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2046_run0_eq : (box17503_12_gram2038_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a454a182a051a487a354a1a371a27184a051a4718387a140a1a041a031)) = box17503_12_gram2046_run0 := by decide +kernel

private def box17503_12_gram2046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2046_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a454a182a051a487a354a1a371))).map Grid.toRows)
private def box17503_12_gram2046_run8 : Option (Grid 11) := box17503_12_gram2046_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2046_run8_eq : (box17503_12_gram2046_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28550a454a182a051a487a354a1a371)) = box17503_12_gram2046_run8 := by decide +kernel

private def box17503_12_gram2046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2046_run8.bind (run row17503Orientation.signs 3 0x82a0a28582a0))).map Grid.toRows)
private def box17503_12_gram2046_run16 : Option (Grid 11) := box17503_12_gram2046_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2046_run16_eq : (box17503_12_gram2046_run8.bind (run row17503Orientation.signs 3 0x82a0a28582a0)) = box17503_12_gram2046_run16 := by decide +kernel

private theorem box17503_12_gram2046_run : box17503_12_gram2038_right.bind (run row17503Orientation.signs 19 0x82a0a28582a0a28550a454a182a051a487a354a1a371a27184a051a4718387a140a1a041a031) = box17503_12_gram2046_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a0a28582a0a28550a454a182a051a487a354a1a371a27184a051a4718387a140a1a041a031 box17503_12_gram2046_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a0a28582a0a28550a454a182a051a487a354a1a371 box17503_12_gram2046_run8_eq (box17503_12_gram2046_run16_eq))

private def box17503_12_gram2046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2046_run16 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2046_left : Option (Grid 11) := box17503_12_gram2046_leftRows.map Grid.ofRows
private theorem box17503_12_gram2046_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2046_run16 0 0 8 10 (-38253123114219) false = box17503_12_gram2046_left := by decide +kernel

private def box17503_12_gram2046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2046_run16 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2046_right : Option (Grid 11) := box17503_12_gram2046_rightRows.map Grid.ofRows
private theorem box17503_12_gram2046_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2046_run16 0 0 8 10 (-38253123114219) true = box17503_12_gram2046_right := by decide +kernel

private def box17503_12_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2046_left.bind (run row17503Orientation.signs 8 0x91a4a94153a891a4a371a94191a8a28591a4718387a184a1))).map Grid.toRows)
private def box17503_12_gram2047_run0 : Option (Grid 11) := box17503_12_gram2047_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2047_run0_eq : (box17503_12_gram2046_left.bind (run row17503Orientation.signs 8 0x91a4a94153a891a4a371a94191a8a28591a4718387a184a1)) = box17503_12_gram2047_run0 := by decide +kernel

private def box17503_12_gram2047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2047_run0.bind (run row17503Orientation.signs 4 0x91a4a94153a891a4))).map Grid.toRows)
private def box17503_12_gram2047_run8 : Option (Grid 11) := box17503_12_gram2047_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2047_run8_eq : (box17503_12_gram2047_run0.bind (run row17503Orientation.signs 4 0x91a4a94153a891a4)) = box17503_12_gram2047_run8 := by decide +kernel

private theorem box17503_12_gram2047_run : box17503_12_gram2046_left.bind (run row17503Orientation.signs 12 0x91a4a94153a891a4a371a94191a8a28591a4718387a184a1) = box17503_12_gram2047_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a4a94153a891a4a371a94191a8a28591a4718387a184a1 box17503_12_gram2047_run0_eq (box17503_12_gram2047_run8_eq)

private def box17503_12_gram2047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2047_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2047_left : Option (Grid 11) := box17503_12_gram2047_leftRows.map Grid.ofRows
private theorem box17503_12_gram2047_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2047_run8 0 0 1 8 (139477666303064) false = box17503_12_gram2047_left := by decide +kernel

private def box17503_12_gram2047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2047_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2047_right : Option (Grid 11) := box17503_12_gram2047_rightRows.map Grid.ofRows
private theorem box17503_12_gram2047_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2047_run8 0 0 1 8 (139477666303064) true = box17503_12_gram2047_right := by decide +kernel

private def box17503_12_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2047_left.bind (run row17503Orientation.signs 8 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a94390529781438182a0328095a893a850a8928595a390837083a94384a1938143818031))).map Grid.toRows)
private def box17503_12_gram2048_run0 : Option (Grid 11) := box17503_12_gram2048_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2048_run0_eq : (box17503_12_gram2047_left.bind (run row17503Orientation.signs 8 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a94390529781438182a0328095a893a850a8928595a390837083a94384a1938143818031)) = box17503_12_gram2048_run0 := by decide +kernel

private def box17503_12_gram2048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2048_run0.bind (run row17503Orientation.signs 8 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a94390529781438182a0328095a893a850a89285))).map Grid.toRows)
private def box17503_12_gram2048_run8 : Option (Grid 11) := box17503_12_gram2048_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2048_run8_eq : (box17503_12_gram2048_run0.bind (run row17503Orientation.signs 8 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a94390529781438182a0328095a893a850a89285)) = box17503_12_gram2048_run8 := by decide +kernel

private def box17503_12_gram2048_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2048_run8.bind (run row17503Orientation.signs 8 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a9439052))).map Grid.toRows)
private def box17503_12_gram2048_run16 : Option (Grid 11) := box17503_12_gram2048_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2048_run16_eq : (box17503_12_gram2048_run8.bind (run row17503Orientation.signs 8 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a9439052)) = box17503_12_gram2048_run16 := by decide +kernel

private def box17503_12_gram2048_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2048_run16.bind (run row17503Orientation.signs 8 0x703232a1a291729132919781a97197219180213032a9))).map Grid.toRows)
private def box17503_12_gram2048_run24 : Option (Grid 11) := box17503_12_gram2048_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2048_run24_eq : (box17503_12_gram2048_run16.bind (run row17503Orientation.signs 8 0x703232a1a291729132919781a97197219180213032a9)) = box17503_12_gram2048_run24 := by decide +kernel

private def box17503_12_gram2048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2048_run24.bind (run row17503Orientation.signs 3 0x703232a1a291))).map Grid.toRows)
private def box17503_12_gram2048_run32 : Option (Grid 11) := box17503_12_gram2048_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2048_run32_eq : (box17503_12_gram2048_run24.bind (run row17503Orientation.signs 3 0x703232a1a291)) = box17503_12_gram2048_run32 := by decide +kernel

private theorem box17503_12_gram2048_run : box17503_12_gram2047_left.bind (run row17503Orientation.signs 35 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a94390529781438182a0328095a893a850a8928595a390837083a94384a1938143818031) = box17503_12_gram2048_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a94390529781438182a0328095a893a850a8928595a390837083a94384a1938143818031 box17503_12_gram2048_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a94390529781438182a0328095a893a850a89285 box17503_12_gram2048_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a9439052 box17503_12_gram2048_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x703232a1a291729132919781a97197219180213032a9 box17503_12_gram2048_run24_eq (box17503_12_gram2048_run32_eq))))

def box17503_12_gram2048 : Tree 11 := .close 35 0x703232a1a291729132919781a97197219180213032a993a890a87296a285928591a4a94390529781438182a0328095a893a850a8928595a390837083a94384a1938143818031
private theorem box17503_12_gram2048_checked : box17503_12_gram2048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2047_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2048_run (by decide +kernel)

private def box17503_12_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2047_right.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438192717251213032a997a875a893a851a850a891a451a490a495a354a3a1837183a94387a184a193814381a0818031))).map Grid.toRows)
private def box17503_12_gram2049_run0 : Option (Grid 11) := box17503_12_gram2049_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2049_run0_eq : (box17503_12_gram2047_right.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438192717251213032a997a875a893a851a850a891a451a490a495a354a3a1837183a94387a184a193814381a0818031)) = box17503_12_gram2049_run0 := by decide +kernel

private def box17503_12_gram2049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2049_run0.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438192717251213032a997a875a893a851a850a891a451a490a495a354a3a183))).map Grid.toRows)
private def box17503_12_gram2049_run8 : Option (Grid 11) := box17503_12_gram2049_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2049_run8_eq : (box17503_12_gram2049_run0.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438192717251213032a997a875a893a851a850a891a451a490a495a354a3a183)) = box17503_12_gram2049_run8 := by decide +kernel

private def box17503_12_gram2049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2049_run8.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438192717251213032a997a875a893a8))).map Grid.toRows)
private def box17503_12_gram2049_run16 : Option (Grid 11) := box17503_12_gram2049_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2049_run16_eq : (box17503_12_gram2049_run8.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438192717251213032a997a875a893a8)) = box17503_12_gram2049_run16 := by decide +kernel

private def box17503_12_gram2049_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2049_run16.bind (run row17503Orientation.signs 5 0x80944093905284a140a1))).map Grid.toRows)
private def box17503_12_gram2049_run24 : Option (Grid 11) := box17503_12_gram2049_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2049_run24_eq : (box17503_12_gram2049_run16.bind (run row17503Orientation.signs 5 0x80944093905284a140a1)) = box17503_12_gram2049_run24 := by decide +kernel

private theorem box17503_12_gram2049_run : box17503_12_gram2047_right.bind (run row17503Orientation.signs 29 0x80944093905284a140a1438192717251213032a997a875a893a851a850a891a451a490a495a354a3a1837183a94387a184a193814381a0818031) = box17503_12_gram2049_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x80944093905284a140a1438192717251213032a997a875a893a851a850a891a451a490a495a354a3a1837183a94387a184a193814381a0818031 box17503_12_gram2049_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x80944093905284a140a1438192717251213032a997a875a893a851a850a891a451a490a495a354a3a183 box17503_12_gram2049_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905284a140a1438192717251213032a997a875a893a8 box17503_12_gram2049_run16_eq (box17503_12_gram2049_run24_eq)))

def box17503_12_gram2049 : Tree 11 := .close 29 0x80944093905284a140a1438192717251213032a997a875a893a851a850a891a451a490a495a354a3a1837183a94387a184a193814381a0818031
private theorem box17503_12_gram2049_checked : box17503_12_gram2049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2047_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2049_run (by decide +kernel)

def box17503_12_gram2047 : Tree 11 := .split 12 0x91a4a94153a891a4a371a94191a8a28591a4718387a184a1 1 8 (139477666303064) box17503_12_gram2048 box17503_12_gram2049
private theorem box17503_12_gram2047_checked : box17503_12_gram2047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2046_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2047_run box17503_12_gram2047_left_eq box17503_12_gram2047_right_eq box17503_12_gram2048_checked box17503_12_gram2049_checked

private def box17503_12_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2046_right.bind (run row17503Orientation.signs 8 0x91a451a4a98191a454a1a98195a853a851a891a487a382a0))).map Grid.toRows)
private def box17503_12_gram2050_run0 : Option (Grid 11) := box17503_12_gram2050_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2050_run0_eq : (box17503_12_gram2046_right.bind (run row17503Orientation.signs 8 0x91a451a4a98191a454a1a98195a853a851a891a487a382a0)) = box17503_12_gram2050_run0 := by decide +kernel

private def box17503_12_gram2050_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2050_run0.bind (run row17503Orientation.signs 4 0x91a451a4a98191a4))).map Grid.toRows)
private def box17503_12_gram2050_run8 : Option (Grid 11) := box17503_12_gram2050_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2050_run8_eq : (box17503_12_gram2050_run0.bind (run row17503Orientation.signs 4 0x91a451a4a98191a4)) = box17503_12_gram2050_run8 := by decide +kernel

private theorem box17503_12_gram2050_run : box17503_12_gram2046_right.bind (run row17503Orientation.signs 12 0x91a451a4a98191a454a1a98195a853a851a891a487a382a0) = box17503_12_gram2050_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a451a4a98191a454a1a98195a853a851a891a487a382a0 box17503_12_gram2050_run0_eq (box17503_12_gram2050_run8_eq)

private def box17503_12_gram2050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2050_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2050_left : Option (Grid 11) := box17503_12_gram2050_leftRows.map Grid.ofRows
private theorem box17503_12_gram2050_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2050_run8 0 0 1 8 (139477666303064) false = box17503_12_gram2050_left := by decide +kernel

private def box17503_12_gram2050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2050_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2050_right : Option (Grid 11) := box17503_12_gram2050_rightRows.map Grid.ofRows
private theorem box17503_12_gram2050_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2050_run8 0 0 1 8 (139477666303064) true = box17503_12_gram2050_right := by decide +kernel

private def box17503_12_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2050_left.bind (run row17503Orientation.signs 8 0x409880949083905292a8a285928595a3a943a9819381438182a050a8918450a384a1a0818031))).map Grid.toRows)
private def box17503_12_gram2051_run0 : Option (Grid 11) := box17503_12_gram2051_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2051_run0_eq : (box17503_12_gram2050_left.bind (run row17503Orientation.signs 8 0x409880949083905292a8a285928595a3a943a9819381438182a050a8918450a384a1a0818031)) = box17503_12_gram2051_run0 := by decide +kernel

private def box17503_12_gram2051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2051_run0.bind (run row17503Orientation.signs 8 0x409880949083905292a8a285928595a3a943a9819381))).map Grid.toRows)
private def box17503_12_gram2051_run8 : Option (Grid 11) := box17503_12_gram2051_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2051_run8_eq : (box17503_12_gram2051_run0.bind (run row17503Orientation.signs 8 0x409880949083905292a8a285928595a3a943a9819381)) = box17503_12_gram2051_run8 := by decide +kernel

private def box17503_12_gram2051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2051_run8.bind (run row17503Orientation.signs 3 0x409880949083))).map Grid.toRows)
private def box17503_12_gram2051_run16 : Option (Grid 11) := box17503_12_gram2051_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2051_run16_eq : (box17503_12_gram2051_run8.bind (run row17503Orientation.signs 3 0x409880949083)) = box17503_12_gram2051_run16 := by decide +kernel

private theorem box17503_12_gram2051_run : box17503_12_gram2050_left.bind (run row17503Orientation.signs 19 0x409880949083905292a8a285928595a3a943a9819381438182a050a8918450a384a1a0818031) = box17503_12_gram2051_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x409880949083905292a8a285928595a3a943a9819381438182a050a8918450a384a1a0818031 box17503_12_gram2051_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x409880949083905292a8a285928595a3a943a9819381 box17503_12_gram2051_run8_eq (box17503_12_gram2051_run16_eq))

def box17503_12_gram2051 : Tree 11 := .close 19 0x409880949083905292a8a285928595a3a943a9819381438182a050a8918450a384a1a0818031
private theorem box17503_12_gram2051_checked : box17503_12_gram2051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2050_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2051_run (by decide +kernel)

private def box17503_12_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2050_right.bind (run row17503Orientation.signs 8 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371903182a0328091a851a850a891a47183a08387a184a1a9819381a08150818031))).map Grid.toRows)
private def box17503_12_gram2052_run0 : Option (Grid 11) := box17503_12_gram2052_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2052_run0_eq : (box17503_12_gram2050_right.bind (run row17503Orientation.signs 8 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371903182a0328091a851a850a891a47183a08387a184a1a9819381a08150818031)) = box17503_12_gram2052_run0 := by decide +kernel

private def box17503_12_gram2052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2052_run0.bind (run row17503Orientation.signs 8 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371903182a0328091a851a850a891a47183))).map Grid.toRows)
private def box17503_12_gram2052_run8 : Option (Grid 11) := box17503_12_gram2052_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2052_run8_eq : (box17503_12_gram2052_run0.bind (run row17503Orientation.signs 8 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371903182a0328091a851a850a891a47183)) = box17503_12_gram2052_run8 := by decide +kernel

private def box17503_12_gram2052_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2052_run8.bind (run row17503Orientation.signs 8 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371))).map Grid.toRows)
private def box17503_12_gram2052_run16 : Option (Grid 11) := box17503_12_gram2052_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2052_run16_eq : (box17503_12_gram2052_run8.bind (run row17503Orientation.signs 8 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371)) = box17503_12_gram2052_run16 := by decide +kernel

private def box17503_12_gram2052_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2052_run16.bind (run row17503Orientation.signs 8 0x905292717251213032a997a875a893a890a8a285))).map Grid.toRows)
private def box17503_12_gram2052_run24 : Option (Grid 11) := box17503_12_gram2052_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2052_run24_eq : (box17503_12_gram2052_run16.bind (run row17503Orientation.signs 8 0x905292717251213032a997a875a893a890a8a285)) = box17503_12_gram2052_run24 := by decide +kernel

private def box17503_12_gram2052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2052_run24.bind (run row17503Orientation.signs 2 0x90529271))).map Grid.toRows)
private def box17503_12_gram2052_run32 : Option (Grid 11) := box17503_12_gram2052_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2052_run32_eq : (box17503_12_gram2052_run24.bind (run row17503Orientation.signs 2 0x90529271)) = box17503_12_gram2052_run32 := by decide +kernel

private theorem box17503_12_gram2052_run : box17503_12_gram2050_right.bind (run row17503Orientation.signs 34 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371903182a0328091a851a850a891a47183a08387a184a1a9819381a08150818031) = box17503_12_gram2052_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371903182a0328091a851a850a891a47183a08387a184a1a9819381a08150818031 box17503_12_gram2052_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371903182a0328091a851a850a891a47183 box17503_12_gram2052_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371 box17503_12_gram2052_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905292717251213032a997a875a893a890a8a285 box17503_12_gram2052_run24_eq (box17503_12_gram2052_run32_eq))))

def box17503_12_gram2052 : Tree 11 := .close 34 0x905292717251213032a997a875a893a890a8a28591a451a495a3a94354a193814381a371903182a0328091a851a850a891a47183a08387a184a1a9819381a08150818031
private theorem box17503_12_gram2052_checked : box17503_12_gram2052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2050_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2052_run (by decide +kernel)

def box17503_12_gram2050 : Tree 11 := .split 12 0x91a451a4a98191a454a1a98195a853a851a891a487a382a0 1 8 (139477666303064) box17503_12_gram2051 box17503_12_gram2052
private theorem box17503_12_gram2050_checked : box17503_12_gram2050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2046_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2050_run box17503_12_gram2050_left_eq box17503_12_gram2050_right_eq box17503_12_gram2051_checked box17503_12_gram2052_checked

def box17503_12_gram2046 : Tree 11 := .split 19 0x82a0a28582a0a28550a454a182a051a487a354a1a371a27184a051a4718387a140a1a041a031 8 10 (-38253123114219) box17503_12_gram2047 box17503_12_gram2050
private theorem box17503_12_gram2046_checked : box17503_12_gram2046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2038_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2046_run box17503_12_gram2046_left_eq box17503_12_gram2046_right_eq box17503_12_gram2047_checked box17503_12_gram2050_checked

def box17503_12_gram2038 : Tree 11 := .split 1 0x8031 1 10 (187378836967208) box17503_12_gram2039 box17503_12_gram2046
private theorem box17503_12_gram2038_checked : box17503_12_gram2038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2028_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2038_run box17503_12_gram2038_left_eq box17503_12_gram2038_right_eq box17503_12_gram2039_checked box17503_12_gram2046_checked

def box17503_12_gram2028 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram2029 box17503_12_gram2038
theorem box17503_12_gram2028_checked : box17503_12_gram2028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2027_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2028_run box17503_12_gram2028_left_eq box17503_12_gram2028_right_eq box17503_12_gram2029_checked box17503_12_gram2038_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
