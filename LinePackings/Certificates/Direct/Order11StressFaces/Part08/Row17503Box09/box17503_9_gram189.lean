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
private def box17503_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram113_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_9_gram189_run0 : Option (Grid 11) := box17503_9_gram189_run0Rows.map Grid.ofRows
private theorem box17503_9_gram189_run0_eq : (box17503_9_gram113_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram189_run0 := by decide +kernel

private theorem box17503_9_gram189_run : box17503_9_gram113_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram189_run0 :=
  box17503_9_gram189_run0_eq

private def box17503_9_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram189_run0 0 0 1 10 (72774703502950) false).map Grid.toRows)
private def box17503_9_gram189_left : Option (Grid 11) := box17503_9_gram189_leftRows.map Grid.ofRows
private theorem box17503_9_gram189_left_eq : splitChild? row17503Orientation.signs box17503_9_gram189_run0 0 0 1 10 (72774703502950) false = box17503_9_gram189_left := by decide +kernel

private def box17503_9_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram189_run0 0 0 1 10 (72774703502950) true).map Grid.toRows)
private def box17503_9_gram189_right : Option (Grid 11) := box17503_9_gram189_rightRows.map Grid.ofRows
private theorem box17503_9_gram189_right_eq : splitChild? row17503Orientation.signs box17503_9_gram189_run0 0 0 1 10 (72774703502950) true = box17503_9_gram189_right := by decide +kernel

private def box17503_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram189_left.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_9_gram190_run0 : Option (Grid 11) := box17503_9_gram190_run0Rows.map Grid.ofRows
private theorem box17503_9_gram190_run0_eq : (box17503_9_gram189_left.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_9_gram190_run0 := by decide +kernel

private theorem box17503_9_gram190_run : box17503_9_gram189_left.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_9_gram190_run0 :=
  box17503_9_gram190_run0_eq

private def box17503_9_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram190_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram190_left : Option (Grid 11) := box17503_9_gram190_leftRows.map Grid.ofRows
private theorem box17503_9_gram190_left_eq : splitChild? row17503Orientation.signs box17503_9_gram190_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram190_left := by decide +kernel

private def box17503_9_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram190_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram190_right : Option (Grid 11) := box17503_9_gram190_rightRows.map Grid.ofRows
private theorem box17503_9_gram190_right_eq : splitChild? row17503Orientation.signs box17503_9_gram190_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram190_right := by decide +kernel

private def box17503_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram190_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_9_gram191_run0 : Option (Grid 11) := box17503_9_gram191_run0Rows.map Grid.ofRows
private theorem box17503_9_gram191_run0_eq : (box17503_9_gram190_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_9_gram191_run0 := by decide +kernel

private theorem box17503_9_gram191_run : box17503_9_gram190_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_9_gram191_run0 :=
  box17503_9_gram191_run0_eq

private def box17503_9_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram191_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram191_left : Option (Grid 11) := box17503_9_gram191_leftRows.map Grid.ofRows
private theorem box17503_9_gram191_left_eq : splitChild? row17503Orientation.signs box17503_9_gram191_run0 0 0 1 8 (174126806918569) false = box17503_9_gram191_left := by decide +kernel

private def box17503_9_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram191_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram191_right : Option (Grid 11) := box17503_9_gram191_rightRows.map Grid.ofRows
private theorem box17503_9_gram191_right_eq : splitChild? row17503Orientation.signs box17503_9_gram191_run0 0 0 1 8 (174126806918569) true = box17503_9_gram191_right := by decide +kernel

private def box17503_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram191_left.bind (run row17503Orientation.signs 8 0xa98090a1a98090a121a0a98090a1a0414031a9804381a041403184a14381a0818031))).map Grid.toRows)
private def box17503_9_gram192_run0 : Option (Grid 11) := box17503_9_gram192_run0Rows.map Grid.ofRows
private theorem box17503_9_gram192_run0_eq : (box17503_9_gram191_left.bind (run row17503Orientation.signs 8 0xa98090a1a98090a121a0a98090a1a0414031a9804381a041403184a14381a0818031)) = box17503_9_gram192_run0 := by decide +kernel

private def box17503_9_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram192_run0.bind (run row17503Orientation.signs 8 0xa98090a1a98090a121a0a98090a1a0414031))).map Grid.toRows)
private def box17503_9_gram192_run8 : Option (Grid 11) := box17503_9_gram192_run8Rows.map Grid.ofRows
private theorem box17503_9_gram192_run8_eq : (box17503_9_gram192_run0.bind (run row17503Orientation.signs 8 0xa98090a1a98090a121a0a98090a1a0414031)) = box17503_9_gram192_run8 := by decide +kernel

private def box17503_9_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram192_run8.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_9_gram192_run16 : Option (Grid 11) := box17503_9_gram192_run16Rows.map Grid.ofRows
private theorem box17503_9_gram192_run16_eq : (box17503_9_gram192_run8.bind (run row17503Orientation.signs 1 0xa980)) = box17503_9_gram192_run16 := by decide +kernel

private theorem box17503_9_gram192_run : box17503_9_gram191_left.bind (run row17503Orientation.signs 17 0xa98090a1a98090a121a0a98090a1a0414031a9804381a041403184a14381a0818031) = box17503_9_gram192_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa98090a1a98090a121a0a98090a1a0414031a9804381a041403184a14381a0818031 box17503_9_gram192_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa98090a1a98090a121a0a98090a1a0414031 box17503_9_gram192_run8_eq (box17503_9_gram192_run16_eq))

private def box17503_9_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram192_run16 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram192_left : Option (Grid 11) := box17503_9_gram192_leftRows.map Grid.ofRows
private theorem box17503_9_gram192_left_eq : splitChild? row17503Orientation.signs box17503_9_gram192_run16 0 0 1 10 (60200535394214) false = box17503_9_gram192_left := by decide +kernel

private def box17503_9_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram192_run16 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram192_right : Option (Grid 11) := box17503_9_gram192_rightRows.map Grid.ofRows
private theorem box17503_9_gram192_right_eq : splitChild? row17503Orientation.signs box17503_9_gram192_run16 0 0 1 10 (60200535394214) true = box17503_9_gram192_right := by decide +kernel

private def box17503_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram192_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a190a1a04121a0))).map Grid.toRows)
private def box17503_9_gram193_run0 : Option (Grid 11) := box17503_9_gram193_run0Rows.map Grid.ofRows
private theorem box17503_9_gram193_run0_eq : (box17503_9_gram192_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a190a1a04121a0)) = box17503_9_gram193_run0 := by decide +kernel

private def box17503_9_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram193_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27142a021a0a980))).map Grid.toRows)
private def box17503_9_gram193_run8 : Option (Grid 11) := box17503_9_gram193_run8Rows.map Grid.ofRows
private theorem box17503_9_gram193_run8_eq : (box17503_9_gram193_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27142a021a0a980)) = box17503_9_gram193_run8 := by decide +kernel

private def box17503_9_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram193_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_9_gram193_run16 : Option (Grid 11) := box17503_9_gram193_run16Rows.map Grid.ofRows
private theorem box17503_9_gram193_run16_eq : (box17503_9_gram193_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_9_gram193_run16 := by decide +kernel

private theorem box17503_9_gram193_run : box17503_9_gram192_left.bind (run row17503Orientation.signs 19 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a190a1a04121a0) = box17503_9_gram193_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a190a1a04121a0 box17503_9_gram193_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285824392a142a14381a27142a021a0a980 box17503_9_gram193_run8_eq (box17503_9_gram193_run16_eq))

def box17503_9_gram193 : Tree 11 := .close 19 0x21a77296a285824392a142a14381a27142a021a0a9803210729697a184a192a190a1a04121a0
private theorem box17503_9_gram193_checked : box17503_9_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram193_run (by decide +kernel)

private def box17503_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram192_right.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a192a140a1a081))).map Grid.toRows)
private def box17503_9_gram194_run0 : Option (Grid 11) := box17503_9_gram194_run0Rows.map Grid.ofRows
private theorem box17503_9_gram194_run0_eq : (box17503_9_gram192_right.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a192a140a1a081)) = box17503_9_gram194_run0 := by decide +kernel

private def box17503_9_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram194_run0.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a8))).map Grid.toRows)
private def box17503_9_gram194_run8 : Option (Grid 11) := box17503_9_gram194_run8Rows.map Grid.ofRows
private theorem box17503_9_gram194_run8_eq : (box17503_9_gram194_run0.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a8)) = box17503_9_gram194_run8 := by decide +kernel

private def box17503_9_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram194_run8.bind (run row17503Orientation.signs 7 0x8321218082404210321021a99276))).map Grid.toRows)
private def box17503_9_gram194_run16 : Option (Grid 11) := box17503_9_gram194_run16Rows.map Grid.ofRows
private theorem box17503_9_gram194_run16_eq : (box17503_9_gram194_run8.bind (run row17503Orientation.signs 7 0x8321218082404210321021a99276)) = box17503_9_gram194_run16 := by decide +kernel

private theorem box17503_9_gram194_run : box17503_9_gram192_right.bind (run row17503Orientation.signs 23 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a192a140a1a081) = box17503_9_gram194_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a192a140a1a081 box17503_9_gram194_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a8 box17503_9_gram194_run8_eq (box17503_9_gram194_run16_eq))

def box17503_9_gram194 : Tree 11 := .close 23 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a192a140a1a081
private theorem box17503_9_gram194_checked : box17503_9_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram192_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram194_run (by decide +kernel)

def box17503_9_gram192 : Tree 11 := .split 17 0xa98090a1a98090a121a0a98090a1a0414031a9804381a041403184a14381a0818031 1 10 (60200535394214) box17503_9_gram193 box17503_9_gram194
private theorem box17503_9_gram192_checked : box17503_9_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram191_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram192_run box17503_9_gram192_left_eq box17503_9_gram192_right_eq box17503_9_gram193_checked box17503_9_gram194_checked

private def box17503_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram191_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_9_gram195_run0 : Option (Grid 11) := box17503_9_gram195_run0Rows.map Grid.ofRows
private theorem box17503_9_gram195_run0_eq : (box17503_9_gram191_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_9_gram195_run0 := by decide +kernel

private theorem box17503_9_gram195_run : box17503_9_gram191_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_9_gram195_run0 :=
  box17503_9_gram195_run0_eq

def box17503_9_gram195 : Tree 11 := .close 2 0xa0848431
private theorem box17503_9_gram195_checked : box17503_9_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram195_run (by decide +kernel)

def box17503_9_gram191 : Tree 11 := .split 1 0x91a8 1 8 (174126806918569) box17503_9_gram192 box17503_9_gram195
private theorem box17503_9_gram191_checked : box17503_9_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram190_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram191_run box17503_9_gram191_left_eq box17503_9_gram191_right_eq box17503_9_gram192_checked box17503_9_gram195_checked

private def box17503_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram190_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram196_run0 : Option (Grid 11) := box17503_9_gram196_run0Rows.map Grid.ofRows
private theorem box17503_9_gram196_run0_eq : (box17503_9_gram190_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram196_run0 := by decide +kernel

private theorem box17503_9_gram196_run : box17503_9_gram190_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram196_run0 :=
  box17503_9_gram196_run0_eq

private def box17503_9_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram196_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram196_left : Option (Grid 11) := box17503_9_gram196_leftRows.map Grid.ofRows
private theorem box17503_9_gram196_left_eq : splitChild? row17503Orientation.signs box17503_9_gram196_run0 0 0 1 8 (174126806918569) false = box17503_9_gram196_left := by decide +kernel

private def box17503_9_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram196_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram196_right : Option (Grid 11) := box17503_9_gram196_rightRows.map Grid.ofRows
private theorem box17503_9_gram196_right_eq : splitChild? row17503Orientation.signs box17503_9_gram196_run0 0 0 1 8 (174126806918569) true = box17503_9_gram196_right := by decide +kernel

private def box17503_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram196_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_9_gram197_run0 : Option (Grid 11) := box17503_9_gram197_run0Rows.map Grid.ofRows
private theorem box17503_9_gram197_run0_eq : (box17503_9_gram196_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_9_gram197_run0 := by decide +kernel

private theorem box17503_9_gram197_run : box17503_9_gram196_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_9_gram197_run0 :=
  box17503_9_gram197_run0_eq

private def box17503_9_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram197_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram197_left : Option (Grid 11) := box17503_9_gram197_leftRows.map Grid.ofRows
private theorem box17503_9_gram197_left_eq : splitChild? row17503Orientation.signs box17503_9_gram197_run0 0 0 1 10 (60200535394214) false = box17503_9_gram197_left := by decide +kernel

private def box17503_9_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram197_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram197_right : Option (Grid 11) := box17503_9_gram197_rightRows.map Grid.ofRows
private theorem box17503_9_gram197_right_eq : splitChild? row17503Orientation.signs box17503_9_gram197_run0 0 0 1 10 (60200535394214) true = box17503_9_gram197_right := by decide +kernel

private def box17503_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram197_left.bind (run row17503Orientation.signs 8 0xa04140314381a9419041918484a140a1))).map Grid.toRows)
private def box17503_9_gram198_run0 : Option (Grid 11) := box17503_9_gram198_run0Rows.map Grid.ofRows
private theorem box17503_9_gram198_run0_eq : (box17503_9_gram197_left.bind (run row17503Orientation.signs 8 0xa04140314381a9419041918484a140a1)) = box17503_9_gram198_run0 := by decide +kernel

private theorem box17503_9_gram198_run : box17503_9_gram197_left.bind (run row17503Orientation.signs 8 0xa04140314381a9419041918484a140a1) = box17503_9_gram198_run0 :=
  box17503_9_gram198_run0_eq

private def box17503_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram198_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram198_left : Option (Grid 11) := box17503_9_gram198_leftRows.map Grid.ofRows
private theorem box17503_9_gram198_left_eq : splitChild? row17503Orientation.signs box17503_9_gram198_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram198_left := by decide +kernel

private def box17503_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram198_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram198_right : Option (Grid 11) := box17503_9_gram198_rightRows.map Grid.ofRows
private theorem box17503_9_gram198_right_eq : splitChild? row17503Orientation.signs box17503_9_gram198_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram198_right := by decide +kernel

private def box17503_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram198_left.bind (run row17503Orientation.signs 6 0x90a1512050a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram199_run0 : Option (Grid 11) := box17503_9_gram199_run0Rows.map Grid.ofRows
private theorem box17503_9_gram199_run0_eq : (box17503_9_gram198_left.bind (run row17503Orientation.signs 6 0x90a1512050a8918484a1a081)) = box17503_9_gram199_run0 := by decide +kernel

private theorem box17503_9_gram199_run : box17503_9_gram198_left.bind (run row17503Orientation.signs 6 0x90a1512050a8918484a1a081) = box17503_9_gram199_run0 :=
  box17503_9_gram199_run0_eq

private def box17503_9_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram199_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram199_left : Option (Grid 11) := box17503_9_gram199_leftRows.map Grid.ofRows
private theorem box17503_9_gram199_left_eq : splitChild? row17503Orientation.signs box17503_9_gram199_run0 0 0 1 8 (161932018082701) false = box17503_9_gram199_left := by decide +kernel

private def box17503_9_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram199_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram199_right : Option (Grid 11) := box17503_9_gram199_rightRows.map Grid.ofRows
private theorem box17503_9_gram199_right_eq : splitChild? row17503Orientation.signs box17503_9_gram199_run0 0 0 1 8 (161932018082701) true = box17503_9_gram199_right := by decide +kernel

private def box17503_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram199_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a0818031))).map Grid.toRows)
private def box17503_9_gram200_run0 : Option (Grid 11) := box17503_9_gram200_run0Rows.map Grid.ofRows
private theorem box17503_9_gram200_run0_eq : (box17503_9_gram199_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a0818031)) = box17503_9_gram200_run0 := by decide +kernel

private def box17503_9_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram200_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_9_gram200_run8 : Option (Grid 11) := box17503_9_gram200_run8Rows.map Grid.ofRows
private theorem box17503_9_gram200_run8_eq : (box17503_9_gram200_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_9_gram200_run8 := by decide +kernel

private theorem box17503_9_gram200_run : box17503_9_gram199_left.bind (run row17503Orientation.signs 10 0x927697a192a172a1a25121a0a98051a8a0818031) = box17503_9_gram200_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a0a98051a8a0818031 box17503_9_gram200_run0_eq (box17503_9_gram200_run8_eq)

def box17503_9_gram200 : Tree 11 := .close 10 0x927697a192a172a1a25121a0a98051a8a0818031
private theorem box17503_9_gram200_checked : box17503_9_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram199_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram200_run (by decide +kernel)

private def box17503_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram199_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a08184318031))).map Grid.toRows)
private def box17503_9_gram201_run0 : Option (Grid 11) := box17503_9_gram201_run0Rows.map Grid.ofRows
private theorem box17503_9_gram201_run0_eq : (box17503_9_gram199_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a08184318031)) = box17503_9_gram201_run0 := by decide +kernel

private def box17503_9_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram201_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a8))).map Grid.toRows)
private def box17503_9_gram201_run8 : Option (Grid 11) := box17503_9_gram201_run8Rows.map Grid.ofRows
private theorem box17503_9_gram201_run8_eq : (box17503_9_gram201_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a8)) = box17503_9_gram201_run8 := by decide +kernel

private def box17503_9_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram201_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_9_gram201_run16 : Option (Grid 11) := box17503_9_gram201_run16Rows.map Grid.ofRows
private theorem box17503_9_gram201_run16_eq : (box17503_9_gram201_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_9_gram201_run16 := by decide +kernel

private theorem box17503_9_gram201_run : box17503_9_gram199_right.bind (run row17503Orientation.signs 17 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a08184318031) = box17503_9_gram201_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a08184318031 box17503_9_gram201_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a25121a0a980512051a8 box17503_9_gram201_run8_eq (box17503_9_gram201_run16_eq))

def box17503_9_gram201 : Tree 11 := .close 17 0x927697a192a172a1a25121a0a980512051a850a89184908484a140a1a08184318031
private theorem box17503_9_gram201_checked : box17503_9_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram199_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram201_run (by decide +kernel)

def box17503_9_gram199 : Tree 11 := .split 6 0x90a1512050a8918484a1a081 1 8 (161932018082701) box17503_9_gram200 box17503_9_gram201
private theorem box17503_9_gram199_checked : box17503_9_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram198_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram199_run box17503_9_gram199_left_eq box17503_9_gram199_right_eq box17503_9_gram200_checked box17503_9_gram201_checked

private def box17503_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram198_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_9_gram202_run0 : Option (Grid 11) := box17503_9_gram202_run0Rows.map Grid.ofRows
private theorem box17503_9_gram202_run0_eq : (box17503_9_gram198_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_9_gram202_run0 := by decide +kernel

private theorem box17503_9_gram202_run : box17503_9_gram198_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_9_gram202_run0 :=
  box17503_9_gram202_run0_eq

private def box17503_9_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram202_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram202_left : Option (Grid 11) := box17503_9_gram202_leftRows.map Grid.ofRows
private theorem box17503_9_gram202_left_eq : splitChild? row17503Orientation.signs box17503_9_gram202_run0 0 0 1 8 (161932018082701) false = box17503_9_gram202_left := by decide +kernel

private def box17503_9_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram202_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram202_right : Option (Grid 11) := box17503_9_gram202_rightRows.map Grid.ofRows
private theorem box17503_9_gram202_right_eq : splitChild? row17503Orientation.signs box17503_9_gram202_run0 0 0 1 8 (161932018082701) true = box17503_9_gram202_right := by decide +kernel

private def box17503_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram202_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a0818031))).map Grid.toRows)
private def box17503_9_gram203_run0 : Option (Grid 11) := box17503_9_gram203_run0Rows.map Grid.ofRows
private theorem box17503_9_gram203_run0_eq : (box17503_9_gram202_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a0818031)) = box17503_9_gram203_run0 := by decide +kernel

private def box17503_9_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram203_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_9_gram203_run8 : Option (Grid 11) := box17503_9_gram203_run8Rows.map Grid.ofRows
private theorem box17503_9_gram203_run8_eq : (box17503_9_gram203_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_9_gram203_run8 := by decide +kernel

private theorem box17503_9_gram203_run : box17503_9_gram202_left.bind (run row17503Orientation.signs 11 0x927697a192a172a1a25121a0a98051a890a1a0818031) = box17503_9_gram203_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0a98051a890a1a0818031 box17503_9_gram203_run0_eq (box17503_9_gram203_run8_eq)

def box17503_9_gram203 : Tree 11 := .close 11 0x927697a192a172a1a25121a0a98051a890a1a0818031
private theorem box17503_9_gram203_checked : box17503_9_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram202_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram203_run (by decide +kernel)

private def box17503_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram202_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25121a0a980512051a850a8918490a1a0818031))).map Grid.toRows)
private def box17503_9_gram204_run0 : Option (Grid 11) := box17503_9_gram204_run0Rows.map Grid.ofRows
private theorem box17503_9_gram204_run0_eq : (box17503_9_gram202_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25121a0a980512051a850a8918490a1a0818031)) = box17503_9_gram204_run0 := by decide +kernel

private def box17503_9_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram204_run0.bind (run row17503Orientation.signs 7 0x512021a9927697a172a1a25121a0))).map Grid.toRows)
private def box17503_9_gram204_run8 : Option (Grid 11) := box17503_9_gram204_run8Rows.map Grid.ofRows
private theorem box17503_9_gram204_run8_eq : (box17503_9_gram204_run0.bind (run row17503Orientation.signs 7 0x512021a9927697a172a1a25121a0)) = box17503_9_gram204_run8 := by decide +kernel

private theorem box17503_9_gram204_run : box17503_9_gram202_right.bind (run row17503Orientation.signs 15 0x512021a9927697a172a1a25121a0a980512051a850a8918490a1a0818031) = box17503_9_gram204_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a9927697a172a1a25121a0a980512051a850a8918490a1a0818031 box17503_9_gram204_run0_eq (box17503_9_gram204_run8_eq)

def box17503_9_gram204 : Tree 11 := .close 15 0x512021a9927697a172a1a25121a0a980512051a850a8918490a1a0818031
private theorem box17503_9_gram204_checked : box17503_9_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram202_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram204_run (by decide +kernel)

def box17503_9_gram202 : Tree 11 := .split 2 0x512050a8 1 8 (161932018082701) box17503_9_gram203 box17503_9_gram204
private theorem box17503_9_gram202_checked : box17503_9_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram198_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram202_run box17503_9_gram202_left_eq box17503_9_gram202_right_eq box17503_9_gram203_checked box17503_9_gram204_checked

def box17503_9_gram198 : Tree 11 := .split 8 0xa04140314381a9419041918484a140a1 8 10 (-160793880264100) box17503_9_gram199 box17503_9_gram202
private theorem box17503_9_gram198_checked : box17503_9_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram197_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram198_run box17503_9_gram198_left_eq box17503_9_gram198_right_eq box17503_9_gram199_checked box17503_9_gram202_checked

private def box17503_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram197_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081))).map Grid.toRows)
private def box17503_9_gram205_run0 : Option (Grid 11) := box17503_9_gram205_run0Rows.map Grid.ofRows
private theorem box17503_9_gram205_run0_eq : (box17503_9_gram197_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081)) = box17503_9_gram205_run0 := by decide +kernel

private theorem box17503_9_gram205_run : box17503_9_gram197_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081) = box17503_9_gram205_run0 :=
  box17503_9_gram205_run0_eq

private def box17503_9_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram205_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram205_left : Option (Grid 11) := box17503_9_gram205_leftRows.map Grid.ofRows
private theorem box17503_9_gram205_left_eq : splitChild? row17503Orientation.signs box17503_9_gram205_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram205_left := by decide +kernel

private def box17503_9_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram205_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram205_right : Option (Grid 11) := box17503_9_gram205_rightRows.map Grid.ofRows
private theorem box17503_9_gram205_right_eq : splitChild? row17503Orientation.signs box17503_9_gram205_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram205_right := by decide +kernel

private def box17503_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram205_left.bind (run row17503Orientation.signs 8 0xa0414031321090a14381a94121a0918484a1a081))).map Grid.toRows)
private def box17503_9_gram206_run0 : Option (Grid 11) := box17503_9_gram206_run0Rows.map Grid.ofRows
private theorem box17503_9_gram206_run0_eq : (box17503_9_gram205_left.bind (run row17503Orientation.signs 8 0xa0414031321090a14381a94121a0918484a1a081)) = box17503_9_gram206_run0 := by decide +kernel

private def box17503_9_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram206_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_9_gram206_run8 : Option (Grid 11) := box17503_9_gram206_run8Rows.map Grid.ofRows
private theorem box17503_9_gram206_run8_eq : (box17503_9_gram206_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_9_gram206_run8 := by decide +kernel

private theorem box17503_9_gram206_run : box17503_9_gram205_left.bind (run row17503Orientation.signs 10 0xa0414031321090a14381a94121a0918484a1a081) = box17503_9_gram206_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0414031321090a14381a94121a0918484a1a081 box17503_9_gram206_run0_eq (box17503_9_gram206_run8_eq)

private def box17503_9_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram206_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram206_left : Option (Grid 11) := box17503_9_gram206_leftRows.map Grid.ofRows
private theorem box17503_9_gram206_left_eq : splitChild? row17503Orientation.signs box17503_9_gram206_run8 0 0 1 8 (161932018082701) false = box17503_9_gram206_left := by decide +kernel

private def box17503_9_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram206_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram206_right : Option (Grid 11) := box17503_9_gram206_rightRows.map Grid.ofRows
private theorem box17503_9_gram206_right_eq : splitChild? row17503Orientation.signs box17503_9_gram206_run8 0 0 1 8 (161932018082701) true = box17503_9_gram206_right := by decide +kernel

private def box17503_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram206_left.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a5a28597a172a1a2518231403142a021a0a980512051a850a8718387a140a14381a08190818031))).map Grid.toRows)
private def box17503_9_gram207_run0 : Option (Grid 11) := box17503_9_gram207_run0Rows.map Grid.ofRows
private theorem box17503_9_gram207_run0_eq : (box17503_9_gram206_left.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a5a28597a172a1a2518231403142a021a0a980512051a850a8718387a140a14381a08190818031)) = box17503_9_gram207_run0 := by decide +kernel

private def box17503_9_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram207_run0.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a5a28597a172a1a2518231403142a021a0a980512051a8))).map Grid.toRows)
private def box17503_9_gram207_run8 : Option (Grid 11) := box17503_9_gram207_run8Rows.map Grid.ofRows
private theorem box17503_9_gram207_run8_eq : (box17503_9_gram207_run0.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a5a28597a172a1a2518231403142a021a0a980512051a8)) = box17503_9_gram207_run8 := by decide +kernel

private def box17503_9_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram207_run8.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a5a28597a172a1))).map Grid.toRows)
private def box17503_9_gram207_run16 : Option (Grid 11) := box17503_9_gram207_run16Rows.map Grid.ofRows
private theorem box17503_9_gram207_run16_eq : (box17503_9_gram207_run8.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a5a28597a172a1)) = box17503_9_gram207_run16 := by decide +kernel

private def box17503_9_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram207_run16.bind (run row17503Orientation.signs 3 0x832121808240))).map Grid.toRows)
private def box17503_9_gram207_run24 : Option (Grid 11) := box17503_9_gram207_run24Rows.map Grid.ofRows
private theorem box17503_9_gram207_run24_eq : (box17503_9_gram207_run16.bind (run row17503Orientation.signs 3 0x832121808240)) = box17503_9_gram207_run24 := by decide +kernel

private theorem box17503_9_gram207_run : box17503_9_gram206_left.bind (run row17503Orientation.signs 27 0x8321218082404210321021a9927682a5a28597a172a1a2518231403142a021a0a980512051a850a8718387a140a14381a08190818031) = box17503_9_gram207_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8321218082404210321021a9927682a5a28597a172a1a2518231403142a021a0a980512051a850a8718387a140a14381a08190818031 box17503_9_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8321218082404210321021a9927682a5a28597a172a1a2518231403142a021a0a980512051a8 box17503_9_gram207_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8321218082404210321021a9927682a5a28597a172a1 box17503_9_gram207_run16_eq (box17503_9_gram207_run24_eq)))

def box17503_9_gram207 : Tree 11 := .close 27 0x8321218082404210321021a9927682a5a28597a172a1a2518231403142a021a0a980512051a850a8718387a140a14381a08190818031
private theorem box17503_9_gram207_checked : box17503_9_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram206_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram207_run (by decide +kernel)

private def box17503_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram206_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_9_gram208_run0 : Option (Grid 11) := box17503_9_gram208_run0Rows.map Grid.ofRows
private theorem box17503_9_gram208_run0_eq : (box17503_9_gram206_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031)) = box17503_9_gram208_run0 := by decide +kernel

private def box17503_9_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram208_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_9_gram208_run8 : Option (Grid 11) := box17503_9_gram208_run8Rows.map Grid.ofRows
private theorem box17503_9_gram208_run8_eq : (box17503_9_gram208_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120)) = box17503_9_gram208_run8 := by decide +kernel

private theorem box17503_9_gram208_run : box17503_9_gram206_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031) = box17503_9_gram208_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031 box17503_9_gram208_run0_eq (box17503_9_gram208_run8_eq)

def box17503_9_gram208 : Tree 11 := .close 16 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031
private theorem box17503_9_gram208_checked : box17503_9_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram206_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram208_run (by decide +kernel)

def box17503_9_gram206 : Tree 11 := .split 10 0xa0414031321090a14381a94121a0918484a1a081 1 8 (161932018082701) box17503_9_gram207 box17503_9_gram208
private theorem box17503_9_gram206_checked : box17503_9_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram205_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram206_run box17503_9_gram206_left_eq box17503_9_gram206_right_eq box17503_9_gram207_checked box17503_9_gram208_checked

private theorem box17503_9_gram209_run : box17503_9_gram205_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram205_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram205_right

private def box17503_9_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram205_right 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram209_left : Option (Grid 11) := box17503_9_gram209_leftRows.map Grid.ofRows
private theorem box17503_9_gram209_left_eq : splitChild? row17503Orientation.signs box17503_9_gram205_right 0 0 1 8 (161932018082701) false = box17503_9_gram209_left := by decide +kernel

private def box17503_9_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram205_right 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram209_right : Option (Grid 11) := box17503_9_gram209_rightRows.map Grid.ofRows
private theorem box17503_9_gram209_right_eq : splitChild? row17503Orientation.signs box17503_9_gram205_right 0 0 1 8 (161932018082701) true = box17503_9_gram209_right := by decide +kernel

private def box17503_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram209_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram210_run0 : Option (Grid 11) := box17503_9_gram210_run0Rows.map Grid.ofRows
private theorem box17503_9_gram210_run0_eq : (box17503_9_gram209_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a0818031)) = box17503_9_gram210_run0 := by decide +kernel

private def box17503_9_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram210_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a9805120))).map Grid.toRows)
private def box17503_9_gram210_run8 : Option (Grid 11) := box17503_9_gram210_run8Rows.map Grid.ofRows
private theorem box17503_9_gram210_run8_eq : (box17503_9_gram210_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a9805120)) = box17503_9_gram210_run8 := by decide +kernel

private def box17503_9_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram210_run8.bind (run row17503Orientation.signs 5 0x21a921a772969276a285))).map Grid.toRows)
private def box17503_9_gram210_run16 : Option (Grid 11) := box17503_9_gram210_run16Rows.map Grid.ofRows
private theorem box17503_9_gram210_run16_eq : (box17503_9_gram210_run8.bind (run row17503Orientation.signs 5 0x21a921a772969276a285)) = box17503_9_gram210_run16 := by decide +kernel

private theorem box17503_9_gram210_run : box17503_9_gram209_left.bind (run row17503Orientation.signs 21 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a0818031) = box17503_9_gram210_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a0818031 box17503_9_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a772969276a28597a192a172a1a25182a021a0a9805120 box17503_9_gram210_run8_eq (box17503_9_gram210_run16_eq))

def box17503_9_gram210 : Tree 11 := .close 21 0x21a921a772969276a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a981a0818031
private theorem box17503_9_gram210_checked : box17503_9_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram209_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram210_run (by decide +kernel)

private def box17503_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram209_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729692a19081a251a041403121a0512091a851a850a897a190a1a9814381a08184318031))).map Grid.toRows)
private def box17503_9_gram211_run0 : Option (Grid 11) := box17503_9_gram211_run0Rows.map Grid.ofRows
private theorem box17503_9_gram211_run0_eq : (box17503_9_gram209_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729692a19081a251a041403121a0512091a851a850a897a190a1a9814381a08184318031)) = box17503_9_gram211_run0 := by decide +kernel

private def box17503_9_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram211_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729692a19081a251a041403121a0512091a851a8))).map Grid.toRows)
private def box17503_9_gram211_run8 : Option (Grid 11) := box17503_9_gram211_run8Rows.map Grid.ofRows
private theorem box17503_9_gram211_run8_eq : (box17503_9_gram211_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729692a19081a251a041403121a0512091a851a8)) = box17503_9_gram211_run8 := by decide +kernel

private def box17503_9_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram211_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729692a1))).map Grid.toRows)
private def box17503_9_gram211_run16 : Option (Grid 11) := box17503_9_gram211_run16Rows.map Grid.ofRows
private theorem box17503_9_gram211_run16_eq : (box17503_9_gram211_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729692a1)) = box17503_9_gram211_run16 := by decide +kernel

private def box17503_9_gram211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram211_run16.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_9_gram211_run24 : Option (Grid 11) := box17503_9_gram211_run24Rows.map Grid.ofRows
private theorem box17503_9_gram211_run24_eq : (box17503_9_gram211_run16.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_9_gram211_run24 := by decide +kernel

private theorem box17503_9_gram211_run : box17503_9_gram209_right.bind (run row17503Orientation.signs 26 0x927697a192a172a1a25121a0a98051a8729692a19081a251a041403121a0512091a851a850a897a190a1a9814381a08184318031) = box17503_9_gram211_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x927697a192a172a1a25121a0a98051a8729692a19081a251a041403121a0512091a851a850a897a190a1a9814381a08184318031 box17503_9_gram211_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a1a25121a0a98051a8729692a19081a251a041403121a0512091a851a8 box17503_9_gram211_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a0a98051a8729692a1 box17503_9_gram211_run16_eq (box17503_9_gram211_run24_eq)))

def box17503_9_gram211 : Tree 11 := .close 26 0x927697a192a172a1a25121a0a98051a8729692a19081a251a041403121a0512091a851a850a897a190a1a9814381a08184318031
private theorem box17503_9_gram211_checked : box17503_9_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram209_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram211_run (by decide +kernel)

def box17503_9_gram209 : Tree 11 := .split 0 0x0 1 8 (161932018082701) box17503_9_gram210 box17503_9_gram211
private theorem box17503_9_gram209_checked : box17503_9_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram205_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram209_run box17503_9_gram209_left_eq box17503_9_gram209_right_eq box17503_9_gram210_checked box17503_9_gram211_checked

def box17503_9_gram205 : Tree 11 := .split 8 0xa041403143819041918484a140a1a081 8 10 (-160793880264100) box17503_9_gram206 box17503_9_gram209
private theorem box17503_9_gram205_checked : box17503_9_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram197_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram205_run box17503_9_gram205_left_eq box17503_9_gram205_right_eq box17503_9_gram206_checked box17503_9_gram209_checked

def box17503_9_gram197 : Tree 11 := .split 2 0xa0818031 1 10 (60200535394214) box17503_9_gram198 box17503_9_gram205
private theorem box17503_9_gram197_checked : box17503_9_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram196_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram197_run box17503_9_gram197_left_eq box17503_9_gram197_right_eq box17503_9_gram198_checked box17503_9_gram205_checked

private def box17503_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram196_right.bind (run row17503Orientation.signs 8 0x321021a0a0414031438191a884a1a0818431))).map Grid.toRows)
private def box17503_9_gram212_run0 : Option (Grid 11) := box17503_9_gram212_run0Rows.map Grid.ofRows
private theorem box17503_9_gram212_run0_eq : (box17503_9_gram196_right.bind (run row17503Orientation.signs 8 0x321021a0a0414031438191a884a1a0818431)) = box17503_9_gram212_run0 := by decide +kernel

private def box17503_9_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram212_run0.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram212_run8 : Option (Grid 11) := box17503_9_gram212_run8Rows.map Grid.ofRows
private theorem box17503_9_gram212_run8_eq : (box17503_9_gram212_run0.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram212_run8 := by decide +kernel

private theorem box17503_9_gram212_run : box17503_9_gram196_right.bind (run row17503Orientation.signs 9 0x321021a0a0414031438191a884a1a0818431) = box17503_9_gram212_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x321021a0a0414031438191a884a1a0818431 box17503_9_gram212_run0_eq (box17503_9_gram212_run8_eq)

private def box17503_9_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram212_run8 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram212_left : Option (Grid 11) := box17503_9_gram212_leftRows.map Grid.ofRows
private theorem box17503_9_gram212_left_eq : splitChild? row17503Orientation.signs box17503_9_gram212_run8 0 0 1 10 (60200535394214) false = box17503_9_gram212_left := by decide +kernel

private def box17503_9_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram212_run8 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram212_right : Option (Grid 11) := box17503_9_gram212_rightRows.map Grid.ofRows
private theorem box17503_9_gram212_right_eq : splitChild? row17503Orientation.signs box17503_9_gram212_run8 0 0 1 10 (60200535394214) true = box17503_9_gram212_right := by decide +kernel

private def box17503_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram212_left.bind (run row17503Orientation.signs 8 0x804284323281428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0))).map Grid.toRows)
private def box17503_9_gram213_run0 : Option (Grid 11) := box17503_9_gram213_run0Rows.map Grid.ofRows
private theorem box17503_9_gram213_run0_eq : (box17503_9_gram212_left.bind (run row17503Orientation.signs 8 0x804284323281428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0)) = box17503_9_gram213_run0 := by decide +kernel

private def box17503_9_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram213_run0.bind (run row17503Orientation.signs 8 0x804284323281428082404298927682a597a172a1a27142a021a0a98072969084))).map Grid.toRows)
private def box17503_9_gram213_run8 : Option (Grid 11) := box17503_9_gram213_run8Rows.map Grid.ofRows
private theorem box17503_9_gram213_run8_eq : (box17503_9_gram213_run0.bind (run row17503Orientation.signs 8 0x804284323281428082404298927682a597a172a1a27142a021a0a98072969084)) = box17503_9_gram213_run8 := by decide +kernel

private def box17503_9_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram213_run8.bind (run row17503Orientation.signs 8 0x804284323281428082404298927682a5))).map Grid.toRows)
private def box17503_9_gram213_run16 : Option (Grid 11) := box17503_9_gram213_run16Rows.map Grid.ofRows
private theorem box17503_9_gram213_run16_eq : (box17503_9_gram213_run8.bind (run row17503Orientation.signs 8 0x804284323281428082404298927682a5)) = box17503_9_gram213_run16 := by decide +kernel

private theorem box17503_9_gram213_run : box17503_9_gram212_left.bind (run row17503Orientation.signs 24 0x804284323281428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0) = box17503_9_gram213_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x804284323281428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0 box17503_9_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x804284323281428082404298927682a597a172a1a27142a021a0a98072969084 box17503_9_gram213_run8_eq (box17503_9_gram213_run16_eq))

def box17503_9_gram213 : Tree 11 := .close 24 0x804284323281428082404298927682a597a172a1a27142a021a0a9807296908497a184a192a190a140a1a941a04121a0
private theorem box17503_9_gram213_checked : box17503_9_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram212_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram213_run (by decide +kernel)

private def box17503_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram212_right.bind (run row17503Orientation.signs 8 0xa852a2718231321021a77296a28597a192a172a1a271a941823121a091a8729697a192a1a081a941))).map Grid.toRows)
private def box17503_9_gram214_run0 : Option (Grid 11) := box17503_9_gram214_run0Rows.map Grid.ofRows
private theorem box17503_9_gram214_run0_eq : (box17503_9_gram212_right.bind (run row17503Orientation.signs 8 0xa852a2718231321021a77296a28597a192a172a1a271a941823121a091a8729697a192a1a081a941)) = box17503_9_gram214_run0 := by decide +kernel

private def box17503_9_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram214_run0.bind (run row17503Orientation.signs 8 0xa852a2718231321021a77296a28597a192a172a1a271a941))).map Grid.toRows)
private def box17503_9_gram214_run8 : Option (Grid 11) := box17503_9_gram214_run8Rows.map Grid.ofRows
private theorem box17503_9_gram214_run8_eq : (box17503_9_gram214_run0.bind (run row17503Orientation.signs 8 0xa852a2718231321021a77296a28597a192a172a1a271a941)) = box17503_9_gram214_run8 := by decide +kernel

private def box17503_9_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram214_run8.bind (run row17503Orientation.signs 4 0xa852a27182313210))).map Grid.toRows)
private def box17503_9_gram214_run16 : Option (Grid 11) := box17503_9_gram214_run16Rows.map Grid.ofRows
private theorem box17503_9_gram214_run16_eq : (box17503_9_gram214_run8.bind (run row17503Orientation.signs 4 0xa852a27182313210)) = box17503_9_gram214_run16 := by decide +kernel

private theorem box17503_9_gram214_run : box17503_9_gram212_right.bind (run row17503Orientation.signs 20 0xa852a2718231321021a77296a28597a192a172a1a271a941823121a091a8729697a192a1a081a941) = box17503_9_gram214_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa852a2718231321021a77296a28597a192a172a1a271a941823121a091a8729697a192a1a081a941 box17503_9_gram214_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a2718231321021a77296a28597a192a172a1a271a941 box17503_9_gram214_run8_eq (box17503_9_gram214_run16_eq))

def box17503_9_gram214 : Tree 11 := .close 20 0xa852a2718231321021a77296a28597a192a172a1a271a941823121a091a8729697a192a1a081a941
private theorem box17503_9_gram214_checked : box17503_9_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram212_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram214_run (by decide +kernel)

def box17503_9_gram212 : Tree 11 := .split 9 0x321021a0a0414031438191a884a1a0818431 1 10 (60200535394214) box17503_9_gram213 box17503_9_gram214
private theorem box17503_9_gram212_checked : box17503_9_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram196_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram212_run box17503_9_gram212_left_eq box17503_9_gram212_right_eq box17503_9_gram213_checked box17503_9_gram214_checked

def box17503_9_gram196 : Tree 11 := .split 1 0xa285 1 8 (174126806918569) box17503_9_gram197 box17503_9_gram212
private theorem box17503_9_gram196_checked : box17503_9_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram190_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram196_run box17503_9_gram196_left_eq box17503_9_gram196_right_eq box17503_9_gram197_checked box17503_9_gram212_checked

def box17503_9_gram190 : Tree 11 := .split 3 0x904140314381 8 10 (-173368048372835) box17503_9_gram191 box17503_9_gram196
private theorem box17503_9_gram190_checked : box17503_9_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram189_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram190_run box17503_9_gram190_left_eq box17503_9_gram190_right_eq box17503_9_gram191_checked box17503_9_gram196_checked

private theorem box17503_9_gram215_run : box17503_9_gram189_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram189_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram189_right

private def box17503_9_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram189_right 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram215_left : Option (Grid 11) := box17503_9_gram215_leftRows.map Grid.ofRows
private theorem box17503_9_gram215_left_eq : splitChild? row17503Orientation.signs box17503_9_gram189_right 0 0 8 10 (-173368048372835) false = box17503_9_gram215_left := by decide +kernel

private def box17503_9_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram189_right 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram215_right : Option (Grid 11) := box17503_9_gram215_rightRows.map Grid.ofRows
private theorem box17503_9_gram215_right_eq : splitChild? row17503Orientation.signs box17503_9_gram189_right 0 0 8 10 (-173368048372835) true = box17503_9_gram215_right := by decide +kernel

private def box17503_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram215_left.bind (run row17503Orientation.signs 8 0x619484a964a961a9a69797a1a94191a8))).map Grid.toRows)
private def box17503_9_gram216_run0 : Option (Grid 11) := box17503_9_gram216_run0Rows.map Grid.ofRows
private theorem box17503_9_gram216_run0_eq : (box17503_9_gram215_left.bind (run row17503Orientation.signs 8 0x619484a964a961a9a69797a1a94191a8)) = box17503_9_gram216_run0 := by decide +kernel

private theorem box17503_9_gram216_run : box17503_9_gram215_left.bind (run row17503Orientation.signs 8 0x619484a964a961a9a69797a1a94191a8) = box17503_9_gram216_run0 :=
  box17503_9_gram216_run0_eq

private def box17503_9_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram216_run0 0 0 1 8 (173136750895167) false).map Grid.toRows)
private def box17503_9_gram216_left : Option (Grid 11) := box17503_9_gram216_leftRows.map Grid.ofRows
private theorem box17503_9_gram216_left_eq : splitChild? row17503Orientation.signs box17503_9_gram216_run0 0 0 1 8 (173136750895167) false = box17503_9_gram216_left := by decide +kernel

private def box17503_9_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram216_run0 0 0 1 8 (173136750895167) true).map Grid.toRows)
private def box17503_9_gram216_right : Option (Grid 11) := box17503_9_gram216_rightRows.map Grid.ofRows
private theorem box17503_9_gram216_right_eq : splitChild? row17503Orientation.signs box17503_9_gram216_run0 0 0 1 8 (173136750895167) true = box17503_9_gram216_right := by decide +kernel

private def box17503_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram216_left.bind (run row17503Orientation.signs 8 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041403121a061a997a14381a671a0414031718387a184a140a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram217_run0 : Option (Grid 11) := box17503_9_gram217_run0Rows.map Grid.ofRows
private theorem box17503_9_gram217_run0_eq : (box17503_9_gram216_left.bind (run row17503Orientation.signs 8 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041403121a061a997a14381a671a0414031718387a184a140a193814381a0818031)) = box17503_9_gram217_run0 := by decide +kernel

private def box17503_9_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram217_run0.bind (run row17503Orientation.signs 8 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041403121a061a997a14381a671a0414031))).map Grid.toRows)
private def box17503_9_gram217_run8 : Option (Grid 11) := box17503_9_gram217_run8Rows.map Grid.ofRows
private theorem box17503_9_gram217_run8_eq : (box17503_9_gram217_run0.bind (run row17503Orientation.signs 8 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041403121a061a997a14381a671a0414031)) = box17503_9_gram217_run8 := by decide +kernel

private def box17503_9_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram217_run8.bind (run row17503Orientation.signs 8 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041))).map Grid.toRows)
private def box17503_9_gram217_run16 : Option (Grid 11) := box17503_9_gram217_run16Rows.map Grid.ofRows
private theorem box17503_9_gram217_run16_eq : (box17503_9_gram217_run8.bind (run row17503Orientation.signs 8 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041)) = box17503_9_gram217_run16 := by decide +kernel

private def box17503_9_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram217_run16.bind (run row17503Orientation.signs 8 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a03210))).map Grid.toRows)
private def box17503_9_gram217_run24 : Option (Grid 11) := box17503_9_gram217_run24Rows.map Grid.ofRows
private theorem box17503_9_gram217_run24_eq : (box17503_9_gram217_run16.bind (run row17503Orientation.signs 8 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a03210)) = box17503_9_gram217_run24 := by decide +kernel

private def box17503_9_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram217_run24.bind (run row17503Orientation.signs 7 0x321021a9329892a6928682a5a285))).map Grid.toRows)
private def box17503_9_gram217_run32 : Option (Grid 11) := box17503_9_gram217_run32Rows.map Grid.ofRows
private theorem box17503_9_gram217_run32_eq : (box17503_9_gram217_run24.bind (run row17503Orientation.signs 7 0x321021a9329892a6928682a5a285)) = box17503_9_gram217_run32 := by decide +kernel

private theorem box17503_9_gram217_run : box17503_9_gram216_left.bind (run row17503Orientation.signs 39 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041403121a061a997a14381a671a0414031718387a184a140a193814381a0818031) = box17503_9_gram217_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041403121a061a997a14381a671a0414031718387a184a140a193814381a0818031 box17503_9_gram217_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041403121a061a997a14381a671a0414031 box17503_9_gram217_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041 box17503_9_gram217_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a03210 box17503_9_gram217_run24_eq (box17503_9_gram217_run32_eq))))

def box17503_9_gram217 : Tree 11 := .close 39 0x321021a9329892a6928682a5a2858243a6718671a271726142a021a0321061a9a2967296429664a192a1a671a041403121a061a997a14381a671a0414031718387a184a140a193814381a0818031
private theorem box17503_9_gram217_checked : box17503_9_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram216_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram217_run (by decide +kernel)

private def box17503_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram216_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_9_gram218_run0 : Option (Grid 11) := box17503_9_gram218_run0Rows.map Grid.ofRows
private theorem box17503_9_gram218_run0_eq : (box17503_9_gram216_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_9_gram218_run0 := by decide +kernel

private theorem box17503_9_gram218_run : box17503_9_gram216_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_9_gram218_run0 :=
  box17503_9_gram218_run0_eq

def box17503_9_gram218 : Tree 11 := .close 1 0xa081
private theorem box17503_9_gram218_checked : box17503_9_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram216_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram218_run (by decide +kernel)

def box17503_9_gram216 : Tree 11 := .split 8 0x619484a964a961a9a69797a1a94191a8 1 8 (173136750895167) box17503_9_gram217 box17503_9_gram218
private theorem box17503_9_gram216_checked : box17503_9_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram215_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram216_run box17503_9_gram216_left_eq box17503_9_gram216_right_eq box17503_9_gram217_checked box17503_9_gram218_checked

private def box17503_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram215_right.bind (run row17503Orientation.signs 3 0xa28591a882a5))).map Grid.toRows)
private def box17503_9_gram219_run0 : Option (Grid 11) := box17503_9_gram219_run0Rows.map Grid.ofRows
private theorem box17503_9_gram219_run0_eq : (box17503_9_gram215_right.bind (run row17503Orientation.signs 3 0xa28591a882a5)) = box17503_9_gram219_run0 := by decide +kernel

private theorem box17503_9_gram219_run : box17503_9_gram215_right.bind (run row17503Orientation.signs 3 0xa28591a882a5) = box17503_9_gram219_run0 :=
  box17503_9_gram219_run0_eq

private def box17503_9_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram219_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram219_left : Option (Grid 11) := box17503_9_gram219_leftRows.map Grid.ofRows
private theorem box17503_9_gram219_left_eq : splitChild? row17503Orientation.signs box17503_9_gram219_run0 0 0 1 8 (174126806918569) false = box17503_9_gram219_left := by decide +kernel

private def box17503_9_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram219_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram219_right : Option (Grid 11) := box17503_9_gram219_rightRows.map Grid.ofRows
private theorem box17503_9_gram219_right_eq : splitChild? row17503Orientation.signs box17503_9_gram219_run0 0 0 1 8 (174126806918569) true = box17503_9_gram219_right := by decide +kernel

private def box17503_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram219_left.bind (run row17503Orientation.signs 6 0x4381908384a19381a0818031))).map Grid.toRows)
private def box17503_9_gram220_run0 : Option (Grid 11) := box17503_9_gram220_run0Rows.map Grid.ofRows
private theorem box17503_9_gram220_run0_eq : (box17503_9_gram219_left.bind (run row17503Orientation.signs 6 0x4381908384a19381a0818031)) = box17503_9_gram220_run0 := by decide +kernel

private theorem box17503_9_gram220_run : box17503_9_gram219_left.bind (run row17503Orientation.signs 6 0x4381908384a19381a0818031) = box17503_9_gram220_run0 :=
  box17503_9_gram220_run0_eq

private def box17503_9_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram220_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram220_left : Option (Grid 11) := box17503_9_gram220_leftRows.map Grid.ofRows
private theorem box17503_9_gram220_left_eq : splitChild? row17503Orientation.signs box17503_9_gram220_run0 0 0 1 10 (85348871611685) false = box17503_9_gram220_left := by decide +kernel

private def box17503_9_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram220_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram220_right : Option (Grid 11) := box17503_9_gram220_rightRows.map Grid.ofRows
private theorem box17503_9_gram220_right_eq : splitChild? row17503Orientation.signs box17503_9_gram220_run0 0 0 1 10 (85348871611685) true = box17503_9_gram220_right := by decide +kernel

private def box17503_9_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram220_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_9_gram221_run0 : Option (Grid 11) := box17503_9_gram221_run0Rows.map Grid.ofRows
private theorem box17503_9_gram221_run0_eq : (box17503_9_gram220_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_9_gram221_run0 := by decide +kernel

private theorem box17503_9_gram221_run : box17503_9_gram220_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_9_gram221_run0 :=
  box17503_9_gram221_run0_eq

private def box17503_9_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram221_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram221_left : Option (Grid 11) := box17503_9_gram221_leftRows.map Grid.ofRows
private theorem box17503_9_gram221_left_eq : splitChild? row17503Orientation.signs box17503_9_gram221_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram221_left := by decide +kernel

private def box17503_9_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram221_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram221_right : Option (Grid 11) := box17503_9_gram221_rightRows.map Grid.ofRows
private theorem box17503_9_gram221_right_eq : splitChild? row17503Orientation.signs box17503_9_gram221_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram221_right := by decide +kernel

private def box17503_9_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram221_left.bind (run row17503Orientation.signs 8 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7729697a174a192a193814381a94142a021a091a87483718387a184a140a1a081))).map Grid.toRows)
private def box17503_9_gram222_run0 : Option (Grid 11) := box17503_9_gram222_run0Rows.map Grid.ofRows
private theorem box17503_9_gram222_run0_eq : (box17503_9_gram221_left.bind (run row17503Orientation.signs 8 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7729697a174a192a193814381a94142a021a091a87483718387a184a140a1a081)) = box17503_9_gram222_run0 := by decide +kernel

private def box17503_9_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram222_run0.bind (run row17503Orientation.signs 8 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7729697a174a192a193814381a94142a0))).map Grid.toRows)
private def box17503_9_gram222_run8 : Option (Grid 11) := box17503_9_gram222_run8Rows.map Grid.ofRows
private theorem box17503_9_gram222_run8_eq : (box17503_9_gram222_run0.bind (run row17503Orientation.signs 8 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7729697a174a192a193814381a94142a0)) = box17503_9_gram222_run8 := by decide +kernel

private def box17503_9_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram222_run8.bind (run row17503Orientation.signs 8 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7))).map Grid.toRows)
private def box17503_9_gram222_run16 : Option (Grid 11) := box17503_9_gram222_run16Rows.map Grid.ofRows
private theorem box17503_9_gram222_run16_eq : (box17503_9_gram222_run8.bind (run row17503Orientation.signs 8 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7)) = box17503_9_gram222_run16 := by decide +kernel

private def box17503_9_gram222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram222_run16.bind (run row17503Orientation.signs 8 0x4296928682a5a285924382438692864292a1a271a241823142802180))).map Grid.toRows)
private def box17503_9_gram222_run24 : Option (Grid 11) := box17503_9_gram222_run24Rows.map Grid.ofRows
private theorem box17503_9_gram222_run24_eq : (box17503_9_gram222_run16.bind (run row17503Orientation.signs 8 0x4296928682a5a285924382438692864292a1a271a241823142802180)) = box17503_9_gram222_run24 := by decide +kernel

private def box17503_9_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram222_run24.bind (run row17503Orientation.signs 6 0x4296928682a5a28592438243))).map Grid.toRows)
private def box17503_9_gram222_run32 : Option (Grid 11) := box17503_9_gram222_run32Rows.map Grid.ofRows
private theorem box17503_9_gram222_run32_eq : (box17503_9_gram222_run24.bind (run row17503Orientation.signs 6 0x4296928682a5a28592438243)) = box17503_9_gram222_run32 := by decide +kernel

private theorem box17503_9_gram222_run : box17503_9_gram221_left.bind (run row17503Orientation.signs 38 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7729697a174a192a193814381a94142a021a091a87483718387a184a140a1a081) = box17503_9_gram222_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7729697a174a192a193814381a94142a021a091a87483718387a184a140a1a081 box17503_9_gram222_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7729697a174a192a193814381a94142a0 box17503_9_gram222_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7 box17503_9_gram222_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4296928682a5a285924382438692864292a1a271a241823142802180 box17503_9_gram222_run24_eq (box17503_9_gram222_run32_eq))))

def box17503_9_gram222 : Tree 11 := .close 38 0x4296928682a5a285924382438692864292a1a271a2418231428021809276427682a572a1a2714031321064a7729697a174a192a193814381a94142a021a091a87483718387a184a140a1a081
private theorem box17503_9_gram222_checked : box17503_9_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram221_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram222_run (by decide +kernel)

private def box17503_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram221_right.bind (run row17503Orientation.signs 2 0x90a1a941))).map Grid.toRows)
private def box17503_9_gram223_run0 : Option (Grid 11) := box17503_9_gram223_run0Rows.map Grid.ofRows
private theorem box17503_9_gram223_run0_eq : (box17503_9_gram221_right.bind (run row17503Orientation.signs 2 0x90a1a941)) = box17503_9_gram223_run0 := by decide +kernel

private theorem box17503_9_gram223_run : box17503_9_gram221_right.bind (run row17503Orientation.signs 2 0x90a1a941) = box17503_9_gram223_run0 :=
  box17503_9_gram223_run0_eq

private def box17503_9_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram223_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram223_left : Option (Grid 11) := box17503_9_gram223_leftRows.map Grid.ofRows
private theorem box17503_9_gram223_left_eq : splitChild? row17503Orientation.signs box17503_9_gram223_run0 0 0 1 8 (161932018082701) false = box17503_9_gram223_left := by decide +kernel

private def box17503_9_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram223_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram223_right : Option (Grid 11) := box17503_9_gram223_rightRows.map Grid.ofRows
private theorem box17503_9_gram223_right_eq : splitChild? row17503Orientation.signs box17503_9_gram223_run0 0 0 1 8 (161932018082701) true = box17503_9_gram223_right := by decide +kernel

private def box17503_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram223_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182312180321051a882a597a1a25182a021a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_9_gram224_run0 : Option (Grid 11) := box17503_9_gram224_run0Rows.map Grid.ofRows
private theorem box17503_9_gram224_run0_eq : (box17503_9_gram223_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182312180321051a882a597a1a25182a021a0a980512051a850a8a08190818031)) = box17503_9_gram224_run0 := by decide +kernel

private def box17503_9_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram224_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182312180321051a882a597a1a25182a0))).map Grid.toRows)
private def box17503_9_gram224_run8 : Option (Grid 11) := box17503_9_gram224_run8Rows.map Grid.ofRows
private theorem box17503_9_gram224_run8_eq : (box17503_9_gram224_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182312180321051a882a597a1a25182a0)) = box17503_9_gram224_run8 := by decide +kernel

private def box17503_9_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram224_run8.bind (run row17503Orientation.signs 7 0x21a772969276a28592a172a1a251))).map Grid.toRows)
private def box17503_9_gram224_run16 : Option (Grid 11) := box17503_9_gram224_run16Rows.map Grid.ofRows
private theorem box17503_9_gram224_run16_eq : (box17503_9_gram224_run8.bind (run row17503Orientation.signs 7 0x21a772969276a28592a172a1a251)) = box17503_9_gram224_run16 := by decide +kernel

private theorem box17503_9_gram224_run : box17503_9_gram223_left.bind (run row17503Orientation.signs 23 0x21a772969276a28592a172a1a25182312180321051a882a597a1a25182a021a0a980512051a850a8a08190818031) = box17503_9_gram224_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a772969276a28592a172a1a25182312180321051a882a597a1a25182a021a0a980512051a850a8a08190818031 box17503_9_gram224_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a772969276a28592a172a1a25182312180321051a882a597a1a25182a0 box17503_9_gram224_run8_eq (box17503_9_gram224_run16_eq))

def box17503_9_gram224 : Tree 11 := .close 23 0x21a772969276a28592a172a1a25182312180321051a882a597a1a25182a021a0a980512051a850a8a08190818031
private theorem box17503_9_gram224_checked : box17503_9_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram223_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram224_run (by decide +kernel)

private def box17503_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram223_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941a041403121a0512053a891a851a850a8718387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_9_gram225_run0 : Option (Grid 11) := box17503_9_gram225_run0Rows.map Grid.ofRows
private theorem box17503_9_gram225_run0_eq : (box17503_9_gram223_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941a041403121a0512053a891a851a850a8718387a184a1a3814381a08184318031)) = box17503_9_gram225_run0 := by decide +kernel

private def box17503_9_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram225_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941a041403121a0512053a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram225_run8 : Option (Grid 11) := box17503_9_gram225_run8Rows.map Grid.ofRows
private theorem box17503_9_gram225_run8_eq : (box17503_9_gram225_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941a041403121a0512053a891a851a850a8)) = box17503_9_gram225_run8 := by decide +kernel

private def box17503_9_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram225_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941))).map Grid.toRows)
private def box17503_9_gram225_run16 : Option (Grid 11) := box17503_9_gram225_run16Rows.map Grid.ofRows
private theorem box17503_9_gram225_run16_eq : (box17503_9_gram225_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941)) = box17503_9_gram225_run16 := by decide +kernel

private def box17503_9_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram225_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210))).map Grid.toRows)
private def box17503_9_gram225_run24 : Option (Grid 11) := box17503_9_gram225_run24Rows.map Grid.ofRows
private theorem box17503_9_gram225_run24_eq : (box17503_9_gram225_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210)) = box17503_9_gram225_run24 := by decide +kernel

private def box17503_9_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram225_run24.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_9_gram225_run32 : Option (Grid 11) := box17503_9_gram225_run32Rows.map Grid.ofRows
private theorem box17503_9_gram225_run32_eq : (box17503_9_gram225_run24.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_9_gram225_run32 := by decide +kernel

private theorem box17503_9_gram225_run : box17503_9_gram223_right.bind (run row17503Orientation.signs 35 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941a041403121a0512053a891a851a850a8718387a184a1a3814381a08184318031) = box17503_9_gram225_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941a041403121a0512053a891a851a850a8718387a184a1a3814381a08184318031 box17503_9_gram225_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941a041403121a0512053a891a851a850a8 box17503_9_gram225_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941 box17503_9_gram225_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285824392a142a1a271a25142a021a03210 box17503_9_gram225_run24_eq (box17503_9_gram225_run32_eq))))

def box17503_9_gram225 : Tree 11 := .close 35 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a19381a941a041403121a0512053a891a851a850a8718387a184a1a3814381a08184318031
private theorem box17503_9_gram225_checked : box17503_9_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram223_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram225_run (by decide +kernel)

def box17503_9_gram223 : Tree 11 := .split 2 0x90a1a941 1 8 (161932018082701) box17503_9_gram224 box17503_9_gram225
private theorem box17503_9_gram223_checked : box17503_9_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram221_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram223_run box17503_9_gram223_left_eq box17503_9_gram223_right_eq box17503_9_gram224_checked box17503_9_gram225_checked

def box17503_9_gram221 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-160793880264100) box17503_9_gram222 box17503_9_gram223
private theorem box17503_9_gram221_checked : box17503_9_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram220_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram221_run box17503_9_gram221_left_eq box17503_9_gram221_right_eq box17503_9_gram222_checked box17503_9_gram223_checked

private def box17503_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram220_right.bind (run row17503Orientation.signs 8 0xa04140314381a94191a891a451a4748387a184a1))).map Grid.toRows)
private def box17503_9_gram226_run0 : Option (Grid 11) := box17503_9_gram226_run0Rows.map Grid.ofRows
private theorem box17503_9_gram226_run0_eq : (box17503_9_gram220_right.bind (run row17503Orientation.signs 8 0xa04140314381a94191a891a451a4748387a184a1)) = box17503_9_gram226_run0 := by decide +kernel

private def box17503_9_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram226_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_9_gram226_run8 : Option (Grid 11) := box17503_9_gram226_run8Rows.map Grid.ofRows
private theorem box17503_9_gram226_run8_eq : (box17503_9_gram226_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_9_gram226_run8 := by decide +kernel

private theorem box17503_9_gram226_run : box17503_9_gram220_right.bind (run row17503Orientation.signs 10 0xa04140314381a94191a891a451a4748387a184a1) = box17503_9_gram226_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa04140314381a94191a891a451a4748387a184a1 box17503_9_gram226_run0_eq (box17503_9_gram226_run8_eq)

private def box17503_9_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram226_run8 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram226_left : Option (Grid 11) := box17503_9_gram226_leftRows.map Grid.ofRows
private theorem box17503_9_gram226_left_eq : splitChild? row17503Orientation.signs box17503_9_gram226_run8 0 0 8 10 (-160793880264100) false = box17503_9_gram226_left := by decide +kernel

private def box17503_9_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram226_run8 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram226_right : Option (Grid 11) := box17503_9_gram226_rightRows.map Grid.ofRows
private theorem box17503_9_gram226_right_eq : splitChild? row17503Orientation.signs box17503_9_gram226_run8 0 0 8 10 (-160793880264100) true = box17503_9_gram226_right := by decide +kernel

private def box17503_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram226_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a5a38572a1a271321064a9729697a174a192a1a94142a021a091a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram227_run0 : Option (Grid 11) := box17503_9_gram227_run0Rows.map Grid.ofRows
private theorem box17503_9_gram227_run0_eq : (box17503_9_gram226_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a5a38572a1a271321064a9729697a174a192a1a94142a021a091a8718387a184a140a1a381a081)) = box17503_9_gram227_run0 := by decide +kernel

private def box17503_9_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram227_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a5a38572a1a271321064a9729697a174a192a1a94142a0))).map Grid.toRows)
private def box17503_9_gram227_run8 : Option (Grid 11) := box17503_9_gram227_run8Rows.map Grid.ofRows
private theorem box17503_9_gram227_run8_eq : (box17503_9_gram227_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a5a38572a1a271321064a9729697a174a192a1a94142a0)) = box17503_9_gram227_run8 := by decide +kernel

private def box17503_9_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram227_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a5a38572a1a271))).map Grid.toRows)
private def box17503_9_gram227_run16 : Option (Grid 11) := box17503_9_gram227_run16Rows.map Grid.ofRows
private theorem box17503_9_gram227_run16_eq : (box17503_9_gram227_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a5a38572a1a271)) = box17503_9_gram227_run16 := by decide +kernel

private def box17503_9_gram227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram227_run16.bind (run row17503Orientation.signs 5 0x21a77296a285824392a1))).map Grid.toRows)
private def box17503_9_gram227_run24 : Option (Grid 11) := box17503_9_gram227_run24Rows.map Grid.ofRows
private theorem box17503_9_gram227_run24_eq : (box17503_9_gram227_run16.bind (run row17503Orientation.signs 5 0x21a77296a285824392a1)) = box17503_9_gram227_run24 := by decide +kernel

private theorem box17503_9_gram227_run : box17503_9_gram226_left.bind (run row17503Orientation.signs 29 0x21a77296a285824392a14280213032a8427682a5a38572a1a271321064a9729697a174a192a1a94142a021a091a8718387a184a140a1a381a081) = box17503_9_gram227_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a77296a285824392a14280213032a8427682a5a38572a1a271321064a9729697a174a192a1a94142a021a091a8718387a184a140a1a381a081 box17503_9_gram227_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a285824392a14280213032a8427682a5a38572a1a271321064a9729697a174a192a1a94142a0 box17503_9_gram227_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a285824392a14280213032a8427682a5a38572a1a271 box17503_9_gram227_run16_eq (box17503_9_gram227_run24_eq)))

def box17503_9_gram227 : Tree 11 := .close 29 0x21a77296a285824392a14280213032a8427682a5a38572a1a271321064a9729697a174a192a1a94142a021a091a8718387a184a140a1a381a081
private theorem box17503_9_gram227_checked : box17503_9_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram226_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram227_run (by decide +kernel)

private theorem box17503_9_gram228_run : box17503_9_gram226_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram226_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram226_right

private def box17503_9_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram226_right 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram228_left : Option (Grid 11) := box17503_9_gram228_leftRows.map Grid.ofRows
private theorem box17503_9_gram228_left_eq : splitChild? row17503Orientation.signs box17503_9_gram226_right 0 0 1 8 (161932018082701) false = box17503_9_gram228_left := by decide +kernel

private def box17503_9_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram226_right 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram228_right : Option (Grid 11) := box17503_9_gram228_rightRows.map Grid.ofRows
private theorem box17503_9_gram228_right_eq : splitChild? row17503Orientation.signs box17503_9_gram226_right 0 0 1 8 (161932018082701) true = box17503_9_gram228_right := by decide +kernel

private def box17503_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram228_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a041403121a053a897a14381a341a041403151a8718387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram229_run0 : Option (Grid 11) := box17503_9_gram229_run0Rows.map Grid.ofRows
private theorem box17503_9_gram229_run0_eq : (box17503_9_gram228_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a041403121a053a897a14381a341a041403151a8718387a184a1a38193814381a0818031)) = box17503_9_gram229_run0 := by decide +kernel

private def box17503_9_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram229_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a041403121a053a897a14381a341a041403151a8))).map Grid.toRows)
private def box17503_9_gram229_run8 : Option (Grid 11) := box17503_9_gram229_run8Rows.map Grid.ofRows
private theorem box17503_9_gram229_run8_eq : (box17503_9_gram229_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a041403121a053a897a14381a341a041403151a8)) = box17503_9_gram229_run8 := by decide +kernel

private def box17503_9_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram229_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a0414031))).map Grid.toRows)
private def box17503_9_gram229_run16 : Option (Grid 11) := box17503_9_gram229_run16Rows.map Grid.ofRows
private theorem box17503_9_gram229_run16_eq : (box17503_9_gram229_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a0414031)) = box17503_9_gram229_run16 := by decide +kernel

private def box17503_9_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram229_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a271))).map Grid.toRows)
private def box17503_9_gram229_run24 : Option (Grid 11) := box17503_9_gram229_run24Rows.map Grid.ofRows
private theorem box17503_9_gram229_run24_eq : (box17503_9_gram229_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a271)) = box17503_9_gram229_run24 := by decide +kernel

private def box17503_9_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram229_run24.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a25172518231))).map Grid.toRows)
private def box17503_9_gram229_run32 : Option (Grid 11) := box17503_9_gram229_run32Rows.map Grid.ofRows
private theorem box17503_9_gram229_run32_eq : (box17503_9_gram229_run24.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a25172518231)) = box17503_9_gram229_run32 := by decide +kernel

private def box17503_9_gram229_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram229_run32.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_9_gram229_run40 : Option (Grid 11) := box17503_9_gram229_run40Rows.map Grid.ofRows
private theorem box17503_9_gram229_run40_eq : (box17503_9_gram229_run32.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_9_gram229_run40 := by decide +kernel

private theorem box17503_9_gram229_run : box17503_9_gram228_left.bind (run row17503Orientation.signs 41 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a041403121a053a897a14381a341a041403151a8718387a184a1a38193814381a0818031) = box17503_9_gram229_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a041403121a053a897a14381a341a041403151a8718387a184a1a38193814381a0818031 box17503_9_gram229_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a041403121a053a897a14381a341a041403151a8 box17503_9_gram229_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a0414031 box17503_9_gram229_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a271 box17503_9_gram229_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28592a1a271a25172518231 box17503_9_gram229_run32_eq (box17503_9_gram229_run40_eq)))))

def box17503_9_gram229 : Tree 11 := .close 41 0x21a772969276a28592a1a271a2517251823121803210519882a5954375a154a1a27121a051987296954354a192a1a041403121a053a897a14381a341a041403151a8718387a184a1a38193814381a0818031
private theorem box17503_9_gram229_checked : box17503_9_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram228_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram229_run (by decide +kernel)

private def box17503_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram228_right.bind (run row17503Orientation.signs 8 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a941403142a021a0a21053a891a851a8718387a184a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_9_gram230_run0 : Option (Grid 11) := box17503_9_gram230_run0Rows.map Grid.ofRows
private theorem box17503_9_gram230_run0_eq : (box17503_9_gram228_right.bind (run row17503Orientation.signs 8 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a941403142a021a0a21053a891a851a8718387a184a140a1a38193814381a08184318031)) = box17503_9_gram230_run0 := by decide +kernel

private def box17503_9_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram230_run0.bind (run row17503Orientation.signs 8 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a941403142a021a0a21053a891a851a8718387a1))).map Grid.toRows)
private def box17503_9_gram230_run8 : Option (Grid 11) := box17503_9_gram230_run8Rows.map Grid.ofRows
private theorem box17503_9_gram230_run8_eq : (box17503_9_gram230_run0.bind (run row17503Orientation.signs 8 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a941403142a021a0a21053a891a851a8718387a1)) = box17503_9_gram230_run8 := by decide +kernel

private def box17503_9_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram230_run8.bind (run row17503Orientation.signs 8 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a9414031))).map Grid.toRows)
private def box17503_9_gram230_run16 : Option (Grid 11) := box17503_9_gram230_run16Rows.map Grid.ofRows
private theorem box17503_9_gram230_run16_eq : (box17503_9_gram230_run8.bind (run row17503Orientation.signs 8 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a9414031)) = box17503_9_gram230_run16 := by decide +kernel

private def box17503_9_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram230_run16.bind (run row17503Orientation.signs 8 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5))).map Grid.toRows)
private def box17503_9_gram230_run24 : Option (Grid 11) := box17503_9_gram230_run24Rows.map Grid.ofRows
private theorem box17503_9_gram230_run24_eq : (box17503_9_gram230_run16.bind (run row17503Orientation.signs 8 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5)) = box17503_9_gram230_run24 := by decide +kernel

private def box17503_9_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram230_run24.bind (run row17503Orientation.signs 7 0x427672a5a285824375a142a1a271))).map Grid.toRows)
private def box17503_9_gram230_run32 : Option (Grid 11) := box17503_9_gram230_run32Rows.map Grid.ofRows
private theorem box17503_9_gram230_run32_eq : (box17503_9_gram230_run24.bind (run row17503Orientation.signs 7 0x427672a5a285824375a142a1a271)) = box17503_9_gram230_run32 := by decide +kernel

private theorem box17503_9_gram230_run : box17503_9_gram228_right.bind (run row17503Orientation.signs 39 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a941403142a021a0a21053a891a851a8718387a184a140a1a38193814381a08184318031) = box17503_9_gram230_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a941403142a021a0a21053a891a851a8718387a184a140a1a38193814381a08184318031 box17503_9_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a941403142a021a0a21053a891a851a8718387a1 box17503_9_gram230_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a9414031 box17503_9_gram230_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5 box17503_9_gram230_run24_eq (box17503_9_gram230_run32_eq))))

def box17503_9_gram230 : Tree 11 := .close 39 0x427672a5a285824375a142a1a271752142802180321064a95198729682a5954397a174a154a192a14381a941403142a021a0a21053a891a851a8718387a184a140a1a38193814381a08184318031
private theorem box17503_9_gram230_checked : box17503_9_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram228_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram230_run (by decide +kernel)

def box17503_9_gram228 : Tree 11 := .split 0 0x0 1 8 (161932018082701) box17503_9_gram229 box17503_9_gram230
private theorem box17503_9_gram228_checked : box17503_9_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram226_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram228_run box17503_9_gram228_left_eq box17503_9_gram228_right_eq box17503_9_gram229_checked box17503_9_gram230_checked

def box17503_9_gram226 : Tree 11 := .split 10 0xa04140314381a94191a891a451a4748387a184a1 8 10 (-160793880264100) box17503_9_gram227 box17503_9_gram228
private theorem box17503_9_gram226_checked : box17503_9_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram220_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram226_run box17503_9_gram226_left_eq box17503_9_gram226_right_eq box17503_9_gram227_checked box17503_9_gram228_checked

def box17503_9_gram220 : Tree 11 := .split 6 0x4381908384a19381a0818031 1 10 (85348871611685) box17503_9_gram221 box17503_9_gram226
private theorem box17503_9_gram220_checked : box17503_9_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram219_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram220_run box17503_9_gram220_left_eq box17503_9_gram220_right_eq box17503_9_gram221_checked box17503_9_gram226_checked

private def box17503_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram219_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a140a1a08184318031))).map Grid.toRows)
private def box17503_9_gram231_run0 : Option (Grid 11) := box17503_9_gram231_run0Rows.map Grid.ofRows
private theorem box17503_9_gram231_run0_eq : (box17503_9_gram219_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a140a1a08184318031)) = box17503_9_gram231_run0 := by decide +kernel

private def box17503_9_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram231_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram231_run8 : Option (Grid 11) := box17503_9_gram231_run8Rows.map Grid.ofRows
private theorem box17503_9_gram231_run8_eq : (box17503_9_gram231_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram231_run8 := by decide +kernel

private theorem box17503_9_gram231_run : box17503_9_gram219_right.bind (run row17503Orientation.signs 9 0xa0414031438191a884a140a1a08184318031) = box17503_9_gram231_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031438191a884a140a1a08184318031 box17503_9_gram231_run0_eq (box17503_9_gram231_run8_eq)

private def box17503_9_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram231_run8 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram231_left : Option (Grid 11) := box17503_9_gram231_leftRows.map Grid.ofRows
private theorem box17503_9_gram231_left_eq : splitChild? row17503Orientation.signs box17503_9_gram231_run8 0 0 1 10 (85348871611685) false = box17503_9_gram231_left := by decide +kernel

private def box17503_9_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram231_run8 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram231_right : Option (Grid 11) := box17503_9_gram231_rightRows.map Grid.ofRows
private theorem box17503_9_gram231_right_eq : splitChild? row17503Orientation.signs box17503_9_gram231_run8 0 0 1 10 (85348871611685) true = box17503_9_gram231_right := by decide +kernel

private def box17503_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram231_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27121a042803210729682a597a184a192a140a1a941a04142a021a0a210))).map Grid.toRows)
private def box17503_9_gram232_run0 : Option (Grid 11) := box17503_9_gram232_run0Rows.map Grid.ofRows
private theorem box17503_9_gram232_run0_eq : (box17503_9_gram231_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27121a042803210729682a597a184a192a140a1a941a04142a021a0a210)) = box17503_9_gram232_run0 := by decide +kernel

private def box17503_9_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram232_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27121a042803210729682a597a1))).map Grid.toRows)
private def box17503_9_gram232_run8 : Option (Grid 11) := box17503_9_gram232_run8Rows.map Grid.ofRows
private theorem box17503_9_gram232_run8_eq : (box17503_9_gram232_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a14381a27121a042803210729682a597a1)) = box17503_9_gram232_run8 := by decide +kernel

private def box17503_9_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram232_run8.bind (run row17503Orientation.signs 6 0x21a77296a285824392a142a1))).map Grid.toRows)
private def box17503_9_gram232_run16 : Option (Grid 11) := box17503_9_gram232_run16Rows.map Grid.ofRows
private theorem box17503_9_gram232_run16_eq : (box17503_9_gram232_run8.bind (run row17503Orientation.signs 6 0x21a77296a285824392a142a1)) = box17503_9_gram232_run16 := by decide +kernel

private theorem box17503_9_gram232_run : box17503_9_gram231_left.bind (run row17503Orientation.signs 22 0x21a77296a285824392a142a14381a27121a042803210729682a597a184a192a140a1a941a04142a021a0a210) = box17503_9_gram232_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a77296a285824392a142a14381a27121a042803210729682a597a184a192a140a1a941a04142a021a0a210 box17503_9_gram232_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a285824392a142a14381a27121a042803210729682a597a1 box17503_9_gram232_run8_eq (box17503_9_gram232_run16_eq))

def box17503_9_gram232 : Tree 11 := .close 22 0x21a77296a285824392a142a14381a27121a042803210729682a597a184a192a140a1a941a04142a021a0a210
private theorem box17503_9_gram232_checked : box17503_9_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram231_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram232_run (by decide +kernel)

private def box17503_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram231_right.bind (run row17503Orientation.signs 8 0x21a77296928682a5a28571838243814397a184a192a142a14381a94142a021a0a2104210321091a4a0847183814387a184a140a1a08121a0))).map Grid.toRows)
private def box17503_9_gram233_run0 : Option (Grid 11) := box17503_9_gram233_run0Rows.map Grid.ofRows
private theorem box17503_9_gram233_run0_eq : (box17503_9_gram231_right.bind (run row17503Orientation.signs 8 0x21a77296928682a5a28571838243814397a184a192a142a14381a94142a021a0a2104210321091a4a0847183814387a184a140a1a08121a0)) = box17503_9_gram233_run0 := by decide +kernel

private def box17503_9_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram233_run0.bind (run row17503Orientation.signs 8 0x21a77296928682a5a28571838243814397a184a192a142a14381a94142a021a0a2104210321091a4))).map Grid.toRows)
private def box17503_9_gram233_run8 : Option (Grid 11) := box17503_9_gram233_run8Rows.map Grid.ofRows
private theorem box17503_9_gram233_run8_eq : (box17503_9_gram233_run0.bind (run row17503Orientation.signs 8 0x21a77296928682a5a28571838243814397a184a192a142a14381a94142a021a0a2104210321091a4)) = box17503_9_gram233_run8 := by decide +kernel

private def box17503_9_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram233_run8.bind (run row17503Orientation.signs 8 0x21a77296928682a5a28571838243814397a184a192a142a1))).map Grid.toRows)
private def box17503_9_gram233_run16 : Option (Grid 11) := box17503_9_gram233_run16Rows.map Grid.ofRows
private theorem box17503_9_gram233_run16_eq : (box17503_9_gram233_run8.bind (run row17503Orientation.signs 8 0x21a77296928682a5a28571838243814397a184a192a142a1)) = box17503_9_gram233_run16 := by decide +kernel

private def box17503_9_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram233_run16.bind (run row17503Orientation.signs 4 0x21a77296928682a5))).map Grid.toRows)
private def box17503_9_gram233_run24 : Option (Grid 11) := box17503_9_gram233_run24Rows.map Grid.ofRows
private theorem box17503_9_gram233_run24_eq : (box17503_9_gram233_run16.bind (run row17503Orientation.signs 4 0x21a77296928682a5)) = box17503_9_gram233_run24 := by decide +kernel

private theorem box17503_9_gram233_run : box17503_9_gram231_right.bind (run row17503Orientation.signs 28 0x21a77296928682a5a28571838243814397a184a192a142a14381a94142a021a0a2104210321091a4a0847183814387a184a140a1a08121a0) = box17503_9_gram233_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a77296928682a5a28571838243814397a184a192a142a14381a94142a021a0a2104210321091a4a0847183814387a184a140a1a08121a0 box17503_9_gram233_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296928682a5a28571838243814397a184a192a142a14381a94142a021a0a2104210321091a4 box17503_9_gram233_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296928682a5a28571838243814397a184a192a142a1 box17503_9_gram233_run16_eq (box17503_9_gram233_run24_eq)))

def box17503_9_gram233 : Tree 11 := .close 28 0x21a77296928682a5a28571838243814397a184a192a142a14381a94142a021a0a2104210321091a4a0847183814387a184a140a1a08121a0
private theorem box17503_9_gram233_checked : box17503_9_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram231_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram233_run (by decide +kernel)

def box17503_9_gram231 : Tree 11 := .split 9 0xa0414031438191a884a140a1a08184318031 1 10 (85348871611685) box17503_9_gram232 box17503_9_gram233
private theorem box17503_9_gram231_checked : box17503_9_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram219_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram231_run box17503_9_gram231_left_eq box17503_9_gram231_right_eq box17503_9_gram232_checked box17503_9_gram233_checked

def box17503_9_gram219 : Tree 11 := .split 3 0xa28591a882a5 1 8 (174126806918569) box17503_9_gram220 box17503_9_gram231
private theorem box17503_9_gram219_checked : box17503_9_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram215_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram219_run box17503_9_gram219_left_eq box17503_9_gram219_right_eq box17503_9_gram220_checked box17503_9_gram231_checked

def box17503_9_gram215 : Tree 11 := .split 0 0x0 8 10 (-173368048372835) box17503_9_gram216 box17503_9_gram219
private theorem box17503_9_gram215_checked : box17503_9_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram189_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram215_run box17503_9_gram215_left_eq box17503_9_gram215_right_eq box17503_9_gram216_checked box17503_9_gram219_checked

def box17503_9_gram189 : Tree 11 := .split 1 0x8431 1 10 (72774703502950) box17503_9_gram190 box17503_9_gram215
theorem box17503_9_gram189_checked : box17503_9_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram113_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram189_run box17503_9_gram189_left_eq box17503_9_gram189_right_eq box17503_9_gram190_checked box17503_9_gram215_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
