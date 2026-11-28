module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram170_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_3_gram196_run0 : Option (Grid 11) := box17503_3_gram196_run0Rows.map Grid.ofRows
private theorem box17503_3_gram196_run0_eq : (box17503_3_gram170_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_3_gram196_run0 := by decide +kernel

private theorem box17503_3_gram196_run : box17503_3_gram170_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_3_gram196_run0 :=
  box17503_3_gram196_run0_eq

private def box17503_3_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram196_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram196_left : Option (Grid 11) := box17503_3_gram196_leftRows.map Grid.ofRows
private theorem box17503_3_gram196_left_eq : splitChild? row17503Orientation.signs box17503_3_gram196_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram196_left := by decide +kernel

private def box17503_3_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram196_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram196_right : Option (Grid 11) := box17503_3_gram196_rightRows.map Grid.ofRows
private theorem box17503_3_gram196_right_eq : splitChild? row17503Orientation.signs box17503_3_gram196_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram196_right := by decide +kernel

private def box17503_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram196_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_3_gram197_run0 : Option (Grid 11) := box17503_3_gram197_run0Rows.map Grid.ofRows
private theorem box17503_3_gram197_run0_eq : (box17503_3_gram196_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_3_gram197_run0 := by decide +kernel

private theorem box17503_3_gram197_run : box17503_3_gram196_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_3_gram197_run0 :=
  box17503_3_gram197_run0_eq

private def box17503_3_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram197_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram197_left : Option (Grid 11) := box17503_3_gram197_leftRows.map Grid.ofRows
private theorem box17503_3_gram197_left_eq : splitChild? row17503Orientation.signs box17503_3_gram197_run0 0 0 1 8 (171043600849265) false = box17503_3_gram197_left := by decide +kernel

private def box17503_3_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram197_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram197_right : Option (Grid 11) := box17503_3_gram197_rightRows.map Grid.ofRows
private theorem box17503_3_gram197_right_eq : splitChild? row17503Orientation.signs box17503_3_gram197_run0 0 0 1 8 (171043600849265) true = box17503_3_gram197_right := by decide +kernel

private def box17503_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram197_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram198_run0 : Option (Grid 11) := box17503_3_gram198_run0Rows.map Grid.ofRows
private theorem box17503_3_gram198_run0_eq : (box17503_3_gram197_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram198_run0 := by decide +kernel

private theorem box17503_3_gram198_run : box17503_3_gram197_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram198_run0 :=
  box17503_3_gram198_run0_eq

private def box17503_3_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram198_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram198_left : Option (Grid 11) := box17503_3_gram198_leftRows.map Grid.ofRows
private theorem box17503_3_gram198_left_eq : splitChild? row17503Orientation.signs box17503_3_gram198_run0 0 0 1 10 (80163107474706) false = box17503_3_gram198_left := by decide +kernel

private def box17503_3_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram198_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram198_right : Option (Grid 11) := box17503_3_gram198_rightRows.map Grid.ofRows
private theorem box17503_3_gram198_right_eq : splitChild? row17503Orientation.signs box17503_3_gram198_run0 0 0 1 10 (80163107474706) true = box17503_3_gram198_right := by decide +kernel

private def box17503_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram198_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_3_gram199_run0 : Option (Grid 11) := box17503_3_gram199_run0Rows.map Grid.ofRows
private theorem box17503_3_gram199_run0_eq : (box17503_3_gram198_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram199_run0 := by decide +kernel

private theorem box17503_3_gram199_run : box17503_3_gram198_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram199_run0 :=
  box17503_3_gram199_run0_eq

private def box17503_3_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram199_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram199_left : Option (Grid 11) := box17503_3_gram199_leftRows.map Grid.ofRows
private theorem box17503_3_gram199_left_eq : splitChild? row17503Orientation.signs box17503_3_gram199_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram199_left := by decide +kernel

private def box17503_3_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram199_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram199_right : Option (Grid 11) := box17503_3_gram199_rightRows.map Grid.ofRows
private theorem box17503_3_gram199_right_eq : splitChild? row17503Orientation.signs box17503_3_gram199_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram199_right := by decide +kernel

private def box17503_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram199_left.bind (run row17503Orientation.signs 5 0xa03153a882a5a285a381))).map Grid.toRows)
private def box17503_3_gram200_run0 : Option (Grid 11) := box17503_3_gram200_run0Rows.map Grid.ofRows
private theorem box17503_3_gram200_run0_eq : (box17503_3_gram199_left.bind (run row17503Orientation.signs 5 0xa03153a882a5a285a381)) = box17503_3_gram200_run0 := by decide +kernel

private theorem box17503_3_gram200_run : box17503_3_gram199_left.bind (run row17503Orientation.signs 5 0xa03153a882a5a285a381) = box17503_3_gram200_run0 :=
  box17503_3_gram200_run0_eq

private def box17503_3_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram200_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram200_left : Option (Grid 11) := box17503_3_gram200_leftRows.map Grid.ofRows
private theorem box17503_3_gram200_left_eq : splitChild? row17503Orientation.signs box17503_3_gram200_run0 0 0 1 8 (158596804176731) false = box17503_3_gram200_left := by decide +kernel

private def box17503_3_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram200_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram200_right : Option (Grid 11) := box17503_3_gram200_rightRows.map Grid.ofRows
private theorem box17503_3_gram200_right_eq : splitChild? row17503Orientation.signs box17503_3_gram200_run0 0 0 1 8 (158596804176731) true = box17503_3_gram200_right := by decide +kernel

private def box17503_3_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram200_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a89184518384a1a0818031))).map Grid.toRows)
private def box17503_3_gram201_run0 : Option (Grid 11) := box17503_3_gram201_run0Rows.map Grid.ofRows
private theorem box17503_3_gram201_run0_eq : (box17503_3_gram200_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a89184518384a1a0818031)) = box17503_3_gram201_run0 := by decide +kernel

private def box17503_3_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram201_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a981a251))).map Grid.toRows)
private def box17503_3_gram201_run8 : Option (Grid 11) := box17503_3_gram201_run8Rows.map Grid.ofRows
private theorem box17503_3_gram201_run8_eq : (box17503_3_gram201_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a981a251)) = box17503_3_gram201_run8 := by decide +kernel

private theorem box17503_3_gram201_run : box17503_3_gram200_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a981a251215051a850a89184518384a1a0818031) = box17503_3_gram201_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a981a251215051a850a89184518384a1a0818031 box17503_3_gram201_run0_eq (box17503_3_gram201_run8_eq)

def box17503_3_gram201 : Tree 11 := .close 14 0x927697a192a172a1a981a251215051a850a89184518384a1a0818031
private theorem box17503_3_gram201_checked : box17503_3_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram200_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram201_run (by decide +kernel)

private def box17503_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram200_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a251a94182a021a0512051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_3_gram202_run0 : Option (Grid 11) := box17503_3_gram202_run0Rows.map Grid.ofRows
private theorem box17503_3_gram202_run0_eq : (box17503_3_gram200_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a251a94182a021a0512051a850a8918484a1a0818031)) = box17503_3_gram202_run0 := by decide +kernel

private def box17503_3_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram202_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a251a94182a0))).map Grid.toRows)
private def box17503_3_gram202_run8 : Option (Grid 11) := box17503_3_gram202_run8Rows.map Grid.ofRows
private theorem box17503_3_gram202_run8_eq : (box17503_3_gram202_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a251a94182a0)) = box17503_3_gram202_run8 := by decide +kernel

private def box17503_3_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram202_run8.bind (run row17503Orientation.signs 3 0x219821a77296))).map Grid.toRows)
private def box17503_3_gram202_run16 : Option (Grid 11) := box17503_3_gram202_run16Rows.map Grid.ofRows
private theorem box17503_3_gram202_run16_eq : (box17503_3_gram202_run8.bind (run row17503Orientation.signs 3 0x219821a77296)) = box17503_3_gram202_run16 := by decide +kernel

private theorem box17503_3_gram202_run : box17503_3_gram200_right.bind (run row17503Orientation.signs 19 0x219821a772969276a28597a192a172a1a251a94182a021a0512051a850a8918484a1a0818031) = box17503_3_gram202_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x219821a772969276a28597a192a172a1a251a94182a021a0512051a850a8918484a1a0818031 box17503_3_gram202_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x219821a772969276a28597a192a172a1a251a94182a0 box17503_3_gram202_run8_eq (box17503_3_gram202_run16_eq))

def box17503_3_gram202 : Tree 11 := .close 19 0x219821a772969276a28597a192a172a1a251a94182a021a0512051a850a8918484a1a0818031
private theorem box17503_3_gram202_checked : box17503_3_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram200_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram202_run (by decide +kernel)

def box17503_3_gram200 : Tree 11 := .split 5 0xa03153a882a5a285a381 1 8 (158596804176731) box17503_3_gram201 box17503_3_gram202
private theorem box17503_3_gram200_checked : box17503_3_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram199_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram200_run box17503_3_gram200_left_eq box17503_3_gram200_right_eq box17503_3_gram201_checked box17503_3_gram202_checked

private def box17503_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram199_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a4a97474a1a371725182a082a597a471a475a174a17481a25151a8518787a1a081a03187a384a1a381))).map Grid.toRows)
private def box17503_3_gram203_run0 : Option (Grid 11) := box17503_3_gram203_run0Rows.map Grid.ofRows
private theorem box17503_3_gram203_run0_eq : (box17503_3_gram199_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a4a97474a1a371725182a082a597a471a475a174a17481a25151a8518787a1a081a03187a384a1a381)) = box17503_3_gram203_run0 := by decide +kernel

private def box17503_3_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram203_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a4a97474a1a371725182a082a597a471a475a174a17481a251))).map Grid.toRows)
private def box17503_3_gram203_run8 : Option (Grid 11) := box17503_3_gram203_run8Rows.map Grid.ofRows
private theorem box17503_3_gram203_run8_eq : (box17503_3_gram203_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a4a97474a1a371725182a082a597a471a475a174a17481a251)) = box17503_3_gram203_run8 := by decide +kernel

private def box17503_3_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram203_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a4a97474a1a3717251))).map Grid.toRows)
private def box17503_3_gram203_run16 : Option (Grid 11) := box17503_3_gram203_run16Rows.map Grid.ofRows
private theorem box17503_3_gram203_run16_eq : (box17503_3_gram203_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a4a97474a1a3717251)) = box17503_3_gram203_run16 := by decide +kernel

private def box17503_3_gram203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram203_run16.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_3_gram203_run24 : Option (Grid 11) := box17503_3_gram203_run24Rows.map Grid.ofRows
private theorem box17503_3_gram203_run24_eq : (box17503_3_gram203_run16.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_3_gram203_run24 := by decide +kernel

private theorem box17503_3_gram203_run : box17503_3_gram199_right.bind (run row17503Orientation.signs 26 0x312021a932a89276a28597a4a97474a1a371725182a082a597a471a475a174a17481a25151a8518787a1a081a03187a384a1a381) = box17503_3_gram203_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312021a932a89276a28597a4a97474a1a371725182a082a597a471a475a174a17481a25151a8518787a1a081a03187a384a1a381 box17503_3_gram203_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a932a89276a28597a4a97474a1a371725182a082a597a471a475a174a17481a251 box17503_3_gram203_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a932a89276a28597a4a97474a1a3717251 box17503_3_gram203_run16_eq (box17503_3_gram203_run24_eq)))

def box17503_3_gram203 : Tree 11 := .close 26 0x312021a932a89276a28597a4a97474a1a371725182a082a597a471a475a174a17481a25151a8518787a1a081a03187a384a1a381
private theorem box17503_3_gram203_checked : box17503_3_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram199_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram203_run (by decide +kernel)

def box17503_3_gram199 : Tree 11 := .split 1 0xa371 8 10 (-131618257127875) box17503_3_gram200 box17503_3_gram203
private theorem box17503_3_gram199_checked : box17503_3_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram198_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram199_run box17503_3_gram199_left_eq box17503_3_gram199_right_eq box17503_3_gram200_checked box17503_3_gram203_checked

private def box17503_3_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram198_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4))).map Grid.toRows)
private def box17503_3_gram204_run0 : Option (Grid 11) := box17503_3_gram204_run0Rows.map Grid.ofRows
private theorem box17503_3_gram204_run0_eq : (box17503_3_gram198_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4)) = box17503_3_gram204_run0 := by decide +kernel

private theorem box17503_3_gram204_run : box17503_3_gram198_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4) = box17503_3_gram204_run0 :=
  box17503_3_gram204_run0_eq

private def box17503_3_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram204_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram204_left : Option (Grid 11) := box17503_3_gram204_leftRows.map Grid.ofRows
private theorem box17503_3_gram204_left_eq : splitChild? row17503Orientation.signs box17503_3_gram204_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram204_left := by decide +kernel

private def box17503_3_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram204_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram204_right : Option (Grid 11) := box17503_3_gram204_rightRows.map Grid.ofRows
private theorem box17503_3_gram204_right_eq : splitChild? row17503Orientation.signs box17503_3_gram204_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram204_right := by decide +kernel

private def box17503_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram204_left.bind (run row17503Orientation.signs 8 0xa341a0414031908393814381a94191a882a5a28584a1))).map Grid.toRows)
private def box17503_3_gram205_run0 : Option (Grid 11) := box17503_3_gram205_run0Rows.map Grid.ofRows
private theorem box17503_3_gram205_run0_eq : (box17503_3_gram204_left.bind (run row17503Orientation.signs 8 0xa341a0414031908393814381a94191a882a5a28584a1)) = box17503_3_gram205_run0 := by decide +kernel

private def box17503_3_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram205_run0.bind (run row17503Orientation.signs 3 0xa341a0414031))).map Grid.toRows)
private def box17503_3_gram205_run8 : Option (Grid 11) := box17503_3_gram205_run8Rows.map Grid.ofRows
private theorem box17503_3_gram205_run8_eq : (box17503_3_gram205_run0.bind (run row17503Orientation.signs 3 0xa341a0414031)) = box17503_3_gram205_run8 := by decide +kernel

private theorem box17503_3_gram205_run : box17503_3_gram204_left.bind (run row17503Orientation.signs 11 0xa341a0414031908393814381a94191a882a5a28584a1) = box17503_3_gram205_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa341a0414031908393814381a94191a882a5a28584a1 box17503_3_gram205_run0_eq (box17503_3_gram205_run8_eq)

private def box17503_3_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram205_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram205_left : Option (Grid 11) := box17503_3_gram205_leftRows.map Grid.ofRows
private theorem box17503_3_gram205_left_eq : splitChild? row17503Orientation.signs box17503_3_gram205_run8 0 0 1 8 (158596804176731) false = box17503_3_gram205_left := by decide +kernel

private def box17503_3_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram205_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram205_right : Option (Grid 11) := box17503_3_gram205_rightRows.map Grid.ofRows
private theorem box17503_3_gram205_right_eq : splitChild? row17503Orientation.signs box17503_3_gram205_run8 0 0 1 8 (158596804176731) true = box17503_3_gram205_right := by decide +kernel

private def box17503_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram205_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a851879184908487a387a184a190a140a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram206_run0 : Option (Grid 11) := box17503_3_gram206_run0Rows.map Grid.ofRows
private theorem box17503_3_gram206_run0_eq : (box17503_3_gram205_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a851879184908487a387a184a190a140a1a381a0818031)) = box17503_3_gram206_run0 := by decide +kernel

private def box17503_3_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram206_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8518791849084))).map Grid.toRows)
private def box17503_3_gram206_run8 : Option (Grid 11) := box17503_3_gram206_run8Rows.map Grid.ofRows
private theorem box17503_3_gram206_run8_eq : (box17503_3_gram206_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8518791849084)) = box17503_3_gram206_run8 := by decide +kernel

private def box17503_3_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram206_run8.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_3_gram206_run16 : Option (Grid 11) := box17503_3_gram206_run16Rows.map Grid.ofRows
private theorem box17503_3_gram206_run16_eq : (box17503_3_gram206_run8.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_3_gram206_run16 := by decide +kernel

private theorem box17503_3_gram206_run : box17503_3_gram205_left.bind (run row17503Orientation.signs 19 0x927697a192a172a1a25121a0a98051a851879184908487a387a184a190a140a1a381a0818031) = box17503_3_gram206_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927697a192a172a1a25121a0a98051a851879184908487a387a184a190a140a1a381a0818031 box17503_3_gram206_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0a98051a8518791849084 box17503_3_gram206_run8_eq (box17503_3_gram206_run16_eq))

def box17503_3_gram206 : Tree 11 := .close 19 0x927697a192a172a1a25121a0a98051a851879184908487a387a184a190a140a1a381a0818031
private theorem box17503_3_gram206_checked : box17503_3_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram205_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram206_run (by decide +kernel)

private def box17503_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram205_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927692a172a1a25121a051a85198954397a154a193814381a081a941a03153a891a851a8a3818031))).map Grid.toRows)
private def box17503_3_gram207_run0 : Option (Grid 11) := box17503_3_gram207_run0Rows.map Grid.ofRows
private theorem box17503_3_gram207_run0_eq : (box17503_3_gram205_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927692a172a1a25121a051a85198954397a154a193814381a081a941a03153a891a851a8a3818031)) = box17503_3_gram207_run0 := by decide +kernel

private def box17503_3_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram207_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927692a172a1a25121a051a85198954397a154a193814381))).map Grid.toRows)
private def box17503_3_gram207_run8 : Option (Grid 11) := box17503_3_gram207_run8Rows.map Grid.ofRows
private theorem box17503_3_gram207_run8_eq : (box17503_3_gram207_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927692a172a1a25121a051a85198954397a154a193814381)) = box17503_3_gram207_run8 := by decide +kernel

private def box17503_3_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram207_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927692a172a1a251))).map Grid.toRows)
private def box17503_3_gram207_run16 : Option (Grid 11) := box17503_3_gram207_run16Rows.map Grid.ofRows
private theorem box17503_3_gram207_run16_eq : (box17503_3_gram207_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927692a172a1a251)) = box17503_3_gram207_run16 := by decide +kernel

private def box17503_3_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram207_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_3_gram207_run24 : Option (Grid 11) := box17503_3_gram207_run24Rows.map Grid.ofRows
private theorem box17503_3_gram207_run24_eq : (box17503_3_gram207_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_3_gram207_run24 := by decide +kernel

private theorem box17503_3_gram207_run : box17503_3_gram205_right.bind (run row17503Orientation.signs 25 0x321021a932a821a77296927692a172a1a25121a051a85198954397a154a193814381a081a941a03153a891a851a8a3818031) = box17503_3_gram207_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321021a932a821a77296927692a172a1a25121a051a85198954397a154a193814381a081a941a03153a891a851a8a3818031 box17503_3_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a932a821a77296927692a172a1a25121a051a85198954397a154a193814381 box17503_3_gram207_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a821a77296927692a172a1a251 box17503_3_gram207_run16_eq (box17503_3_gram207_run24_eq)))

def box17503_3_gram207 : Tree 11 := .close 25 0x321021a932a821a77296927692a172a1a25121a051a85198954397a154a193814381a081a941a03153a891a851a8a3818031
private theorem box17503_3_gram207_checked : box17503_3_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram205_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram207_run (by decide +kernel)

def box17503_3_gram205 : Tree 11 := .split 11 0xa341a0414031908393814381a94191a882a5a28584a1 1 8 (158596804176731) box17503_3_gram206 box17503_3_gram207
private theorem box17503_3_gram205_checked : box17503_3_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram204_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram205_run box17503_3_gram205_left_eq box17503_3_gram205_right_eq box17503_3_gram206_checked box17503_3_gram207_checked

private def box17503_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram204_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_3_gram208_run0 : Option (Grid 11) := box17503_3_gram208_run0Rows.map Grid.ofRows
private theorem box17503_3_gram208_run0_eq : (box17503_3_gram204_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_3_gram208_run0 := by decide +kernel

private theorem box17503_3_gram208_run : box17503_3_gram204_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_3_gram208_run0 :=
  box17503_3_gram208_run0_eq

private def box17503_3_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram208_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram208_left : Option (Grid 11) := box17503_3_gram208_leftRows.map Grid.ofRows
private theorem box17503_3_gram208_left_eq : splitChild? row17503Orientation.signs box17503_3_gram208_run0 0 0 1 8 (158596804176731) false = box17503_3_gram208_left := by decide +kernel

private def box17503_3_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram208_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram208_right : Option (Grid 11) := box17503_3_gram208_rightRows.map Grid.ofRows
private theorem box17503_3_gram208_right_eq : splitChild? row17503Orientation.signs box17503_3_gram208_run0 0 0 1 8 (158596804176731) true = box17503_3_gram208_right := by decide +kernel

private def box17503_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram208_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_3_gram209_run0 : Option (Grid 11) := box17503_3_gram209_run0Rows.map Grid.ofRows
private theorem box17503_3_gram209_run0_eq : (box17503_3_gram208_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031)) = box17503_3_gram209_run0 := by decide +kernel

private def box17503_3_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram209_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981))).map Grid.toRows)
private def box17503_3_gram209_run8 : Option (Grid 11) := box17503_3_gram209_run8Rows.map Grid.ofRows
private theorem box17503_3_gram209_run8_eq : (box17503_3_gram209_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981)) = box17503_3_gram209_run8 := by decide +kernel

private theorem box17503_3_gram209_run : box17503_3_gram208_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031) = box17503_3_gram209_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a981a251215051a850a8918484a1a0818031 box17503_3_gram209_run0_eq (box17503_3_gram209_run8_eq)

def box17503_3_gram209 : Tree 11 := .close 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_3_gram209_checked : box17503_3_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram208_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram209_run (by decide +kernel)

private def box17503_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram208_right.bind (run row17503Orientation.signs 8 0x927692a172a121a0a28597a1a94182a0918484a1a0818031))).map Grid.toRows)
private def box17503_3_gram210_run0 : Option (Grid 11) := box17503_3_gram210_run0Rows.map Grid.ofRows
private theorem box17503_3_gram210_run0_eq : (box17503_3_gram208_right.bind (run row17503Orientation.signs 8 0x927692a172a121a0a28597a1a94182a0918484a1a0818031)) = box17503_3_gram210_run0 := by decide +kernel

private def box17503_3_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram210_run0.bind (run row17503Orientation.signs 4 0x927692a172a121a0))).map Grid.toRows)
private def box17503_3_gram210_run8 : Option (Grid 11) := box17503_3_gram210_run8Rows.map Grid.ofRows
private theorem box17503_3_gram210_run8_eq : (box17503_3_gram210_run0.bind (run row17503Orientation.signs 4 0x927692a172a121a0)) = box17503_3_gram210_run8 := by decide +kernel

private theorem box17503_3_gram210_run : box17503_3_gram208_right.bind (run row17503Orientation.signs 12 0x927692a172a121a0a28597a1a94182a0918484a1a0818031) = box17503_3_gram210_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927692a172a121a0a28597a1a94182a0918484a1a0818031 box17503_3_gram210_run0_eq (box17503_3_gram210_run8_eq)

def box17503_3_gram210 : Tree 11 := .close 12 0x927692a172a121a0a28597a1a94182a0918484a1a0818031
private theorem box17503_3_gram210_checked : box17503_3_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram208_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram210_run (by decide +kernel)

def box17503_3_gram208 : Tree 11 := .split 2 0xa031a381 1 8 (158596804176731) box17503_3_gram209 box17503_3_gram210
private theorem box17503_3_gram208_checked : box17503_3_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram204_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram208_run box17503_3_gram208_left_eq box17503_3_gram208_right_eq box17503_3_gram209_checked box17503_3_gram210_checked

def box17503_3_gram204 : Tree 11 := .split 4 0x75a151a891a451a4 8 10 (-131618257127875) box17503_3_gram205 box17503_3_gram208
private theorem box17503_3_gram204_checked : box17503_3_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram198_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram204_run box17503_3_gram204_left_eq box17503_3_gram204_right_eq box17503_3_gram205_checked box17503_3_gram208_checked

def box17503_3_gram198 : Tree 11 := .split 1 0x8031 1 10 (80163107474706) box17503_3_gram199 box17503_3_gram204
private theorem box17503_3_gram198_checked : box17503_3_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram197_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram198_run box17503_3_gram198_left_eq box17503_3_gram198_right_eq box17503_3_gram199_checked box17503_3_gram204_checked

private def box17503_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram197_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_3_gram211_run0 : Option (Grid 11) := box17503_3_gram211_run0Rows.map Grid.ofRows
private theorem box17503_3_gram211_run0_eq : (box17503_3_gram197_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_3_gram211_run0 := by decide +kernel

private theorem box17503_3_gram211_run : box17503_3_gram197_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_3_gram211_run0 :=
  box17503_3_gram211_run0_eq

private def box17503_3_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram211_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram211_left : Option (Grid 11) := box17503_3_gram211_leftRows.map Grid.ofRows
private theorem box17503_3_gram211_left_eq : splitChild? row17503Orientation.signs box17503_3_gram211_run0 0 0 1 10 (80163107474706) false = box17503_3_gram211_left := by decide +kernel

private def box17503_3_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram211_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram211_right : Option (Grid 11) := box17503_3_gram211_rightRows.map Grid.ofRows
private theorem box17503_3_gram211_right_eq : splitChild? row17503Orientation.signs box17503_3_gram211_run0 0 0 1 10 (80163107474706) true = box17503_3_gram211_right := by decide +kernel

private def box17503_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram211_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371))).map Grid.toRows)
private def box17503_3_gram212_run0 : Option (Grid 11) := box17503_3_gram212_run0Rows.map Grid.ofRows
private theorem box17503_3_gram212_run0_eq : (box17503_3_gram211_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371)) = box17503_3_gram212_run0 := by decide +kernel

private theorem box17503_3_gram212_run : box17503_3_gram211_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371) = box17503_3_gram212_run0 :=
  box17503_3_gram212_run0_eq

private def box17503_3_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram212_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram212_left : Option (Grid 11) := box17503_3_gram212_leftRows.map Grid.ofRows
private theorem box17503_3_gram212_left_eq : splitChild? row17503Orientation.signs box17503_3_gram212_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram212_left := by decide +kernel

private def box17503_3_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram212_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram212_right : Option (Grid 11) := box17503_3_gram212_rightRows.map Grid.ofRows
private theorem box17503_3_gram212_right_eq : splitChild? row17503Orientation.signs box17503_3_gram212_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram212_right := by decide +kernel

private def box17503_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram212_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296745397a175a154a192a14381a94121a0512053a891a851a850a8a28584a1a081))).map Grid.toRows)
private def box17503_3_gram213_run0 : Option (Grid 11) := box17503_3_gram213_run0Rows.map Grid.ofRows
private theorem box17503_3_gram213_run0_eq : (box17503_3_gram212_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296745397a175a154a192a14381a94121a0512053a891a851a850a8a28584a1a081)) = box17503_3_gram213_run0 := by decide +kernel

private def box17503_3_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram213_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296745397a175a154a192a14381a94121a0))).map Grid.toRows)
private def box17503_3_gram213_run8 : Option (Grid 11) := box17503_3_gram213_run8Rows.map Grid.ofRows
private theorem box17503_3_gram213_run8_eq : (box17503_3_gram213_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296745397a175a154a192a14381a94121a0)) = box17503_3_gram213_run8 := by decide +kernel

private def box17503_3_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram213_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296))).map Grid.toRows)
private def box17503_3_gram213_run16 : Option (Grid 11) := box17503_3_gram213_run16Rows.map Grid.ofRows
private theorem box17503_3_gram213_run16_eq : (box17503_3_gram213_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296)) = box17503_3_gram213_run16 := by decide +kernel

private def box17503_3_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram213_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a4))).map Grid.toRows)
private def box17503_3_gram213_run24 : Option (Grid 11) := box17503_3_gram213_run24Rows.map Grid.ofRows
private theorem box17503_3_gram213_run24_eq : (box17503_3_gram213_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a4)) = box17503_3_gram213_run24 := by decide +kernel

private def box17503_3_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram213_run24.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8))).map Grid.toRows)
private def box17503_3_gram213_run32 : Option (Grid 11) := box17503_3_gram213_run32Rows.map Grid.ofRows
private theorem box17503_3_gram213_run32_eq : (box17503_3_gram213_run24.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321032a8)) = box17503_3_gram213_run32 := by decide +kernel

private def box17503_3_gram213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram213_run32.bind (run row17503Orientation.signs 4 0x312021a932a89276))).map Grid.toRows)
private def box17503_3_gram213_run40 : Option (Grid 11) := box17503_3_gram213_run40Rows.map Grid.ofRows
private theorem box17503_3_gram213_run40_eq : (box17503_3_gram213_run32.bind (run row17503Orientation.signs 4 0x312021a932a89276)) = box17503_3_gram213_run40 := by decide +kernel

private theorem box17503_3_gram213_run : box17503_3_gram212_left.bind (run row17503Orientation.signs 44 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296745397a175a154a192a14381a94121a0512053a891a851a850a8a28584a1a081) = box17503_3_gram213_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296745397a175a154a192a14381a94121a0512053a891a851a850a8a28584a1a081 box17503_3_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296745397a175a154a192a14381a94121a0 box17503_3_gram213_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296 box17503_3_gram213_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a4 box17503_3_gram213_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a8927682a5a28572a1a27182312130321032a8 box17503_3_gram213_run32_eq (box17503_3_gram213_run40_eq)))))

def box17503_3_gram213 : Tree 11 := .close 44 0x312021a932a8927682a5a28572a1a27182312130321032a8729682a592a1a371a27121a0729671a474a192a172a1a271a341a04140317296745397a175a154a192a14381a94121a0512053a891a851a850a8a28584a1a081
private theorem box17503_3_gram213_checked : box17503_3_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram212_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram213_run (by decide +kernel)

private def box17503_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram212_right.bind (run row17503Orientation.signs 3 0xa941904191a8))).map Grid.toRows)
private def box17503_3_gram214_run0 : Option (Grid 11) := box17503_3_gram214_run0Rows.map Grid.ofRows
private theorem box17503_3_gram214_run0_eq : (box17503_3_gram212_right.bind (run row17503Orientation.signs 3 0xa941904191a8)) = box17503_3_gram214_run0 := by decide +kernel

private theorem box17503_3_gram214_run : box17503_3_gram212_right.bind (run row17503Orientation.signs 3 0xa941904191a8) = box17503_3_gram214_run0 :=
  box17503_3_gram214_run0_eq

private def box17503_3_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram214_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram214_left : Option (Grid 11) := box17503_3_gram214_leftRows.map Grid.ofRows
private theorem box17503_3_gram214_left_eq : splitChild? row17503Orientation.signs box17503_3_gram214_run0 0 0 1 8 (183490397521799) false = box17503_3_gram214_left := by decide +kernel

private def box17503_3_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram214_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram214_right : Option (Grid 11) := box17503_3_gram214_rightRows.map Grid.ofRows
private theorem box17503_3_gram214_right_eq : splitChild? row17503Orientation.signs box17503_3_gram214_run0 0 0 1 8 (183490397521799) true = box17503_3_gram214_right := by decide +kernel

private def box17503_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram214_left.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381a25121a0a980512053a851a850a89184908487a384a190a140a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram215_run0 : Option (Grid 11) := box17503_3_gram215_run0Rows.map Grid.ofRows
private theorem box17503_3_gram215_run0_eq : (box17503_3_gram214_left.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381a25121a0a980512053a851a850a89184908487a384a190a140a1a381a0818031)) = box17503_3_gram215_run0 := by decide +kernel

private def box17503_3_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram215_run0.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381a25121a0a980512053a851a850a89184))).map Grid.toRows)
private def box17503_3_gram215_run8 : Option (Grid 11) := box17503_3_gram215_run8Rows.map Grid.ofRows
private theorem box17503_3_gram215_run8_eq : (box17503_3_gram215_run0.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381a25121a0a980512053a851a850a89184)) = box17503_3_gram215_run8 := by decide +kernel

private def box17503_3_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram215_run8.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381))).map Grid.toRows)
private def box17503_3_gram215_run16 : Option (Grid 11) := box17503_3_gram215_run16Rows.map Grid.ofRows
private theorem box17503_3_gram215_run16_eq : (box17503_3_gram215_run8.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381)) = box17503_3_gram215_run16 := by decide +kernel

private def box17503_3_gram215_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram215_run16.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a172a1a2518731))).map Grid.toRows)
private def box17503_3_gram215_run24 : Option (Grid 11) := box17503_3_gram215_run24Rows.map Grid.ofRows
private theorem box17503_3_gram215_run24_eq : (box17503_3_gram215_run16.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a172a1a2518731)) = box17503_3_gram215_run24 := by decide +kernel

private def box17503_3_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram215_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_3_gram215_run32 : Option (Grid 11) := box17503_3_gram215_run32Rows.map Grid.ofRows
private theorem box17503_3_gram215_run32_eq : (box17503_3_gram215_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_3_gram215_run32 := by decide +kernel

private theorem box17503_3_gram215_run : box17503_3_gram214_left.bind (run row17503Orientation.signs 33 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381a25121a0a980512053a851a850a89184908487a384a190a140a1a381a0818031) = box17503_3_gram215_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381a25121a0a980512053a851a850a89184908487a384a190a140a1a381a0818031 box17503_3_gram215_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381a25121a0a980512053a851a850a89184 box17503_3_gram215_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381 box17503_3_gram215_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x92769785954375a154a192a172a1a2518731 box17503_3_gram215_run24_eq (box17503_3_gram215_run32_eq))))

def box17503_3_gram215 : Tree 11 := .close 33 0x92769785954375a154a192a172a1a251873121a051a871a487a174a1748193814381a25121a0a980512053a851a850a89184908487a384a190a140a1a381a0818031
private theorem box17503_3_gram215_checked : box17503_3_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram214_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram215_run (by decide +kernel)

private def box17503_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram214_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a154a1a251a041403121a0512053a851a850a8938484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_3_gram216_run0 : Option (Grid 11) := box17503_3_gram216_run0Rows.map Grid.ofRows
private theorem box17503_3_gram216_run0_eq : (box17503_3_gram214_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a154a1a251a041403121a0512053a851a850a8938484a1a3814381a08184318031)) = box17503_3_gram216_run0 := by decide +kernel

private def box17503_3_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram216_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a154a1a251a041403121a0512053a851a8))).map Grid.toRows)
private def box17503_3_gram216_run8 : Option (Grid 11) := box17503_3_gram216_run8Rows.map Grid.ofRows
private theorem box17503_3_gram216_run8_eq : (box17503_3_gram216_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a154a1a251a041403121a0512053a851a8)) = box17503_3_gram216_run8 := by decide +kernel

private def box17503_3_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram216_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a1))).map Grid.toRows)
private def box17503_3_gram216_run16 : Option (Grid 11) := box17503_3_gram216_run16Rows.map Grid.ofRows
private theorem box17503_3_gram216_run16_eq : (box17503_3_gram216_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a1)) = box17503_3_gram216_run16 := by decide +kernel

private def box17503_3_gram216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram216_run16.bind (run row17503Orientation.signs 7 0x927697a474a192a1a2517251a941))).map Grid.toRows)
private def box17503_3_gram216_run24 : Option (Grid 11) := box17503_3_gram216_run24Rows.map Grid.ofRows
private theorem box17503_3_gram216_run24_eq : (box17503_3_gram216_run16.bind (run row17503Orientation.signs 7 0x927697a474a192a1a2517251a941)) = box17503_3_gram216_run24 := by decide +kernel

private theorem box17503_3_gram216_run : box17503_3_gram214_right.bind (run row17503Orientation.signs 31 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a154a1a251a041403121a0512053a851a850a8938484a1a3814381a08184318031) = box17503_3_gram216_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a154a1a251a041403121a0512053a851a850a8938484a1a3814381a08184318031 box17503_3_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a154a1a251a041403121a0512053a851a8 box17503_3_gram216_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a1 box17503_3_gram216_run16_eq (box17503_3_gram216_run24_eq)))

def box17503_3_gram216 : Tree 11 := .close 31 0x927697a474a192a1a2517251a94121a091a851a85198a9857453954375a154a1a251a041403121a0512053a851a850a8938484a1a3814381a08184318031
private theorem box17503_3_gram216_checked : box17503_3_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram214_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram216_run (by decide +kernel)

def box17503_3_gram214 : Tree 11 := .split 3 0xa941904191a8 1 8 (183490397521799) box17503_3_gram215 box17503_3_gram216
private theorem box17503_3_gram214_checked : box17503_3_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram212_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram214_run box17503_3_gram214_left_eq box17503_3_gram214_right_eq box17503_3_gram215_checked box17503_3_gram216_checked

def box17503_3_gram212 : Tree 11 := .split 6 0xa341a0414031438184a1a371 8 10 (-131618257127875) box17503_3_gram213 box17503_3_gram214
private theorem box17503_3_gram212_checked : box17503_3_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram211_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram212_run box17503_3_gram212_left_eq box17503_3_gram212_right_eq box17503_3_gram213_checked box17503_3_gram214_checked

private def box17503_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram211_right.bind (run row17503Orientation.signs 8 0xa341a041403175a1438151a891a451a484a1a371))).map Grid.toRows)
private def box17503_3_gram217_run0 : Option (Grid 11) := box17503_3_gram217_run0Rows.map Grid.ofRows
private theorem box17503_3_gram217_run0_eq : (box17503_3_gram211_right.bind (run row17503Orientation.signs 8 0xa341a041403175a1438151a891a451a484a1a371)) = box17503_3_gram217_run0 := by decide +kernel

private def box17503_3_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram217_run0.bind (run row17503Orientation.signs 2 0xa341a041))).map Grid.toRows)
private def box17503_3_gram217_run8 : Option (Grid 11) := box17503_3_gram217_run8Rows.map Grid.ofRows
private theorem box17503_3_gram217_run8_eq : (box17503_3_gram217_run0.bind (run row17503Orientation.signs 2 0xa341a041)) = box17503_3_gram217_run8 := by decide +kernel

private theorem box17503_3_gram217_run : box17503_3_gram211_right.bind (run row17503Orientation.signs 10 0xa341a041403175a1438151a891a451a484a1a371) = box17503_3_gram217_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa341a041403175a1438151a891a451a484a1a371 box17503_3_gram217_run0_eq (box17503_3_gram217_run8_eq)

private def box17503_3_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram217_run8 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram217_left : Option (Grid 11) := box17503_3_gram217_leftRows.map Grid.ofRows
private theorem box17503_3_gram217_left_eq : splitChild? row17503Orientation.signs box17503_3_gram217_run8 0 0 8 10 (-131618257127875) false = box17503_3_gram217_left := by decide +kernel

private def box17503_3_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram217_run8 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram217_right : Option (Grid 11) := box17503_3_gram217_rightRows.map Grid.ofRows
private theorem box17503_3_gram217_right_eq : splitChild? row17503Orientation.signs box17503_3_gram217_run8 0 0 8 10 (-131618257127875) true = box17503_3_gram217_right := by decide +kernel

private def box17503_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram217_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a474a1a341a0414031745397a154a14381a94153a891a851a8a28584a1a381a081))).map Grid.toRows)
private def box17503_3_gram218_run0 : Option (Grid 11) := box17503_3_gram218_run0Rows.map Grid.ofRows
private theorem box17503_3_gram218_run0_eq : (box17503_3_gram217_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a474a1a341a0414031745397a154a14381a94153a891a851a8a28584a1a381a081)) = box17503_3_gram218_run0 := by decide +kernel

private def box17503_3_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram218_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a474a1a341a0414031745397a154a14381))).map Grid.toRows)
private def box17503_3_gram218_run8 : Option (Grid 11) := box17503_3_gram218_run8Rows.map Grid.ofRows
private theorem box17503_3_gram218_run8_eq : (box17503_3_gram218_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a474a1a341a0414031745397a154a14381)) = box17503_3_gram218_run8 := by decide +kernel

private def box17503_3_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram218_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a4))).map Grid.toRows)
private def box17503_3_gram218_run16 : Option (Grid 11) := box17503_3_gram218_run16Rows.map Grid.ofRows
private theorem box17503_3_gram218_run16_eq : (box17503_3_gram218_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a4)) = box17503_3_gram218_run16 := by decide +kernel

private def box17503_3_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram218_run16.bind (run row17503Orientation.signs 7 0x21a77296a28592a1823121303210))).map Grid.toRows)
private def box17503_3_gram218_run24 : Option (Grid 11) := box17503_3_gram218_run24Rows.map Grid.ofRows
private theorem box17503_3_gram218_run24_eq : (box17503_3_gram218_run16.bind (run row17503Orientation.signs 7 0x21a77296a28592a1823121303210)) = box17503_3_gram218_run24 := by decide +kernel

private theorem box17503_3_gram218_run : box17503_3_gram217_left.bind (run row17503Orientation.signs 31 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a474a1a341a0414031745397a154a14381a94153a891a851a8a28584a1a381a081) = box17503_3_gram218_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a474a1a341a0414031745397a154a14381a94153a891a851a8a28584a1a381a081 box17503_3_gram218_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a474a1a341a0414031745397a154a14381 box17503_3_gram218_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a4 box17503_3_gram218_run16_eq (box17503_3_gram218_run24_eq)))

def box17503_3_gram218 : Tree 11 := .close 31 0x21a77296a28592a182312130321032a882a5a271729692a121a0a31071a474a1a341a0414031745397a154a14381a94153a891a851a8a28584a1a381a081
private theorem box17503_3_gram218_checked : box17503_3_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram217_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram218_run (by decide +kernel)

private def box17503_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram217_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8))).map Grid.toRows)
private def box17503_3_gram219_run0 : Option (Grid 11) := box17503_3_gram219_run0Rows.map Grid.ofRows
private theorem box17503_3_gram219_run0_eq : (box17503_3_gram217_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8)) = box17503_3_gram219_run0 := by decide +kernel

private theorem box17503_3_gram219_run : box17503_3_gram217_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8) = box17503_3_gram219_run0 :=
  box17503_3_gram219_run0_eq

private def box17503_3_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram219_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram219_left : Option (Grid 11) := box17503_3_gram219_leftRows.map Grid.ofRows
private theorem box17503_3_gram219_left_eq : splitChild? row17503Orientation.signs box17503_3_gram219_run0 0 0 1 8 (183490397521799) false = box17503_3_gram219_left := by decide +kernel

private def box17503_3_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram219_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram219_right : Option (Grid 11) := box17503_3_gram219_rightRows.map Grid.ofRows
private theorem box17503_3_gram219_right_eq : splitChild? row17503Orientation.signs box17503_3_gram219_run0 0 0 1 8 (183490397521799) true = box17503_3_gram219_right := by decide +kernel

private def box17503_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram219_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985954375a154a14381a081a041403153a851a85198954384a1a381938143818031))).map Grid.toRows)
private def box17503_3_gram220_run0 : Option (Grid 11) := box17503_3_gram220_run0Rows.map Grid.ofRows
private theorem box17503_3_gram220_run0_eq : (box17503_3_gram219_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985954375a154a14381a081a041403153a851a85198954384a1a381938143818031)) = box17503_3_gram220_run0 := by decide +kernel

private def box17503_3_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram220_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985954375a154a14381a081a041403153a8))).map Grid.toRows)
private def box17503_3_gram220_run8 : Option (Grid 11) := box17503_3_gram220_run8Rows.map Grid.ofRows
private theorem box17503_3_gram220_run8_eq : (box17503_3_gram220_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985954375a154a14381a081a041403153a8)) = box17503_3_gram220_run8 := by decide +kernel

private def box17503_3_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram220_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985))).map Grid.toRows)
private def box17503_3_gram220_run16 : Option (Grid 11) := box17503_3_gram220_run16Rows.map Grid.ofRows
private theorem box17503_3_gram220_run16_eq : (box17503_3_gram220_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985)) = box17503_3_gram220_run16 := by decide +kernel

private def box17503_3_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram220_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a98591a4954397a154a1))).map Grid.toRows)
private def box17503_3_gram220_run24 : Option (Grid 11) := box17503_3_gram220_run24Rows.map Grid.ofRows
private theorem box17503_3_gram220_run24_eq : (box17503_3_gram220_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a98591a4954397a154a1)) = box17503_3_gram220_run24 := by decide +kernel

private def box17503_3_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram220_run24.bind (run row17503Orientation.signs 3 0xa25121a05120))).map Grid.toRows)
private def box17503_3_gram220_run32 : Option (Grid 11) := box17503_3_gram220_run32Rows.map Grid.ofRows
private theorem box17503_3_gram220_run32_eq : (box17503_3_gram220_run24.bind (run row17503Orientation.signs 3 0xa25121a05120)) = box17503_3_gram220_run32 := by decide +kernel

private theorem box17503_3_gram220_run : box17503_3_gram219_left.bind (run row17503Orientation.signs 35 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985954375a154a14381a081a041403153a851a85198954384a1a381938143818031) = box17503_3_gram220_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985954375a154a14381a081a041403153a851a85198954384a1a381938143818031 box17503_3_gram220_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985954375a154a14381a081a041403153a8 box17503_3_gram220_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985 box17503_3_gram220_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a05120a21021a99276a98591a4954397a154a1 box17503_3_gram220_run24_eq (box17503_3_gram220_run32_eq))))

def box17503_3_gram220 : Tree 11 := .close 35 0xa25121a05120a21021a99276a98591a4954397a154a1a2517251a94121a051a850a85198a985954375a154a14381a081a041403153a851a85198954384a1a381938143818031
private theorem box17503_3_gram220_checked : box17503_3_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram219_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram220_run (by decide +kernel)

private def box17503_3_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram219_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a492a1a251a941823121a0321091a85198a985954374a154a1a041403121a0512051a850a8745393814381a08184318031))).map Grid.toRows)
private def box17503_3_gram221_run0 : Option (Grid 11) := box17503_3_gram221_run0Rows.map Grid.ofRows
private theorem box17503_3_gram221_run0_eq : (box17503_3_gram219_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a492a1a251a941823121a0321091a85198a985954374a154a1a041403121a0512051a850a8745393814381a08184318031)) = box17503_3_gram221_run0 := by decide +kernel

private def box17503_3_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram221_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a492a1a251a941823121a0321091a85198a985954374a154a1a041403121a05120))).map Grid.toRows)
private def box17503_3_gram221_run8 : Option (Grid 11) := box17503_3_gram221_run8Rows.map Grid.ofRows
private theorem box17503_3_gram221_run8_eq : (box17503_3_gram221_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a492a1a251a941823121a0321091a85198a985954374a154a1a041403121a05120)) = box17503_3_gram221_run8 := by decide +kernel

private def box17503_3_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram221_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a492a1a251a941823121a0321091a85198))).map Grid.toRows)
private def box17503_3_gram221_run16 : Option (Grid 11) := box17503_3_gram221_run16Rows.map Grid.ofRows
private theorem box17503_3_gram221_run16_eq : (box17503_3_gram221_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a492a1a251a941823121a0321091a85198)) = box17503_3_gram221_run16 := by decide +kernel

private def box17503_3_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram221_run16.bind (run row17503Orientation.signs 4 0x21a77296a28597a4))).map Grid.toRows)
private def box17503_3_gram221_run24 : Option (Grid 11) := box17503_3_gram221_run24Rows.map Grid.ofRows
private theorem box17503_3_gram221_run24_eq : (box17503_3_gram221_run16.bind (run row17503Orientation.signs 4 0x21a77296a28597a4)) = box17503_3_gram221_run24 := by decide +kernel

private theorem box17503_3_gram221_run : box17503_3_gram219_right.bind (run row17503Orientation.signs 28 0x21a77296a28597a492a1a251a941823121a0321091a85198a985954374a154a1a041403121a0512051a850a8745393814381a08184318031) = box17503_3_gram221_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a77296a28597a492a1a251a941823121a0321091a85198a985954374a154a1a041403121a0512051a850a8745393814381a08184318031 box17503_3_gram221_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a28597a492a1a251a941823121a0321091a85198a985954374a154a1a041403121a05120 box17503_3_gram221_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a492a1a251a941823121a0321091a85198 box17503_3_gram221_run16_eq (box17503_3_gram221_run24_eq)))

def box17503_3_gram221 : Tree 11 := .close 28 0x21a77296a28597a492a1a251a941823121a0321091a85198a985954374a154a1a041403121a0512051a850a8745393814381a08184318031
private theorem box17503_3_gram221_checked : box17503_3_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram219_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram221_run (by decide +kernel)

def box17503_3_gram219 : Tree 11 := .split 4 0x54a153a891a851a8 1 8 (183490397521799) box17503_3_gram220 box17503_3_gram221
private theorem box17503_3_gram219_checked : box17503_3_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram217_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram219_run box17503_3_gram219_left_eq box17503_3_gram219_right_eq box17503_3_gram220_checked box17503_3_gram221_checked

def box17503_3_gram217 : Tree 11 := .split 10 0xa341a041403175a1438151a891a451a484a1a371 8 10 (-131618257127875) box17503_3_gram218 box17503_3_gram219
private theorem box17503_3_gram217_checked : box17503_3_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram211_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram217_run box17503_3_gram217_left_eq box17503_3_gram217_right_eq box17503_3_gram218_checked box17503_3_gram219_checked

def box17503_3_gram211 : Tree 11 := .split 2 0x84318031 1 10 (80163107474706) box17503_3_gram212 box17503_3_gram217
private theorem box17503_3_gram211_checked : box17503_3_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram197_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram211_run box17503_3_gram211_left_eq box17503_3_gram211_right_eq box17503_3_gram212_checked box17503_3_gram217_checked

def box17503_3_gram197 : Tree 11 := .split 2 0x75a8a285 1 8 (171043600849265) box17503_3_gram198 box17503_3_gram211
private theorem box17503_3_gram197_checked : box17503_3_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram196_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram197_run box17503_3_gram197_left_eq box17503_3_gram197_right_eq box17503_3_gram198_checked box17503_3_gram211_checked

private def box17503_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram196_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_3_gram222_run0 : Option (Grid 11) := box17503_3_gram222_run0Rows.map Grid.ofRows
private theorem box17503_3_gram222_run0_eq : (box17503_3_gram196_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_3_gram222_run0 := by decide +kernel

private theorem box17503_3_gram222_run : box17503_3_gram196_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_3_gram222_run0 :=
  box17503_3_gram222_run0_eq

private def box17503_3_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram222_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram222_left : Option (Grid 11) := box17503_3_gram222_leftRows.map Grid.ofRows
private theorem box17503_3_gram222_left_eq : splitChild? row17503Orientation.signs box17503_3_gram222_run0 0 0 1 8 (171043600849265) false = box17503_3_gram222_left := by decide +kernel

private def box17503_3_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram222_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram222_right : Option (Grid 11) := box17503_3_gram222_rightRows.map Grid.ofRows
private theorem box17503_3_gram222_right_eq : splitChild? row17503Orientation.signs box17503_3_gram222_run0 0 0 1 8 (171043600849265) true = box17503_3_gram222_right := by decide +kernel

private def box17503_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram222_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_3_gram223_run0 : Option (Grid 11) := box17503_3_gram223_run0Rows.map Grid.ofRows
private theorem box17503_3_gram223_run0_eq : (box17503_3_gram222_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_3_gram223_run0 := by decide +kernel

private theorem box17503_3_gram223_run : box17503_3_gram222_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_3_gram223_run0 :=
  box17503_3_gram223_run0_eq

private def box17503_3_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram223_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram223_left : Option (Grid 11) := box17503_3_gram223_leftRows.map Grid.ofRows
private theorem box17503_3_gram223_left_eq : splitChild? row17503Orientation.signs box17503_3_gram223_run0 0 0 1 10 (80163107474706) false = box17503_3_gram223_left := by decide +kernel

private def box17503_3_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram223_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram223_right : Option (Grid 11) := box17503_3_gram223_rightRows.map Grid.ofRows
private theorem box17503_3_gram223_right_eq : splitChild? row17503Orientation.signs box17503_3_gram223_run0 0 0 1 10 (80163107474706) true = box17503_3_gram223_right := by decide +kernel

private def box17503_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram223_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187a08771a4938487a175a174a17481438175a8918487a384a1a381a081a371a041))).map Grid.toRows)
private def box17503_3_gram224_run0 : Option (Grid 11) := box17503_3_gram224_run0Rows.map Grid.ofRows
private theorem box17503_3_gram224_run0_eq : (box17503_3_gram223_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187a08771a4938487a175a174a17481438175a8918487a384a1a381a081a371a041)) = box17503_3_gram224_run0 := by decide +kernel

private def box17503_3_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram224_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187a08771a4938487a175a174a174814381))).map Grid.toRows)
private def box17503_3_gram224_run8 : Option (Grid 11) := box17503_3_gram224_run8Rows.map Grid.ofRows
private theorem box17503_3_gram224_run8_eq : (box17503_3_gram224_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187a08771a4938487a175a174a174814381)) = box17503_3_gram224_run8 := by decide +kernel

private def box17503_3_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram224_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187))).map Grid.toRows)
private def box17503_3_gram224_run16 : Option (Grid 11) := box17503_3_gram224_run16Rows.map Grid.ofRows
private theorem box17503_3_gram224_run16_eq : (box17503_3_gram224_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187)) = box17503_3_gram224_run16 := by decide +kernel

private def box17503_3_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram224_run16.bind (run row17503Orientation.signs 6 0xa21021a99276a285a9749781))).map Grid.toRows)
private def box17503_3_gram224_run24 : Option (Grid 11) := box17503_3_gram224_run24Rows.map Grid.ofRows
private theorem box17503_3_gram224_run24_eq : (box17503_3_gram224_run16.bind (run row17503Orientation.signs 6 0xa21021a99276a285a9749781)) = box17503_3_gram224_run24 := by decide +kernel

private theorem box17503_3_gram224_run : box17503_3_gram223_left.bind (run row17503Orientation.signs 30 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187a08771a4938487a175a174a17481438175a8918487a384a1a381a081a371a041) = box17503_3_gram224_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187a08771a4938487a175a174a17481438175a8918487a384a1a381a081a371a041 box17503_3_gram224_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187a08771a4938487a175a174a174814381 box17503_3_gram224_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187 box17503_3_gram224_run16_eq (box17503_3_gram224_run24_eq)))

def box17503_3_gram224 : Tree 11 := .close 30 0xa21021a99276a285a9749781725182a021a0918375a1a25151a85187a08771a4938487a175a174a17481438175a8918487a384a1a381a081a371a041
private theorem box17503_3_gram224_checked : box17503_3_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram223_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram224_run (by decide +kernel)

private def box17503_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram223_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371))).map Grid.toRows)
private def box17503_3_gram225_run0 : Option (Grid 11) := box17503_3_gram225_run0Rows.map Grid.ofRows
private theorem box17503_3_gram225_run0_eq : (box17503_3_gram223_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371)) = box17503_3_gram225_run0 := by decide +kernel

private theorem box17503_3_gram225_run : box17503_3_gram223_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371) = box17503_3_gram225_run0 :=
  box17503_3_gram225_run0_eq

private def box17503_3_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram225_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram225_left : Option (Grid 11) := box17503_3_gram225_leftRows.map Grid.ofRows
private theorem box17503_3_gram225_left_eq : splitChild? row17503Orientation.signs box17503_3_gram225_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram225_left := by decide +kernel

private def box17503_3_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram225_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram225_right : Option (Grid 11) := box17503_3_gram225_rightRows.map Grid.ofRows
private theorem box17503_3_gram225_right_eq : splitChild? row17503Orientation.signs box17503_3_gram225_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram225_right := by decide +kernel

private def box17503_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram225_left.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a174a17481a25151a85187938487a175a1438151a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_3_gram226_run0 : Option (Grid 11) := box17503_3_gram226_run0Rows.map Grid.ofRows
private theorem box17503_3_gram226_run0_eq : (box17503_3_gram225_left.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a174a17481a25151a85187938487a175a1438151a850a8918487a384a1a381a081)) = box17503_3_gram226_run0 := by decide +kernel

private def box17503_3_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram226_run0.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a174a17481a25151a85187938487a175a1))).map Grid.toRows)
private def box17503_3_gram226_run8 : Option (Grid 11) := box17503_3_gram226_run8Rows.map Grid.ofRows
private theorem box17503_3_gram226_run8_eq : (box17503_3_gram226_run0.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a174a17481a25151a85187938487a175a1)) = box17503_3_gram226_run8 := by decide +kernel

private def box17503_3_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram226_run8.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a1))).map Grid.toRows)
private def box17503_3_gram226_run16 : Option (Grid 11) := box17503_3_gram226_run16Rows.map Grid.ofRows
private theorem box17503_3_gram226_run16_eq : (box17503_3_gram226_run8.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a1)) = box17503_3_gram226_run16 := by decide +kernel

private def box17503_3_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram226_run16.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4))).map Grid.toRows)
private def box17503_3_gram226_run24 : Option (Grid 11) := box17503_3_gram226_run24Rows.map Grid.ofRows
private theorem box17503_3_gram226_run24_eq : (box17503_3_gram226_run16.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4)) = box17503_3_gram226_run24 := by decide +kernel

private def box17503_3_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram226_run24.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a0))).map Grid.toRows)
private def box17503_3_gram226_run32 : Option (Grid 11) := box17503_3_gram226_run32Rows.map Grid.ofRows
private theorem box17503_3_gram226_run32_eq : (box17503_3_gram226_run24.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142a0)) = box17503_3_gram226_run32 := by decide +kernel

private def box17503_3_gram226_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram226_run32.bind (run row17503Orientation.signs 1 0xa192))).map Grid.toRows)
private def box17503_3_gram226_run40 : Option (Grid 11) := box17503_3_gram226_run40Rows.map Grid.ofRows
private theorem box17503_3_gram226_run40_eq : (box17503_3_gram226_run32.bind (run row17503Orientation.signs 1 0xa192)) = box17503_3_gram226_run40 := by decide +kernel

private theorem box17503_3_gram226_run : box17503_3_gram225_left.bind (run row17503Orientation.signs 41 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a174a17481a25151a85187938487a175a1438151a850a8918487a384a1a381a081) = box17503_3_gram226_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a174a17481a25151a85187938487a175a1438151a850a8918487a384a1a381a081 box17503_3_gram226_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a174a17481a25151a85187938487a175a1 box17503_3_gram226_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a1 box17503_3_gram226_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4 box17503_3_gram226_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa192a942a932913292a142a1a371a25142a0 box17503_3_gram226_run32_eq (box17503_3_gram226_run40_eq)))))

def box17503_3_gram226 : Tree 11 := .close 41 0xa192a942a932913292a142a1a371a25142a021a05120321021a942989276a28597a4a97474a1725182a082a597a471a475a174a17481a25151a85187938487a175a1438151a850a8918487a384a1a381a081
private theorem box17503_3_gram226_checked : box17503_3_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram225_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram226_run (by decide +kernel)

private def box17503_3_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram225_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a0a08771a4918387a17481a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_3_gram227_run0 : Option (Grid 11) := box17503_3_gram227_run0Rows.map Grid.ofRows
private theorem box17503_3_gram227_run0_eq : (box17503_3_gram225_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a0a08771a4918387a17481a25151a8918487a384a1a381a081)) = box17503_3_gram227_run0 := by decide +kernel

private def box17503_3_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram227_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a0a08771a4918387a1))).map Grid.toRows)
private def box17503_3_gram227_run8 : Option (Grid 11) := box17503_3_gram227_run8Rows.map Grid.ofRows
private theorem box17503_3_gram227_run8_eq : (box17503_3_gram227_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a0a08771a4918387a1)) = box17503_3_gram227_run8 := by decide +kernel

private def box17503_3_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram227_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a2857285a974))).map Grid.toRows)
private def box17503_3_gram227_run16 : Option (Grid 11) := box17503_3_gram227_run16Rows.map Grid.ofRows
private theorem box17503_3_gram227_run16_eq : (box17503_3_gram227_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a2857285a974)) = box17503_3_gram227_run16 := by decide +kernel

private theorem box17503_3_gram227_run : box17503_3_gram225_right.bind (run row17503Orientation.signs 22 0xa21021a99276a2857285a97475a174a1978182a0a08771a4918387a17481a25151a8918487a384a1a381a081) = box17503_3_gram227_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a2857285a97475a174a1978182a0a08771a4918387a17481a25151a8918487a384a1a381a081 box17503_3_gram227_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a2857285a97475a174a1978182a0a08771a4918387a1 box17503_3_gram227_run8_eq (box17503_3_gram227_run16_eq))

def box17503_3_gram227 : Tree 11 := .close 22 0xa21021a99276a2857285a97475a174a1978182a0a08771a4918387a17481a25151a8918487a384a1a381a081
private theorem box17503_3_gram227_checked : box17503_3_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram225_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram227_run (by decide +kernel)

def box17503_3_gram225 : Tree 11 := .split 4 0xa03151a4a381a371 8 10 (-105890682301291) box17503_3_gram226 box17503_3_gram227
private theorem box17503_3_gram225_checked : box17503_3_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram223_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram225_run box17503_3_gram225_left_eq box17503_3_gram225_right_eq box17503_3_gram226_checked box17503_3_gram227_checked

def box17503_3_gram223 : Tree 11 := .split 3 0x408184a18031 1 10 (80163107474706) box17503_3_gram224 box17503_3_gram225
private theorem box17503_3_gram223_checked : box17503_3_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram222_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram223_run box17503_3_gram223_left_eq box17503_3_gram223_right_eq box17503_3_gram224_checked box17503_3_gram225_checked

private def box17503_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram222_right.bind (run row17503Orientation.signs 2 0x51a88431))).map Grid.toRows)
private def box17503_3_gram228_run0 : Option (Grid 11) := box17503_3_gram228_run0Rows.map Grid.ofRows
private theorem box17503_3_gram228_run0_eq : (box17503_3_gram222_right.bind (run row17503Orientation.signs 2 0x51a88431)) = box17503_3_gram228_run0 := by decide +kernel

private theorem box17503_3_gram228_run : box17503_3_gram222_right.bind (run row17503Orientation.signs 2 0x51a88431) = box17503_3_gram228_run0 :=
  box17503_3_gram228_run0_eq

private def box17503_3_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram228_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram228_left : Option (Grid 11) := box17503_3_gram228_leftRows.map Grid.ofRows
private theorem box17503_3_gram228_left_eq : splitChild? row17503Orientation.signs box17503_3_gram228_run0 0 0 1 10 (80163107474706) false = box17503_3_gram228_left := by decide +kernel

private def box17503_3_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram228_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram228_right : Option (Grid 11) := box17503_3_gram228_rightRows.map Grid.ofRows
private theorem box17503_3_gram228_right_eq : splitChild? row17503Orientation.signs box17503_3_gram228_run0 0 0 1 10 (80163107474706) true = box17503_3_gram228_right := by decide +kernel

private def box17503_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram228_left.bind (run row17503Orientation.signs 2 0x75a1a371))).map Grid.toRows)
private def box17503_3_gram229_run0 : Option (Grid 11) := box17503_3_gram229_run0Rows.map Grid.ofRows
private theorem box17503_3_gram229_run0_eq : (box17503_3_gram228_left.bind (run row17503Orientation.signs 2 0x75a1a371)) = box17503_3_gram229_run0 := by decide +kernel

private theorem box17503_3_gram229_run : box17503_3_gram228_left.bind (run row17503Orientation.signs 2 0x75a1a371) = box17503_3_gram229_run0 :=
  box17503_3_gram229_run0_eq

private def box17503_3_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram229_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram229_left : Option (Grid 11) := box17503_3_gram229_leftRows.map Grid.ofRows
private theorem box17503_3_gram229_left_eq : splitChild? row17503Orientation.signs box17503_3_gram229_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram229_left := by decide +kernel

private def box17503_3_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram229_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram229_right : Option (Grid 11) := box17503_3_gram229_rightRows.map Grid.ofRows
private theorem box17503_3_gram229_right_eq : splitChild? row17503Orientation.signs box17503_3_gram229_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram229_right := by decide +kernel

private def box17503_3_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram229_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_3_gram230_run0 : Option (Grid 11) := box17503_3_gram230_run0Rows.map Grid.ofRows
private theorem box17503_3_gram230_run0_eq : (box17503_3_gram229_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_3_gram230_run0 := by decide +kernel

private theorem box17503_3_gram230_run : box17503_3_gram229_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_3_gram230_run0 :=
  box17503_3_gram230_run0_eq

private def box17503_3_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram230_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram230_left : Option (Grid 11) := box17503_3_gram230_leftRows.map Grid.ofRows
private theorem box17503_3_gram230_left_eq : splitChild? row17503Orientation.signs box17503_3_gram230_run0 0 0 1 8 (183490397521799) false = box17503_3_gram230_left := by decide +kernel

private def box17503_3_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram230_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram230_right : Option (Grid 11) := box17503_3_gram230_rightRows.map Grid.ofRows
private theorem box17503_3_gram230_right_eq : splitChild? row17503Orientation.signs box17503_3_gram230_run0 0 0 1 8 (183490397521799) true = box17503_3_gram230_right := by decide +kernel

private def box17503_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram230_left.bind (run row17503Orientation.signs 8 0x21a921a77296927671a497a192a172a1a9817481a251215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram231_run0 : Option (Grid 11) := box17503_3_gram231_run0Rows.map Grid.ofRows
private theorem box17503_3_gram231_run0_eq : (box17503_3_gram230_left.bind (run row17503Orientation.signs 8 0x21a921a77296927671a497a192a172a1a9817481a251215051a850a85187918487a384a1a381a0818031)) = box17503_3_gram231_run0 := by decide +kernel

private def box17503_3_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram231_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927671a497a192a172a1a9817481a251215051a8))).map Grid.toRows)
private def box17503_3_gram231_run8 : Option (Grid 11) := box17503_3_gram231_run8Rows.map Grid.ofRows
private theorem box17503_3_gram231_run8_eq : (box17503_3_gram231_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927671a497a192a172a1a9817481a251215051a8)) = box17503_3_gram231_run8 := by decide +kernel

private def box17503_3_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram231_run8.bind (run row17503Orientation.signs 5 0x21a921a77296927671a4))).map Grid.toRows)
private def box17503_3_gram231_run16 : Option (Grid 11) := box17503_3_gram231_run16Rows.map Grid.ofRows
private theorem box17503_3_gram231_run16_eq : (box17503_3_gram231_run8.bind (run row17503Orientation.signs 5 0x21a921a77296927671a4)) = box17503_3_gram231_run16 := by decide +kernel

private theorem box17503_3_gram231_run : box17503_3_gram230_left.bind (run row17503Orientation.signs 21 0x21a921a77296927671a497a192a172a1a9817481a251215051a850a85187918487a384a1a381a0818031) = box17503_3_gram231_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a921a77296927671a497a192a172a1a9817481a251215051a850a85187918487a384a1a381a0818031 box17503_3_gram231_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a77296927671a497a192a172a1a9817481a251215051a8 box17503_3_gram231_run8_eq (box17503_3_gram231_run16_eq))

def box17503_3_gram231 : Tree 11 := .close 21 0x21a921a77296927671a497a192a172a1a9817481a251215051a850a85187918487a384a1a381a0818031
private theorem box17503_3_gram231_checked : box17503_3_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram230_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram231_run (by decide +kernel)

private def box17503_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram230_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a17451a2517251a94191a851a8a985954375a154a143812150512053a851a850a8938484a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram232_run0 : Option (Grid 11) := box17503_3_gram232_run0Rows.map Grid.ofRows
private theorem box17503_3_gram232_run0_eq : (box17503_3_gram230_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a17451a2517251a94191a851a8a985954375a154a143812150512053a851a850a8938484a1a3814381a0818031)) = box17503_3_gram232_run0 := by decide +kernel

private def box17503_3_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram232_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a17451a2517251a94191a851a8a985954375a154a143812150512053a8))).map Grid.toRows)
private def box17503_3_gram232_run8 : Option (Grid 11) := box17503_3_gram232_run8Rows.map Grid.ofRows
private theorem box17503_3_gram232_run8_eq : (box17503_3_gram232_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a17451a2517251a94191a851a8a985954375a154a143812150512053a8)) = box17503_3_gram232_run8 := by decide +kernel

private def box17503_3_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram232_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a17451a2517251a94191a851a8))).map Grid.toRows)
private def box17503_3_gram232_run16 : Option (Grid 11) := box17503_3_gram232_run16Rows.map Grid.ofRows
private theorem box17503_3_gram232_run16_eq : (box17503_3_gram232_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a17451a2517251a94191a851a8)) = box17503_3_gram232_run16 := by decide +kernel

private def box17503_3_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram232_run16.bind (run row17503Orientation.signs 4 0xa21021a9927697a4))).map Grid.toRows)
private def box17503_3_gram232_run24 : Option (Grid 11) := box17503_3_gram232_run24Rows.map Grid.ofRows
private theorem box17503_3_gram232_run24_eq : (box17503_3_gram232_run16.bind (run row17503Orientation.signs 4 0xa21021a9927697a4)) = box17503_3_gram232_run24 := by decide +kernel

private theorem box17503_3_gram232_run : box17503_3_gram230_right.bind (run row17503Orientation.signs 28 0xa21021a9927697a491a474a17451a2517251a94191a851a8a985954375a154a143812150512053a851a850a8938484a1a3814381a0818031) = box17503_3_gram232_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa21021a9927697a491a474a17451a2517251a94191a851a8a985954375a154a143812150512053a851a850a8938484a1a3814381a0818031 box17503_3_gram232_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a9927697a491a474a17451a2517251a94191a851a8a985954375a154a143812150512053a8 box17503_3_gram232_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a491a474a17451a2517251a94191a851a8 box17503_3_gram232_run16_eq (box17503_3_gram232_run24_eq)))

def box17503_3_gram232 : Tree 11 := .close 28 0xa21021a9927697a491a474a17451a2517251a94191a851a8a985954375a154a143812150512053a851a850a8938484a1a3814381a0818031
private theorem box17503_3_gram232_checked : box17503_3_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram230_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram232_run (by decide +kernel)

def box17503_3_gram230 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (183490397521799) box17503_3_gram231 box17503_3_gram232
private theorem box17503_3_gram230_checked : box17503_3_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram229_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram230_run box17503_3_gram230_left_eq box17503_3_gram230_right_eq box17503_3_gram231_checked box17503_3_gram232_checked

private def box17503_3_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram229_right.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a17251873187a597a471a475a174a154a17451a25151a8518354a1438153a851a884a1a381))).map Grid.toRows)
private def box17503_3_gram233_run0 : Option (Grid 11) := box17503_3_gram233_run0Rows.map Grid.ofRows
private theorem box17503_3_gram233_run0_eq : (box17503_3_gram229_right.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a17251873187a597a471a475a174a154a17451a25151a8518354a1438153a851a884a1a381)) = box17503_3_gram233_run0 := by decide +kernel

private def box17503_3_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram233_run0.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a17251873187a597a471a475a174a154a17451a251))).map Grid.toRows)
private def box17503_3_gram233_run8 : Option (Grid 11) := box17503_3_gram233_run8Rows.map Grid.ofRows
private theorem box17503_3_gram233_run8_eq : (box17503_3_gram233_run0.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a17251873187a597a471a475a174a154a17451a251)) = box17503_3_gram233_run8 := by decide +kernel

private def box17503_3_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram233_run8.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a172518731))).map Grid.toRows)
private def box17503_3_gram233_run16 : Option (Grid 11) := box17503_3_gram233_run16Rows.map Grid.ofRows
private theorem box17503_3_gram233_run16_eq : (box17503_3_gram233_run8.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a172518731)) = box17503_3_gram233_run16 := by decide +kernel

private def box17503_3_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram233_run16.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a2517251425121303210))).map Grid.toRows)
private def box17503_3_gram233_run24 : Option (Grid 11) := box17503_3_gram233_run24Rows.map Grid.ofRows
private theorem box17503_3_gram233_run24_eq : (box17503_3_gram233_run16.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a2517251425121303210)) = box17503_3_gram233_run24 := by decide +kernel

private def box17503_3_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram233_run24.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a94296))).map Grid.toRows)
private def box17503_3_gram233_run32 : Option (Grid 11) := box17503_3_gram233_run32Rows.map Grid.ofRows
private theorem box17503_3_gram233_run32_eq : (box17503_3_gram233_run24.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a19381a2512130321021a94296)) = box17503_3_gram233_run32 := by decide +kernel

private def box17503_3_gram233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram233_run32.bind (run row17503Orientation.signs 5 0x42934253924343929342))).map Grid.toRows)
private def box17503_3_gram233_run40 : Option (Grid 11) := box17503_3_gram233_run40Rows.map Grid.ofRows
private theorem box17503_3_gram233_run40_eq : (box17503_3_gram233_run32.bind (run row17503Orientation.signs 5 0x42934253924343929342)) = box17503_3_gram233_run40 := by decide +kernel

private theorem box17503_3_gram233_run : box17503_3_gram229_right.bind (run row17503Orientation.signs 45 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a17251873187a597a471a475a174a154a17451a25151a8518354a1438153a851a884a1a381) = box17503_3_gram233_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a17251873187a597a471a475a174a154a17451a25151a8518354a1438153a851a884a1a381 box17503_3_gram233_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a17251873187a597a471a475a174a154a17451a251 box17503_3_gram233_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a172518731 box17503_3_gram233_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a2517251425121303210 box17503_3_gram233_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x4293425392434392934292a142a19381a2512130321021a94296 box17503_3_gram233_run32_eq (box17503_3_gram233_run40_eq)))))

def box17503_3_gram233 : Tree 11 := .close 45 0x4293425392434392934292a142a19381a2512130321021a942969276a97491a2a251725142512130321021a95187927697a4a97474a17251873187a597a471a475a174a154a17451a25151a8518354a1438153a851a884a1a381
private theorem box17503_3_gram233_checked : box17503_3_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram229_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram233_run (by decide +kernel)

def box17503_3_gram229 : Tree 11 := .split 2 0x75a1a371 8 10 (-105890682301291) box17503_3_gram230 box17503_3_gram233
private theorem box17503_3_gram229_checked : box17503_3_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram228_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram229_run box17503_3_gram229_left_eq box17503_3_gram229_right_eq box17503_3_gram230_checked box17503_3_gram233_checked

private def box17503_3_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram228_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4))).map Grid.toRows)
private def box17503_3_gram234_run0 : Option (Grid 11) := box17503_3_gram234_run0Rows.map Grid.ofRows
private theorem box17503_3_gram234_run0_eq : (box17503_3_gram228_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4)) = box17503_3_gram234_run0 := by decide +kernel

private theorem box17503_3_gram234_run : box17503_3_gram228_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4) = box17503_3_gram234_run0 :=
  box17503_3_gram234_run0_eq

private def box17503_3_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram234_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram234_left : Option (Grid 11) := box17503_3_gram234_leftRows.map Grid.ofRows
private theorem box17503_3_gram234_left_eq : splitChild? row17503Orientation.signs box17503_3_gram234_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram234_left := by decide +kernel

private def box17503_3_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram234_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram234_right : Option (Grid 11) := box17503_3_gram234_rightRows.map Grid.ofRows
private theorem box17503_3_gram234_right_eq : splitChild? row17503Orientation.signs box17503_3_gram234_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram234_right := by decide +kernel

private def box17503_3_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram234_left.bind (run row17503Orientation.signs 8 0xa0414031504354a1438153a851a8a28584a1))).map Grid.toRows)
private def box17503_3_gram235_run0 : Option (Grid 11) := box17503_3_gram235_run0Rows.map Grid.ofRows
private theorem box17503_3_gram235_run0_eq : (box17503_3_gram234_left.bind (run row17503Orientation.signs 8 0xa0414031504354a1438153a851a8a28584a1)) = box17503_3_gram235_run0 := by decide +kernel

private def box17503_3_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram235_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram235_run8 : Option (Grid 11) := box17503_3_gram235_run8Rows.map Grid.ofRows
private theorem box17503_3_gram235_run8_eq : (box17503_3_gram235_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram235_run8 := by decide +kernel

private theorem box17503_3_gram235_run : box17503_3_gram234_left.bind (run row17503Orientation.signs 9 0xa0414031504354a1438153a851a8a28584a1) = box17503_3_gram235_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031504354a1438153a851a8a28584a1 box17503_3_gram235_run0_eq (box17503_3_gram235_run8_eq)

private def box17503_3_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram235_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram235_left : Option (Grid 11) := box17503_3_gram235_leftRows.map Grid.ofRows
private theorem box17503_3_gram235_left_eq : splitChild? row17503Orientation.signs box17503_3_gram235_run8 0 0 1 8 (183490397521799) false = box17503_3_gram235_left := by decide +kernel

private def box17503_3_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram235_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram235_right : Option (Grid 11) := box17503_3_gram235_rightRows.map Grid.ofRows
private theorem box17503_3_gram235_right_eq : splitChild? row17503Orientation.signs box17503_3_gram235_run8 0 0 1 8 (183490397521799) true = box17503_3_gram235_right := by decide +kernel

private def box17503_3_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram235_left.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a1a25172518731215075a851a8518771a4938487a175a17481438153a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram236_run0 : Option (Grid 11) := box17503_3_gram236_run0Rows.map Grid.ofRows
private theorem box17503_3_gram236_run0_eq : (box17503_3_gram235_left.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a1a25172518731215075a851a8518771a4938487a175a17481438153a850a8918487a384a1a381a0818031)) = box17503_3_gram236_run0 := by decide +kernel

private def box17503_3_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram236_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a1a25172518731215075a851a8518771a4938487a175a174814381))).map Grid.toRows)
private def box17503_3_gram236_run8 : Option (Grid 11) := box17503_3_gram236_run8Rows.map Grid.ofRows
private theorem box17503_3_gram236_run8_eq : (box17503_3_gram236_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a1a25172518731215075a851a8518771a4938487a175a174814381)) = box17503_3_gram236_run8 := by decide +kernel

private def box17503_3_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram236_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a1a25172518731215075a8))).map Grid.toRows)
private def box17503_3_gram236_run16 : Option (Grid 11) := box17503_3_gram236_run16Rows.map Grid.ofRows
private theorem box17503_3_gram236_run16_eq : (box17503_3_gram236_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a1a25172518731215075a8)) = box17503_3_gram236_run16 := by decide +kernel

private def box17503_3_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram236_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a9859785))).map Grid.toRows)
private def box17503_3_gram236_run24 : Option (Grid 11) := box17503_3_gram236_run24Rows.map Grid.ofRows
private theorem box17503_3_gram236_run24_eq : (box17503_3_gram236_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a9859785)) = box17503_3_gram236_run24 := by decide +kernel

private theorem box17503_3_gram236_run : box17503_3_gram235_left.bind (run row17503Orientation.signs 29 0xa21021a99276a9859785954375a154a1a25172518731215075a851a8518771a4938487a175a17481438153a850a8918487a384a1a381a0818031) = box17503_3_gram236_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a99276a9859785954375a154a1a25172518731215075a851a8518771a4938487a175a17481438153a850a8918487a384a1a381a0818031 box17503_3_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a9859785954375a154a1a25172518731215075a851a8518771a4938487a175a174814381 box17503_3_gram236_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a9859785954375a154a1a25172518731215075a8 box17503_3_gram236_run16_eq (box17503_3_gram236_run24_eq)))

def box17503_3_gram236 : Tree 11 := .close 29 0xa21021a99276a9859785954375a154a1a25172518731215075a851a8518771a4938487a175a17481438153a850a8918487a384a1a381a0818031
private theorem box17503_3_gram236_checked : box17503_3_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram235_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram236_run (by decide +kernel)

private def box17503_3_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram235_right.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a154a193814381a0414031512053a891a851a850a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_3_gram237_run0 : Option (Grid 11) := box17503_3_gram237_run0Rows.map Grid.ofRows
private theorem box17503_3_gram237_run0_eq : (box17503_3_gram235_right.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a154a193814381a0414031512053a891a851a850a884a1a3814381a08184318031)) = box17503_3_gram237_run0 := by decide +kernel

private def box17503_3_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram237_run0.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a154a193814381a0414031512053a891a8))).map Grid.toRows)
private def box17503_3_gram237_run8 : Option (Grid 11) := box17503_3_gram237_run8Rows.map Grid.ofRows
private theorem box17503_3_gram237_run8_eq : (box17503_3_gram237_run0.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a154a193814381a0414031512053a891a8)) = box17503_3_gram237_run8 := by decide +kernel

private def box17503_3_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram237_run8.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a1))).map Grid.toRows)
private def box17503_3_gram237_run16 : Option (Grid 11) := box17503_3_gram237_run16Rows.map Grid.ofRows
private theorem box17503_3_gram237_run16_eq : (box17503_3_gram237_run8.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a1)) = box17503_3_gram237_run16 := by decide +kernel

private def box17503_3_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram237_run16.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a8))).map Grid.toRows)
private def box17503_3_gram237_run24 : Option (Grid 11) := box17503_3_gram237_run24Rows.map Grid.ofRows
private theorem box17503_3_gram237_run24_eq : (box17503_3_gram237_run16.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a8)) = box17503_3_gram237_run24 := by decide +kernel

private def box17503_3_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram237_run24.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a4))).map Grid.toRows)
private def box17503_3_gram237_run32 : Option (Grid 11) := box17503_3_gram237_run32Rows.map Grid.ofRows
private theorem box17503_3_gram237_run32_eq : (box17503_3_gram237_run24.bind (run row17503Orientation.signs 8 0x953292a19381a2513251a94121a05120a210321021a9927697a491a4)) = box17503_3_gram237_run32 := by decide +kernel

private def box17503_3_gram237_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram237_run32.bind (run row17503Orientation.signs 6 0x953292a19381a2513251a941))).map Grid.toRows)
private def box17503_3_gram237_run40 : Option (Grid 11) := box17503_3_gram237_run40Rows.map Grid.ofRows
private theorem box17503_3_gram237_run40_eq : (box17503_3_gram237_run32.bind (run row17503Orientation.signs 6 0x953292a19381a2513251a941)) = box17503_3_gram237_run40 := by decide +kernel

private theorem box17503_3_gram237_run : box17503_3_gram235_right.bind (run row17503Orientation.signs 46 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a154a193814381a0414031512053a891a851a850a884a1a3814381a08184318031) = box17503_3_gram237_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a154a193814381a0414031512053a891a851a850a884a1a3814381a08184318031 box17503_3_gram237_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a154a193814381a0414031512053a891a8 box17503_3_gram237_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a1 box17503_3_gram237_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a8 box17503_3_gram237_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x953292a19381a2513251a94121a05120a210321021a9927697a491a4 box17503_3_gram237_run32_eq (box17503_3_gram237_run40_eq)))))

def box17503_3_gram237 : Tree 11 := .close 46 0x953292a19381a2513251a94121a05120a210321021a9927697a491a474a1a2517251a941a041403121a091a851a850a85198a98571a47453954375a154a193814381a0414031512053a891a851a850a884a1a3814381a08184318031
private theorem box17503_3_gram237_checked : box17503_3_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram235_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram237_run (by decide +kernel)

def box17503_3_gram235 : Tree 11 := .split 9 0xa0414031504354a1438153a851a8a28584a1 1 8 (183490397521799) box17503_3_gram236 box17503_3_gram237
private theorem box17503_3_gram235_checked : box17503_3_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram234_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram235_run box17503_3_gram235_left_eq box17503_3_gram235_right_eq box17503_3_gram236_checked box17503_3_gram237_checked

private def box17503_3_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram234_right.bind (run row17503Orientation.signs 3 0xa03184a1a381))).map Grid.toRows)
private def box17503_3_gram238_run0 : Option (Grid 11) := box17503_3_gram238_run0Rows.map Grid.ofRows
private theorem box17503_3_gram238_run0_eq : (box17503_3_gram234_right.bind (run row17503Orientation.signs 3 0xa03184a1a381)) = box17503_3_gram238_run0 := by decide +kernel

private theorem box17503_3_gram238_run : box17503_3_gram234_right.bind (run row17503Orientation.signs 3 0xa03184a1a381) = box17503_3_gram238_run0 :=
  box17503_3_gram238_run0_eq

private def box17503_3_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram238_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram238_left : Option (Grid 11) := box17503_3_gram238_leftRows.map Grid.ofRows
private theorem box17503_3_gram238_left_eq : splitChild? row17503Orientation.signs box17503_3_gram238_run0 0 0 1 8 (183490397521799) false = box17503_3_gram238_left := by decide +kernel

private def box17503_3_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram238_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram238_right : Option (Grid 11) := box17503_3_gram238_rightRows.map Grid.ofRows
private theorem box17503_3_gram238_right_eq : splitChild? row17503Orientation.signs box17503_3_gram238_run0 0 0 1 8 (183490397521799) true = box17503_3_gram238_right := by decide +kernel

private def box17503_3_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram238_left.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a1a2517251215075a853a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram239_run0 : Option (Grid 11) := box17503_3_gram239_run0Rows.map Grid.ofRows
private theorem box17503_3_gram239_run0_eq : (box17503_3_gram238_left.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a1a2517251215075a853a851a850a89384918487a384a1a3814381a0818031)) = box17503_3_gram239_run0 := by decide +kernel

private def box17503_3_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram239_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a1a2517251215075a853a851a850a8))).map Grid.toRows)
private def box17503_3_gram239_run8 : Option (Grid 11) := box17503_3_gram239_run8Rows.map Grid.ofRows
private theorem box17503_3_gram239_run8_eq : (box17503_3_gram239_run0.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a154a1a2517251215075a853a851a850a8)) = box17503_3_gram239_run8 := by decide +kernel

private def box17503_3_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram239_run8.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a1))).map Grid.toRows)
private def box17503_3_gram239_run16 : Option (Grid 11) := box17503_3_gram239_run16Rows.map Grid.ofRows
private theorem box17503_3_gram239_run16_eq : (box17503_3_gram239_run8.bind (run row17503Orientation.signs 8 0x512021a99276a9859785954387a175a1)) = box17503_3_gram239_run16 := by decide +kernel

private theorem box17503_3_gram239_run : box17503_3_gram238_left.bind (run row17503Orientation.signs 24 0x512021a99276a9859785954387a175a154a1a2517251215075a853a851a850a89384918487a384a1a3814381a0818031) = box17503_3_gram239_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x512021a99276a9859785954387a175a154a1a2517251215075a853a851a850a89384918487a384a1a3814381a0818031 box17503_3_gram239_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a99276a9859785954387a175a154a1a2517251215075a853a851a850a8 box17503_3_gram239_run8_eq (box17503_3_gram239_run16_eq))

def box17503_3_gram239 : Tree 11 := .close 24 0x512021a99276a9859785954387a175a154a1a2517251215075a853a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_3_gram239_checked : box17503_3_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram238_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram239_run (by decide +kernel)

private def box17503_3_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram238_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a851a8a985954375a174a154a174814381512053a851a850a8938487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram240_run0 : Option (Grid 11) := box17503_3_gram240_run0Rows.map Grid.ofRows
private theorem box17503_3_gram240_run0_eq : (box17503_3_gram238_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a851a8a985954375a174a154a174814381512053a851a850a8938487a384a1a3814381a0818031)) = box17503_3_gram240_run0 := by decide +kernel

private def box17503_3_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram240_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a851a8a985954375a174a154a174814381512053a851a8))).map Grid.toRows)
private def box17503_3_gram240_run8 : Option (Grid 11) := box17503_3_gram240_run8Rows.map Grid.ofRows
private theorem box17503_3_gram240_run8_eq : (box17503_3_gram240_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a851a8a985954375a174a154a174814381512053a851a8)) = box17503_3_gram240_run8 := by decide +kernel

private def box17503_3_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram240_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a851a8a9859543))).map Grid.toRows)
private def box17503_3_gram240_run16 : Option (Grid 11) := box17503_3_gram240_run16Rows.map Grid.ofRows
private theorem box17503_3_gram240_run16_eq : (box17503_3_gram240_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94191a851a8a9859543)) = box17503_3_gram240_run16 := by decide +kernel

private def box17503_3_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram240_run16.bind (run row17503Orientation.signs 4 0x512021a9927697a4))).map Grid.toRows)
private def box17503_3_gram240_run24 : Option (Grid 11) := box17503_3_gram240_run24Rows.map Grid.ofRows
private theorem box17503_3_gram240_run24_eq : (box17503_3_gram240_run16.bind (run row17503Orientation.signs 4 0x512021a9927697a4)) = box17503_3_gram240_run24 := by decide +kernel

private theorem box17503_3_gram240_run : box17503_3_gram238_right.bind (run row17503Orientation.signs 28 0x512021a9927697a491a4a2517251a94191a851a8a985954375a174a154a174814381512053a851a850a8938487a384a1a3814381a0818031) = box17503_3_gram240_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x512021a9927697a491a4a2517251a94191a851a8a985954375a174a154a174814381512053a851a850a8938487a384a1a3814381a0818031 box17503_3_gram240_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x512021a9927697a491a4a2517251a94191a851a8a985954375a174a154a174814381512053a851a8 box17503_3_gram240_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x512021a9927697a491a4a2517251a94191a851a8a9859543 box17503_3_gram240_run16_eq (box17503_3_gram240_run24_eq)))

def box17503_3_gram240 : Tree 11 := .close 28 0x512021a9927697a491a4a2517251a94191a851a8a985954375a174a154a174814381512053a851a850a8938487a384a1a3814381a0818031
private theorem box17503_3_gram240_checked : box17503_3_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram238_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram240_run (by decide +kernel)

def box17503_3_gram238 : Tree 11 := .split 3 0xa03184a1a381 1 8 (183490397521799) box17503_3_gram239 box17503_3_gram240
private theorem box17503_3_gram238_checked : box17503_3_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram234_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram238_run box17503_3_gram238_left_eq box17503_3_gram238_right_eq box17503_3_gram239_checked box17503_3_gram240_checked

def box17503_3_gram234 : Tree 11 := .split 4 0x4031438191a451a4 8 10 (-105890682301291) box17503_3_gram235 box17503_3_gram238
private theorem box17503_3_gram234_checked : box17503_3_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram228_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram234_run box17503_3_gram234_left_eq box17503_3_gram234_right_eq box17503_3_gram235_checked box17503_3_gram238_checked

def box17503_3_gram228 : Tree 11 := .split 2 0x51a88431 1 10 (80163107474706) box17503_3_gram229 box17503_3_gram234
private theorem box17503_3_gram228_checked : box17503_3_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram222_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram228_run box17503_3_gram228_left_eq box17503_3_gram228_right_eq box17503_3_gram229_checked box17503_3_gram234_checked

def box17503_3_gram222 : Tree 11 := .split 1 0x75a8 1 8 (171043600849265) box17503_3_gram223 box17503_3_gram228
private theorem box17503_3_gram222_checked : box17503_3_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram196_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram222_run box17503_3_gram222_left_eq box17503_3_gram222_right_eq box17503_3_gram223_checked box17503_3_gram228_checked

def box17503_3_gram196 : Tree 11 := .split 1 0x51a4 8 10 (-118754469714583) box17503_3_gram197 box17503_3_gram222
theorem box17503_3_gram196_checked : box17503_3_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram170_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram196_run box17503_3_gram196_left_eq box17503_3_gram196_right_eq box17503_3_gram197_checked box17503_3_gram222_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
