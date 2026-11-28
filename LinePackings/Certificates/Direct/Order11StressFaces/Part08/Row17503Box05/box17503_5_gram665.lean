module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram665_run : box17503_5_gram664_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram664_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram664_left

private def box17503_5_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram664_left 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram665_left : Option (Grid 11) := box17503_5_gram665_leftRows.map Grid.ofRows
private theorem box17503_5_gram665_left_eq : splitChild? row17503Orientation.signs box17503_5_gram664_left 0 0 8 10 (-120189499548354) false = box17503_5_gram665_left := by decide +kernel

private def box17503_5_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram664_left 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram665_right : Option (Grid 11) := box17503_5_gram665_rightRows.map Grid.ofRows
private theorem box17503_5_gram665_right_eq : splitChild? row17503Orientation.signs box17503_5_gram664_left 0 0 8 10 (-120189499548354) true = box17503_5_gram665_right := by decide +kernel

private def box17503_5_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram665_left.bind (run row17503Orientation.signs 7 0x9031938191a882a5a28591a484a1))).map Grid.toRows)
private def box17503_5_gram666_run0 : Option (Grid 11) := box17503_5_gram666_run0Rows.map Grid.ofRows
private theorem box17503_5_gram666_run0_eq : (box17503_5_gram665_left.bind (run row17503Orientation.signs 7 0x9031938191a882a5a28591a484a1)) = box17503_5_gram666_run0 := by decide +kernel

private theorem box17503_5_gram666_run : box17503_5_gram665_left.bind (run row17503Orientation.signs 7 0x9031938191a882a5a28591a484a1) = box17503_5_gram666_run0 :=
  box17503_5_gram666_run0_eq

private def box17503_5_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram666_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram666_left : Option (Grid 11) := box17503_5_gram666_leftRows.map Grid.ofRows
private theorem box17503_5_gram666_left_eq : splitChild? row17503Orientation.signs box17503_5_gram666_run0 0 0 1 8 (122614586246532) false = box17503_5_gram666_left := by decide +kernel

private def box17503_5_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram666_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram666_right : Option (Grid 11) := box17503_5_gram666_rightRows.map Grid.ofRows
private theorem box17503_5_gram666_right_eq : splitChild? row17503Orientation.signs box17503_5_gram666_run0 0 0 1 8 (122614586246532) true = box17503_5_gram666_right := by decide +kernel

private def box17503_5_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram666_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_5_gram667_run0 : Option (Grid 11) := box17503_5_gram667_run0Rows.map Grid.ofRows
private theorem box17503_5_gram667_run0_eq : (box17503_5_gram666_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_5_gram667_run0 := by decide +kernel

private theorem box17503_5_gram667_run : box17503_5_gram666_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_5_gram667_run0 :=
  box17503_5_gram667_run0_eq

private def box17503_5_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram667_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram667_left : Option (Grid 11) := box17503_5_gram667_leftRows.map Grid.ofRows
private theorem box17503_5_gram667_left_eq : splitChild? row17503Orientation.signs box17503_5_gram667_run0 0 0 1 10 (158493211937338) false = box17503_5_gram667_left := by decide +kernel

private def box17503_5_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram667_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram667_right : Option (Grid 11) := box17503_5_gram667_rightRows.map Grid.ofRows
private theorem box17503_5_gram667_right_eq : splitChild? row17503Orientation.signs box17503_5_gram667_run0 0 0 1 10 (158493211937338) true = box17503_5_gram667_right := by decide +kernel

private def box17503_5_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram667_left.bind (run row17503Orientation.signs 8 0x504354a1438153a851a851a484a1a381))).map Grid.toRows)
private def box17503_5_gram668_run0 : Option (Grid 11) := box17503_5_gram668_run0Rows.map Grid.ofRows
private theorem box17503_5_gram668_run0_eq : (box17503_5_gram667_left.bind (run row17503Orientation.signs 8 0x504354a1438153a851a851a484a1a381)) = box17503_5_gram668_run0 := by decide +kernel

private theorem box17503_5_gram668_run : box17503_5_gram667_left.bind (run row17503Orientation.signs 8 0x504354a1438153a851a851a484a1a381) = box17503_5_gram668_run0 :=
  box17503_5_gram668_run0_eq

private def box17503_5_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram668_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram668_left : Option (Grid 11) := box17503_5_gram668_leftRows.map Grid.ofRows
private theorem box17503_5_gram668_left_eq : splitChild? row17503Orientation.signs box17503_5_gram668_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram668_left := by decide +kernel

private def box17503_5_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram668_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram668_right : Option (Grid 11) := box17503_5_gram668_rightRows.map Grid.ofRows
private theorem box17503_5_gram668_right_eq : splitChild? row17503Orientation.signs box17503_5_gram668_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram668_right := by decide +kernel

private def box17503_5_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram668_left.bind (run row17503Orientation.signs 8 0x80929082905292a182312130321032a921a950a8a285954393819081a9418231321053a891a4a371a941218091a882a591a4718387a1a081a980))).map Grid.toRows)
private def box17503_5_gram669_run0 : Option (Grid 11) := box17503_5_gram669_run0Rows.map Grid.ofRows
private theorem box17503_5_gram669_run0_eq : (box17503_5_gram668_left.bind (run row17503Orientation.signs 8 0x80929082905292a182312130321032a921a950a8a285954393819081a9418231321053a891a4a371a941218091a882a591a4718387a1a081a980)) = box17503_5_gram669_run0 := by decide +kernel

private def box17503_5_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram669_run0.bind (run row17503Orientation.signs 8 0x80929082905292a182312130321032a921a950a8a285954393819081a9418231321053a891a4a371a941))).map Grid.toRows)
private def box17503_5_gram669_run8 : Option (Grid 11) := box17503_5_gram669_run8Rows.map Grid.ofRows
private theorem box17503_5_gram669_run8_eq : (box17503_5_gram669_run0.bind (run row17503Orientation.signs 8 0x80929082905292a182312130321032a921a950a8a285954393819081a9418231321053a891a4a371a941)) = box17503_5_gram669_run8 := by decide +kernel

private def box17503_5_gram669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram669_run8.bind (run row17503Orientation.signs 8 0x80929082905292a182312130321032a921a950a8a28595439381))).map Grid.toRows)
private def box17503_5_gram669_run16 : Option (Grid 11) := box17503_5_gram669_run16Rows.map Grid.ofRows
private theorem box17503_5_gram669_run16_eq : (box17503_5_gram669_run8.bind (run row17503Orientation.signs 8 0x80929082905292a182312130321032a921a950a8a28595439381)) = box17503_5_gram669_run16 := by decide +kernel

private def box17503_5_gram669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram669_run16.bind (run row17503Orientation.signs 5 0x80929082905292a18231))).map Grid.toRows)
private def box17503_5_gram669_run24 : Option (Grid 11) := box17503_5_gram669_run24Rows.map Grid.ofRows
private theorem box17503_5_gram669_run24_eq : (box17503_5_gram669_run16.bind (run row17503Orientation.signs 5 0x80929082905292a18231)) = box17503_5_gram669_run24 := by decide +kernel

private theorem box17503_5_gram669_run : box17503_5_gram668_left.bind (run row17503Orientation.signs 29 0x80929082905292a182312130321032a921a950a8a285954393819081a9418231321053a891a4a371a941218091a882a591a4718387a1a081a980) = box17503_5_gram669_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x80929082905292a182312130321032a921a950a8a285954393819081a9418231321053a891a4a371a941218091a882a591a4718387a1a081a980 box17503_5_gram669_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x80929082905292a182312130321032a921a950a8a285954393819081a9418231321053a891a4a371a941 box17503_5_gram669_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x80929082905292a182312130321032a921a950a8a28595439381 box17503_5_gram669_run16_eq (box17503_5_gram669_run24_eq)))

def box17503_5_gram669 : Tree 11 := .close 29 0x80929082905292a182312130321032a921a950a8a285954393819081a9418231321053a891a4a371a941218091a882a591a4718387a1a081a980
private theorem box17503_5_gram669_checked : box17503_5_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram668_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram669_run (by decide +kernel)

private def box17503_5_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram668_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_5_gram670_run0 : Option (Grid 11) := box17503_5_gram670_run0Rows.map Grid.ofRows
private theorem box17503_5_gram670_run0_eq : (box17503_5_gram668_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_5_gram670_run0 := by decide +kernel

private theorem box17503_5_gram670_run : box17503_5_gram668_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_5_gram670_run0 :=
  box17503_5_gram670_run0_eq

private def box17503_5_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram670_run0 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram670_left : Option (Grid 11) := box17503_5_gram670_leftRows.map Grid.ofRows
private theorem box17503_5_gram670_left_eq : splitChild? row17503Orientation.signs box17503_5_gram670_run0 0 0 1 8 (110250863233233) false = box17503_5_gram670_left := by decide +kernel

private def box17503_5_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram670_run0 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram670_right : Option (Grid 11) := box17503_5_gram670_rightRows.map Grid.ofRows
private theorem box17503_5_gram670_right_eq : splitChild? row17503Orientation.signs box17503_5_gram670_run0 0 0 1 8 (110250863233233) true = box17503_5_gram670_right := by decide +kernel

private def box17503_5_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram670_left.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a19381438182a0a25051a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram671_run0 : Option (Grid 11) := box17503_5_gram671_run0Rows.map Grid.ofRows
private theorem box17503_5_gram671_run0_eq : (box17503_5_gram670_left.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a19381438182a0a25051a850a891a484a1a981a381a0818031)) = box17503_5_gram671_run0 := by decide +kernel

private def box17503_5_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram671_run0.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a19381438182a0a250))).map Grid.toRows)
private def box17503_5_gram671_run8 : Option (Grid 11) := box17503_5_gram671_run8Rows.map Grid.ofRows
private theorem box17503_5_gram671_run8_eq : (box17503_5_gram671_run0.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a19381438182a0a250)) = box17503_5_gram671_run8 := by decide +kernel

private def box17503_5_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram671_run8.bind (run row17503Orientation.signs 4 0x312032a92198a285))).map Grid.toRows)
private def box17503_5_gram671_run16 : Option (Grid 11) := box17503_5_gram671_run16Rows.map Grid.ofRows
private theorem box17503_5_gram671_run16_eq : (box17503_5_gram671_run8.bind (run row17503Orientation.signs 4 0x312032a92198a285)) = box17503_5_gram671_run16 := by decide +kernel

private theorem box17503_5_gram671_run : box17503_5_gram670_left.bind (run row17503Orientation.signs 20 0x312032a92198a2859285a943954354a19381438182a0a25051a850a891a484a1a981a381a0818031) = box17503_5_gram671_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a92198a2859285a943954354a19381438182a0a25051a850a891a484a1a981a381a0818031 box17503_5_gram671_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a92198a2859285a943954354a19381438182a0a250 box17503_5_gram671_run8_eq (box17503_5_gram671_run16_eq))

def box17503_5_gram671 : Tree 11 := .close 20 0x312032a92198a2859285a943954354a19381438182a0a25051a850a891a484a1a981a381a0818031
private theorem box17503_5_gram671_checked : box17503_5_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram670_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram671_run (by decide +kernel)

private def box17503_5_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram670_right.bind (run row17503Orientation.signs 8 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1a981938143814081425153a891a851a850a891a451a454a384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram672_run0 : Option (Grid 11) := box17503_5_gram672_run0Rows.map Grid.ofRows
private theorem box17503_5_gram672_run0_eq : (box17503_5_gram670_right.bind (run row17503Orientation.signs 8 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1a981938143814081425153a891a851a850a891a451a454a384a1a381a0818031)) = box17503_5_gram672_run0 := by decide +kernel

private def box17503_5_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram672_run0.bind (run row17503Orientation.signs 8 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1a981938143814081425153a891a851a8))).map Grid.toRows)
private def box17503_5_gram672_run8 : Option (Grid 11) := box17503_5_gram672_run8Rows.map Grid.ofRows
private theorem box17503_5_gram672_run8_eq : (box17503_5_gram672_run0.bind (run row17503Orientation.signs 8 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1a981938143814081425153a891a851a8)) = box17503_5_gram672_run8 := by decide +kernel

private def box17503_5_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram672_run8.bind (run row17503Orientation.signs 8 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1))).map Grid.toRows)
private def box17503_5_gram672_run16 : Option (Grid 11) := box17503_5_gram672_run16Rows.map Grid.ofRows
private theorem box17503_5_gram672_run16_eq : (box17503_5_gram672_run8.bind (run row17503Orientation.signs 8 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1)) = box17503_5_gram672_run16 := by decide +kernel

private def box17503_5_gram672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram672_run16.bind (run row17503Orientation.signs 8 0x928092408240842042968254905292a19081a251648042802180))).map Grid.toRows)
private def box17503_5_gram672_run24 : Option (Grid 11) := box17503_5_gram672_run24Rows.map Grid.ofRows
private theorem box17503_5_gram672_run24_eq : (box17503_5_gram672_run16.bind (run row17503Orientation.signs 8 0x928092408240842042968254905292a19081a251648042802180)) = box17503_5_gram672_run24 := by decide +kernel

private def box17503_5_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram672_run24.bind (run row17503Orientation.signs 5 0x92809240824084204296))).map Grid.toRows)
private def box17503_5_gram672_run32 : Option (Grid 11) := box17503_5_gram672_run32Rows.map Grid.ofRows
private theorem box17503_5_gram672_run32_eq : (box17503_5_gram672_run24.bind (run row17503Orientation.signs 5 0x92809240824084204296)) = box17503_5_gram672_run32 := by decide +kernel

private theorem box17503_5_gram672_run : box17503_5_gram670_right.bind (run row17503Orientation.signs 37 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1a981938143814081425153a891a851a850a891a451a454a384a1a381a0818031) = box17503_5_gram672_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1a981938143814081425153a891a851a850a891a451a454a384a1a381a0818031 box17503_5_gram672_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1a981938143814081425153a891a851a8 box17503_5_gram672_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1 box17503_5_gram672_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x928092408240842042968254905292a19081a251648042802180 box17503_5_gram672_run24_eq (box17503_5_gram672_run32_eq))))

def box17503_5_gram672 : Tree 11 := .close 37 0x928092408240842042968254905292a19081a2516480428021802150519891a44253a9439543605254a1a981938143814081425153a891a851a850a891a451a454a384a1a381a0818031
private theorem box17503_5_gram672_checked : box17503_5_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram670_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram672_run (by decide +kernel)

def box17503_5_gram670 : Tree 11 := .split 3 0xa041408184a1 1 8 (110250863233233) box17503_5_gram671 box17503_5_gram672
private theorem box17503_5_gram670_checked : box17503_5_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram668_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram670_run box17503_5_gram670_left_eq box17503_5_gram670_right_eq box17503_5_gram671_checked box17503_5_gram672_checked

def box17503_5_gram668 : Tree 11 := .split 8 0x504354a1438153a851a851a484a1a381 8 10 (-132957403678016) box17503_5_gram669 box17503_5_gram670
private theorem box17503_5_gram668_checked : box17503_5_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram667_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram668_run box17503_5_gram668_left_eq box17503_5_gram668_right_eq box17503_5_gram669_checked box17503_5_gram670_checked

private def box17503_5_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram667_right.bind (run row17503Orientation.signs 8 0x9081519891a4619495a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_5_gram673_run0 : Option (Grid 11) := box17503_5_gram673_run0Rows.map Grid.ofRows
private theorem box17503_5_gram673_run0_eq : (box17503_5_gram667_right.bind (run row17503Orientation.signs 8 0x9081519891a4619495a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081)) = box17503_5_gram673_run0 := by decide +kernel

private def box17503_5_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram673_run0.bind (run row17503Orientation.signs 8 0x9081519891a4619495a3504354a193814381a371a94153a891a8))).map Grid.toRows)
private def box17503_5_gram673_run8 : Option (Grid 11) := box17503_5_gram673_run8Rows.map Grid.ofRows
private theorem box17503_5_gram673_run8_eq : (box17503_5_gram673_run0.bind (run row17503Orientation.signs 8 0x9081519891a4619495a3504354a193814381a371a94153a891a8)) = box17503_5_gram673_run8 := by decide +kernel

private def box17503_5_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram673_run8.bind (run row17503Orientation.signs 5 0x9081519891a4619495a3))).map Grid.toRows)
private def box17503_5_gram673_run16 : Option (Grid 11) := box17503_5_gram673_run16Rows.map Grid.ofRows
private theorem box17503_5_gram673_run16_eq : (box17503_5_gram673_run8.bind (run row17503Orientation.signs 5 0x9081519891a4619495a3)) = box17503_5_gram673_run16 := by decide +kernel

private theorem box17503_5_gram673_run : box17503_5_gram667_right.bind (run row17503Orientation.signs 21 0x9081519891a4619495a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081) = box17503_5_gram673_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9081519891a4619495a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081 box17503_5_gram673_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9081519891a4619495a3504354a193814381a371a94153a891a8 box17503_5_gram673_run8_eq (box17503_5_gram673_run16_eq))

private def box17503_5_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram673_run16 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram673_left : Option (Grid 11) := box17503_5_gram673_leftRows.map Grid.ofRows
private theorem box17503_5_gram673_left_eq : splitChild? row17503Orientation.signs box17503_5_gram673_run16 0 0 8 10 (-132957403678016) false = box17503_5_gram673_left := by decide +kernel

private def box17503_5_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram673_run16 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram673_right : Option (Grid 11) := box17503_5_gram673_rightRows.map Grid.ofRows
private theorem box17503_5_gram673_right_eq : splitChild? row17503Orientation.signs box17503_5_gram673_run16 0 0 8 10 (-132957403678016) true = box17503_5_gram673_right := by decide +kernel

private def box17503_5_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram673_left.bind (run row17503Orientation.signs 8 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a9416480218075a853a891a851a850a8a09886a782a5a28591a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_5_gram674_run0 : Option (Grid 11) := box17503_5_gram674_run0Rows.map Grid.ofRows
private theorem box17503_5_gram674_run0_eq : (box17503_5_gram673_left.bind (run row17503Orientation.signs 8 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a9416480218075a853a891a851a850a8a09886a782a5a28591a4718387a184a1a981a381a081)) = box17503_5_gram674_run0 := by decide +kernel

private def box17503_5_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram674_run0.bind (run row17503Orientation.signs 8 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a9416480218075a853a891a851a850a8a09886a782a5))).map Grid.toRows)
private def box17503_5_gram674_run8 : Option (Grid 11) := box17503_5_gram674_run8Rows.map Grid.ofRows
private theorem box17503_5_gram674_run8_eq : (box17503_5_gram674_run0.bind (run row17503Orientation.signs 8 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a9416480218075a853a891a851a850a8a09886a782a5)) = box17503_5_gram674_run8 := by decide +kernel

private def box17503_5_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram674_run8.bind (run row17503Orientation.signs 8 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a94164802180))).map Grid.toRows)
private def box17503_5_gram674_run16 : Option (Grid 11) := box17503_5_gram674_run16Rows.map Grid.ofRows
private theorem box17503_5_gram674_run16_eq : (box17503_5_gram674_run8.bind (run row17503Orientation.signs 8 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a94164802180)) = box17503_5_gram674_run16 := by decide +kernel

private def box17503_5_gram674_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram674_run16.bind (run row17503Orientation.signs 8 0x927197617261725121306120321032a921a991a461946084a253605292a1))).map Grid.toRows)
private def box17503_5_gram674_run24 : Option (Grid 11) := box17503_5_gram674_run24Rows.map Grid.ofRows
private theorem box17503_5_gram674_run24_eq : (box17503_5_gram674_run16.bind (run row17503Orientation.signs 8 0x927197617261725121306120321032a921a991a461946084a253605292a1)) = box17503_5_gram674_run24 := by decide +kernel

private def box17503_5_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram674_run24.bind (run row17503Orientation.signs 7 0x9271976172617251213061203210))).map Grid.toRows)
private def box17503_5_gram674_run32 : Option (Grid 11) := box17503_5_gram674_run32Rows.map Grid.ofRows
private theorem box17503_5_gram674_run32_eq : (box17503_5_gram674_run24.bind (run row17503Orientation.signs 7 0x9271976172617251213061203210)) = box17503_5_gram674_run32 := by decide +kernel

private theorem box17503_5_gram674_run : box17503_5_gram673_left.bind (run row17503Orientation.signs 39 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a9416480218075a853a891a851a850a8a09886a782a5a28591a4718387a184a1a981a381a081) = box17503_5_gram674_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a9416480218075a853a891a851a850a8a09886a782a5a28591a4718387a184a1a981a381a081 box17503_5_gram674_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a9416480218075a853a891a851a850a8a09886a782a5 box17503_5_gram674_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a94164802180 box17503_5_gram674_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x927197617261725121306120321032a921a991a461946084a253605292a1 box17503_5_gram674_run24_eq (box17503_5_gram674_run32_eq))))

def box17503_5_gram674 : Tree 11 := .close 39 0x927197617261725121306120321032a921a991a461946084a253605292a18491978193818671a371a9416480218075a853a891a851a850a8a09886a782a5a28591a4718387a184a1a981a381a081
private theorem box17503_5_gram674_checked : box17503_5_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram673_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram674_run (by decide +kernel)

private def box17503_5_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram673_right.bind (run row17503Orientation.signs 8 0x42515198954354a151989543605254a1938153a891a851a850a8))).map Grid.toRows)
private def box17503_5_gram675_run0 : Option (Grid 11) := box17503_5_gram675_run0Rows.map Grid.ofRows
private theorem box17503_5_gram675_run0_eq : (box17503_5_gram673_right.bind (run row17503Orientation.signs 8 0x42515198954354a151989543605254a1938153a891a851a850a8)) = box17503_5_gram675_run0 := by decide +kernel

private def box17503_5_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram675_run0.bind (run row17503Orientation.signs 5 0x42515198954354a15198))).map Grid.toRows)
private def box17503_5_gram675_run8 : Option (Grid 11) := box17503_5_gram675_run8Rows.map Grid.ofRows
private theorem box17503_5_gram675_run8_eq : (box17503_5_gram675_run0.bind (run row17503Orientation.signs 5 0x42515198954354a15198)) = box17503_5_gram675_run8 := by decide +kernel

private theorem box17503_5_gram675_run : box17503_5_gram673_right.bind (run row17503Orientation.signs 13 0x42515198954354a151989543605254a1938153a891a851a850a8) = box17503_5_gram675_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x42515198954354a151989543605254a1938153a891a851a850a8 box17503_5_gram675_run0_eq (box17503_5_gram675_run8_eq)

private def box17503_5_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram675_run8 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram675_left : Option (Grid 11) := box17503_5_gram675_leftRows.map Grid.ofRows
private theorem box17503_5_gram675_left_eq : splitChild? row17503Orientation.signs box17503_5_gram675_run8 0 0 1 8 (110250863233233) false = box17503_5_gram675_left := by decide +kernel

private def box17503_5_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram675_run8 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram675_right : Option (Grid 11) := box17503_5_gram675_rightRows.map Grid.ofRows
private theorem box17503_5_gram675_right_eq : splitChild? row17503Orientation.signs box17503_5_gram675_run8 0 0 1 8 (110250863233233) true = box17503_5_gram675_right := by decide +kernel

private def box17503_5_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram675_left.bind (run row17503Orientation.signs 8 0x932192802180824032408420429682a5a253905292a1a98190814081a2516480428021805198425384a14381408186718031))).map Grid.toRows)
private def box17503_5_gram676_run0 : Option (Grid 11) := box17503_5_gram676_run0Rows.map Grid.ofRows
private theorem box17503_5_gram676_run0_eq : (box17503_5_gram675_left.bind (run row17503Orientation.signs 8 0x932192802180824032408420429682a5a253905292a1a98190814081a2516480428021805198425384a14381408186718031)) = box17503_5_gram676_run0 := by decide +kernel

private def box17503_5_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram676_run0.bind (run row17503Orientation.signs 8 0x932192802180824032408420429682a5a253905292a1a98190814081a25164804280))).map Grid.toRows)
private def box17503_5_gram676_run8 : Option (Grid 11) := box17503_5_gram676_run8Rows.map Grid.ofRows
private theorem box17503_5_gram676_run8_eq : (box17503_5_gram676_run0.bind (run row17503Orientation.signs 8 0x932192802180824032408420429682a5a253905292a1a98190814081a25164804280)) = box17503_5_gram676_run8 := by decide +kernel

private def box17503_5_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram676_run8.bind (run row17503Orientation.signs 8 0x932192802180824032408420429682a5a253))).map Grid.toRows)
private def box17503_5_gram676_run16 : Option (Grid 11) := box17503_5_gram676_run16Rows.map Grid.ofRows
private theorem box17503_5_gram676_run16_eq : (box17503_5_gram676_run8.bind (run row17503Orientation.signs 8 0x932192802180824032408420429682a5a253)) = box17503_5_gram676_run16 := by decide +kernel

private def box17503_5_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram676_run16.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_5_gram676_run24 : Option (Grid 11) := box17503_5_gram676_run24Rows.map Grid.ofRows
private theorem box17503_5_gram676_run24_eq : (box17503_5_gram676_run16.bind (run row17503Orientation.signs 1 0x9321)) = box17503_5_gram676_run24 := by decide +kernel

private theorem box17503_5_gram676_run : box17503_5_gram675_left.bind (run row17503Orientation.signs 25 0x932192802180824032408420429682a5a253905292a1a98190814081a2516480428021805198425384a14381408186718031) = box17503_5_gram676_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x932192802180824032408420429682a5a253905292a1a98190814081a2516480428021805198425384a14381408186718031 box17503_5_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x932192802180824032408420429682a5a253905292a1a98190814081a25164804280 box17503_5_gram676_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x932192802180824032408420429682a5a253 box17503_5_gram676_run16_eq (box17503_5_gram676_run24_eq)))

def box17503_5_gram676 : Tree 11 := .close 25 0x932192802180824032408420429682a5a253905292a1a98190814081a2516480428021805198425384a14381408186718031
private theorem box17503_5_gram676_checked : box17503_5_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram675_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram676_run (by decide +kernel)

private def box17503_5_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram675_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2539381a94153a891a891a4a981a381))).map Grid.toRows)
private def box17503_5_gram677_run0 : Option (Grid 11) := box17503_5_gram677_run0Rows.map Grid.ofRows
private theorem box17503_5_gram677_run0_eq : (box17503_5_gram675_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2539381a94153a891a891a4a981a381)) = box17503_5_gram677_run0 := by decide +kernel

private def box17503_5_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram677_run0.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_5_gram677_run8 : Option (Grid 11) := box17503_5_gram677_run8Rows.map Grid.ofRows
private theorem box17503_5_gram677_run8_eq : (box17503_5_gram677_run0.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_5_gram677_run8 := by decide +kernel

private theorem box17503_5_gram677_run : box17503_5_gram675_right.bind (run row17503Orientation.signs 11 0x312032a921a9a2539381a94153a891a891a4a981a381) = box17503_5_gram677_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x312032a921a9a2539381a94153a891a891a4a981a381 box17503_5_gram677_run0_eq (box17503_5_gram677_run8_eq)

def box17503_5_gram677 : Tree 11 := .close 11 0x312032a921a9a2539381a94153a891a891a4a981a381
private theorem box17503_5_gram677_checked : box17503_5_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram675_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram677_run (by decide +kernel)

def box17503_5_gram675 : Tree 11 := .split 13 0x42515198954354a151989543605254a1938153a891a851a850a8 1 8 (110250863233233) box17503_5_gram676 box17503_5_gram677
private theorem box17503_5_gram675_checked : box17503_5_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram673_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram675_run box17503_5_gram675_left_eq box17503_5_gram675_right_eq box17503_5_gram676_checked box17503_5_gram677_checked

def box17503_5_gram673 : Tree 11 := .split 21 0x9081519891a4619495a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081 8 10 (-132957403678016) box17503_5_gram674 box17503_5_gram675
private theorem box17503_5_gram673_checked : box17503_5_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram667_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram673_run box17503_5_gram673_left_eq box17503_5_gram673_right_eq box17503_5_gram674_checked box17503_5_gram675_checked

def box17503_5_gram667 : Tree 11 := .split 2 0x40818031 1 10 (158493211937338) box17503_5_gram668 box17503_5_gram673
private theorem box17503_5_gram667_checked : box17503_5_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram666_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram667_run box17503_5_gram667_left_eq box17503_5_gram667_right_eq box17503_5_gram668_checked box17503_5_gram673_checked

private def box17503_5_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram666_right.bind (run row17503Orientation.signs 8 0x5198619495a39381438164a953a891a48491a371a94175a891a891a4718387a184a190a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram678_run0 : Option (Grid 11) := box17503_5_gram678_run0Rows.map Grid.ofRows
private theorem box17503_5_gram678_run0_eq : (box17503_5_gram666_right.bind (run row17503Orientation.signs 8 0x5198619495a39381438164a953a891a48491a371a94175a891a891a4718387a184a190a1a981a0818031)) = box17503_5_gram678_run0 := by decide +kernel

private def box17503_5_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram678_run0.bind (run row17503Orientation.signs 8 0x5198619495a39381438164a953a891a48491a371a94175a891a8))).map Grid.toRows)
private def box17503_5_gram678_run8 : Option (Grid 11) := box17503_5_gram678_run8Rows.map Grid.ofRows
private theorem box17503_5_gram678_run8_eq : (box17503_5_gram678_run0.bind (run row17503Orientation.signs 8 0x5198619495a39381438164a953a891a48491a371a94175a891a8)) = box17503_5_gram678_run8 := by decide +kernel

private def box17503_5_gram678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram678_run8.bind (run row17503Orientation.signs 5 0x5198619495a393814381))).map Grid.toRows)
private def box17503_5_gram678_run16 : Option (Grid 11) := box17503_5_gram678_run16Rows.map Grid.ofRows
private theorem box17503_5_gram678_run16_eq : (box17503_5_gram678_run8.bind (run row17503Orientation.signs 5 0x5198619495a393814381)) = box17503_5_gram678_run16 := by decide +kernel

private theorem box17503_5_gram678_run : box17503_5_gram666_right.bind (run row17503Orientation.signs 21 0x5198619495a39381438164a953a891a48491a371a94175a891a891a4718387a184a190a1a981a0818031) = box17503_5_gram678_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x5198619495a39381438164a953a891a48491a371a94175a891a891a4718387a184a190a1a981a0818031 box17503_5_gram678_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x5198619495a39381438164a953a891a48491a371a94175a891a8 box17503_5_gram678_run8_eq (box17503_5_gram678_run16_eq))

private def box17503_5_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram678_run16 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram678_left : Option (Grid 11) := box17503_5_gram678_leftRows.map Grid.ofRows
private theorem box17503_5_gram678_left_eq : splitChild? row17503Orientation.signs box17503_5_gram678_run16 0 0 1 10 (158493211937338) false = box17503_5_gram678_left := by decide +kernel

private def box17503_5_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram678_run16 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram678_right : Option (Grid 11) := box17503_5_gram678_rightRows.map Grid.ofRows
private theorem box17503_5_gram678_right_eq : splitChild? row17503Orientation.signs box17503_5_gram678_run16 0 0 1 10 (158493211937338) true = box17503_5_gram678_right := by decide +kernel

private def box17503_5_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram678_left.bind (run row17503Orientation.signs 8 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1849143818671703164a953a8519891a47183504387a184a154a140a1a371a941))).map Grid.toRows)
private def box17503_5_gram679_run0 : Option (Grid 11) := box17503_5_gram679_run0Rows.map Grid.ofRows
private theorem box17503_5_gram679_run0_eq : (box17503_5_gram678_left.bind (run row17503Orientation.signs 8 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1849143818671703164a953a8519891a47183504387a184a154a140a1a371a941)) = box17503_5_gram679_run0 := by decide +kernel

private def box17503_5_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram679_run0.bind (run row17503Orientation.signs 8 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1849143818671703164a953a8519891a4))).map Grid.toRows)
private def box17503_5_gram679_run8 : Option (Grid 11) := box17503_5_gram679_run8Rows.map Grid.ofRows
private theorem box17503_5_gram679_run8_eq : (box17503_5_gram679_run0.bind (run row17503Orientation.signs 8 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1849143818671703164a953a8519891a4)) = box17503_5_gram679_run8 := by decide +kernel

private def box17503_5_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram679_run8.bind (run row17503Orientation.signs 8 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1))).map Grid.toRows)
private def box17503_5_gram679_run16 : Option (Grid 11) := box17503_5_gram679_run16Rows.map Grid.ofRows
private theorem box17503_5_gram679_run16_eq : (box17503_5_gram679_run8.bind (run row17503Orientation.signs 8 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1)) = box17503_5_gram679_run16 := by decide +kernel

private def box17503_5_gram679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram679_run16.bind (run row17503Orientation.signs 8 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480))).map Grid.toRows)
private def box17503_5_gram679_run24 : Option (Grid 11) := box17503_5_gram679_run24Rows.map Grid.ofRows
private theorem box17503_5_gram679_run24_eq : (box17503_5_gram679_run16.bind (run row17503Orientation.signs 8 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480)) = box17503_5_gram679_run24 := by decide +kernel

private def box17503_5_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram679_run24.bind (run row17503Orientation.signs 8 0x9076609460849062605265718690648061209276907661946084))).map Grid.toRows)
private def box17503_5_gram679_run32 : Option (Grid 11) := box17503_5_gram679_run32Rows.map Grid.ofRows
private theorem box17503_5_gram679_run32_eq : (box17503_5_gram679_run24.bind (run row17503Orientation.signs 8 0x9076609460849062605265718690648061209276907661946084)) = box17503_5_gram679_run32 := by decide +kernel

private def box17503_5_gram679_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram679_run32.bind (run row17503Orientation.signs 5 0x90766094608490626052))).map Grid.toRows)
private def box17503_5_gram679_run40 : Option (Grid 11) := box17503_5_gram679_run40Rows.map Grid.ofRows
private theorem box17503_5_gram679_run40_eq : (box17503_5_gram679_run32.bind (run row17503Orientation.signs 5 0x90766094608490626052)) = box17503_5_gram679_run40 := by decide +kernel

private theorem box17503_5_gram679_run : box17503_5_gram678_left.bind (run row17503Orientation.signs 45 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1849143818671703164a953a8519891a47183504387a184a154a140a1a371a941) = box17503_5_gram679_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1849143818671703164a953a8519891a47183504387a184a154a140a1a371a941 box17503_5_gram679_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1849143818671703164a953a8519891a4 box17503_5_gram679_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1 box17503_5_gram679_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480 box17503_5_gram679_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9076609460849062605265718690648061209276907661946084 box17503_5_gram679_run32_eq (box17503_5_gram679_run40_eq)))))

def box17503_5_gram679 : Tree 11 := .close 45 0x907660946084906260526571869064806120927690766194608450436052438190818671657172516480612061945043605297a175a154a192a1849143818671703164a953a8519891a47183504387a184a154a140a1a371a941
private theorem box17503_5_gram679_checked : box17503_5_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram678_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram679_run (by decide +kernel)

private def box17503_5_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram678_right.bind (run row17503Orientation.signs 8 0x4291927172614280218082404230213061a942968295329591a4619495a392a3425384914391978193814251a941648053a891a886a791a4605287a184a154a150a140a1a981a081a371))).map Grid.toRows)
private def box17503_5_gram680_run0 : Option (Grid 11) := box17503_5_gram680_run0Rows.map Grid.ofRows
private theorem box17503_5_gram680_run0_eq : (box17503_5_gram678_right.bind (run row17503Orientation.signs 8 0x4291927172614280218082404230213061a942968295329591a4619495a392a3425384914391978193814251a941648053a891a886a791a4605287a184a154a150a140a1a981a081a371)) = box17503_5_gram680_run0 := by decide +kernel

private def box17503_5_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram680_run0.bind (run row17503Orientation.signs 8 0x4291927172614280218082404230213061a942968295329591a4619495a392a3425384914391978193814251a941648053a891a886a791a46052))).map Grid.toRows)
private def box17503_5_gram680_run8 : Option (Grid 11) := box17503_5_gram680_run8Rows.map Grid.ofRows
private theorem box17503_5_gram680_run8_eq : (box17503_5_gram680_run0.bind (run row17503Orientation.signs 8 0x4291927172614280218082404230213061a942968295329591a4619495a392a3425384914391978193814251a941648053a891a886a791a46052)) = box17503_5_gram680_run8 := by decide +kernel

private def box17503_5_gram680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram680_run8.bind (run row17503Orientation.signs 8 0x4291927172614280218082404230213061a942968295329591a4619495a392a342538491439197819381))).map Grid.toRows)
private def box17503_5_gram680_run16 : Option (Grid 11) := box17503_5_gram680_run16Rows.map Grid.ofRows
private theorem box17503_5_gram680_run16_eq : (box17503_5_gram680_run8.bind (run row17503Orientation.signs 8 0x4291927172614280218082404230213061a942968295329591a4619495a392a342538491439197819381)) = box17503_5_gram680_run16 := by decide +kernel

private def box17503_5_gram680_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram680_run16.bind (run row17503Orientation.signs 8 0x4291927172614280218082404230213061a942968295329591a4))).map Grid.toRows)
private def box17503_5_gram680_run24 : Option (Grid 11) := box17503_5_gram680_run24Rows.map Grid.ofRows
private theorem box17503_5_gram680_run24_eq : (box17503_5_gram680_run16.bind (run row17503Orientation.signs 8 0x4291927172614280218082404230213061a942968295329591a4)) = box17503_5_gram680_run24 := by decide +kernel

private def box17503_5_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram680_run24.bind (run row17503Orientation.signs 5 0x42919271726142802180))).map Grid.toRows)
private def box17503_5_gram680_run32 : Option (Grid 11) := box17503_5_gram680_run32Rows.map Grid.ofRows
private theorem box17503_5_gram680_run32_eq : (box17503_5_gram680_run24.bind (run row17503Orientation.signs 5 0x42919271726142802180)) = box17503_5_gram680_run32 := by decide +kernel

private theorem box17503_5_gram680_run : box17503_5_gram678_right.bind (run row17503Orientation.signs 37 0x4291927172614280218082404230213061a942968295329591a4619495a392a3425384914391978193814251a941648053a891a886a791a4605287a184a154a150a140a1a981a081a371) = box17503_5_gram680_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x4291927172614280218082404230213061a942968295329591a4619495a392a3425384914391978193814251a941648053a891a886a791a4605287a184a154a150a140a1a981a081a371 box17503_5_gram680_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x4291927172614280218082404230213061a942968295329591a4619495a392a3425384914391978193814251a941648053a891a886a791a46052 box17503_5_gram680_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x4291927172614280218082404230213061a942968295329591a4619495a392a342538491439197819381 box17503_5_gram680_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x4291927172614280218082404230213061a942968295329591a4 box17503_5_gram680_run24_eq (box17503_5_gram680_run32_eq))))

def box17503_5_gram680 : Tree 11 := .close 37 0x4291927172614280218082404230213061a942968295329591a4619495a392a3425384914391978193814251a941648053a891a886a791a4605287a184a154a150a140a1a981a081a371
private theorem box17503_5_gram680_checked : box17503_5_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram678_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram680_run (by decide +kernel)

def box17503_5_gram678 : Tree 11 := .split 21 0x5198619495a39381438164a953a891a48491a371a94175a891a891a4718387a184a190a1a981a0818031 1 10 (158493211937338) box17503_5_gram679 box17503_5_gram680
private theorem box17503_5_gram678_checked : box17503_5_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram666_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram678_run box17503_5_gram678_left_eq box17503_5_gram678_right_eq box17503_5_gram679_checked box17503_5_gram680_checked

def box17503_5_gram666 : Tree 11 := .split 7 0x9031938191a882a5a28591a484a1 1 8 (122614586246532) box17503_5_gram667 box17503_5_gram678
private theorem box17503_5_gram666_checked : box17503_5_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram665_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram666_run box17503_5_gram666_left_eq box17503_5_gram666_right_eq box17503_5_gram667_checked box17503_5_gram678_checked

private theorem box17503_5_gram681_run : box17503_5_gram665_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram665_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram665_right

private def box17503_5_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram665_right 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram681_left : Option (Grid 11) := box17503_5_gram681_leftRows.map Grid.ofRows
private theorem box17503_5_gram681_left_eq : splitChild? row17503Orientation.signs box17503_5_gram665_right 0 0 1 8 (122614586246532) false = box17503_5_gram681_left := by decide +kernel

private def box17503_5_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram665_right 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram681_right : Option (Grid 11) := box17503_5_gram681_rightRows.map Grid.ofRows
private theorem box17503_5_gram681_right_eq : splitChild? row17503Orientation.signs box17503_5_gram665_right 0 0 1 8 (122614586246532) true = box17503_5_gram681_right := by decide +kernel

private def box17503_5_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram681_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram682_run0 : Option (Grid 11) := box17503_5_gram682_run0Rows.map Grid.ofRows
private theorem box17503_5_gram682_run0_eq : (box17503_5_gram681_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram682_run0 := by decide +kernel

private theorem box17503_5_gram682_run : box17503_5_gram681_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram682_run0 :=
  box17503_5_gram682_run0_eq

private def box17503_5_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram682_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram682_left : Option (Grid 11) := box17503_5_gram682_leftRows.map Grid.ofRows
private theorem box17503_5_gram682_left_eq : splitChild? row17503Orientation.signs box17503_5_gram682_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram682_left := by decide +kernel

private def box17503_5_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram682_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram682_right : Option (Grid 11) := box17503_5_gram682_rightRows.map Grid.ofRows
private theorem box17503_5_gram682_right_eq : splitChild? row17503Orientation.signs box17503_5_gram682_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram682_right := by decide +kernel

private def box17503_5_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram682_left.bind (run row17503Orientation.signs 2 0x91a882a5))).map Grid.toRows)
private def box17503_5_gram683_run0 : Option (Grid 11) := box17503_5_gram683_run0Rows.map Grid.ofRows
private theorem box17503_5_gram683_run0_eq : (box17503_5_gram682_left.bind (run row17503Orientation.signs 2 0x91a882a5)) = box17503_5_gram683_run0 := by decide +kernel

private theorem box17503_5_gram683_run : box17503_5_gram682_left.bind (run row17503Orientation.signs 2 0x91a882a5) = box17503_5_gram683_run0 :=
  box17503_5_gram683_run0_eq

private def box17503_5_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram683_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram683_left : Option (Grid 11) := box17503_5_gram683_leftRows.map Grid.ofRows
private theorem box17503_5_gram683_left_eq : splitChild? row17503Orientation.signs box17503_5_gram683_run0 0 0 1 10 (158493211937338) false = box17503_5_gram683_left := by decide +kernel

private def box17503_5_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram683_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram683_right : Option (Grid 11) := box17503_5_gram683_rightRows.map Grid.ofRows
private theorem box17503_5_gram683_right_eq : splitChild? row17503Orientation.signs box17503_5_gram683_run0 0 0 1 10 (158493211937338) true = box17503_5_gram683_right := by decide +kernel

private def box17503_5_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram683_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_5_gram684_run0 : Option (Grid 11) := box17503_5_gram684_run0Rows.map Grid.ofRows
private theorem box17503_5_gram684_run0_eq : (box17503_5_gram683_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_5_gram684_run0 := by decide +kernel

private theorem box17503_5_gram684_run : box17503_5_gram683_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_5_gram684_run0 :=
  box17503_5_gram684_run0_eq

private def box17503_5_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram684_run0 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram684_left : Option (Grid 11) := box17503_5_gram684_leftRows.map Grid.ofRows
private theorem box17503_5_gram684_left_eq : splitChild? row17503Orientation.signs box17503_5_gram684_run0 0 0 1 8 (110250863233233) false = box17503_5_gram684_left := by decide +kernel

private def box17503_5_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram684_run0 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram684_right : Option (Grid 11) := box17503_5_gram684_rightRows.map Grid.ofRows
private theorem box17503_5_gram684_right_eq : splitChild? row17503Orientation.signs box17503_5_gram684_run0 0 0 1 8 (110250863233233) true = box17503_5_gram684_right := by decide +kernel

private def box17503_5_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram684_left.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a1a9819381438182a0a25053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram685_run0 : Option (Grid 11) := box17503_5_gram685_run0Rows.map Grid.ofRows
private theorem box17503_5_gram685_run0_eq : (box17503_5_gram684_left.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a1a9819381438182a0a25053a851a850a8918484a1a381a0818031)) = box17503_5_gram685_run0 := by decide +kernel

private def box17503_5_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram685_run0.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a1a9819381438182a0a250))).map Grid.toRows)
private def box17503_5_gram685_run8 : Option (Grid 11) := box17503_5_gram685_run8Rows.map Grid.ofRows
private theorem box17503_5_gram685_run8_eq : (box17503_5_gram685_run0.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a1a9819381438182a0a250)) = box17503_5_gram685_run8 := by decide +kernel

private def box17503_5_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram685_run8.bind (run row17503Orientation.signs 5 0x312032a92198a2859285))).map Grid.toRows)
private def box17503_5_gram685_run16 : Option (Grid 11) := box17503_5_gram685_run16Rows.map Grid.ofRows
private theorem box17503_5_gram685_run16_eq : (box17503_5_gram685_run8.bind (run row17503Orientation.signs 5 0x312032a92198a2859285)) = box17503_5_gram685_run16 := by decide +kernel

private theorem box17503_5_gram685_run : box17503_5_gram684_left.bind (run row17503Orientation.signs 21 0x312032a92198a2859285a943954354a1a9819381438182a0a25053a851a850a8918484a1a381a0818031) = box17503_5_gram685_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a92198a2859285a943954354a1a9819381438182a0a25053a851a850a8918484a1a381a0818031 box17503_5_gram685_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a92198a2859285a943954354a1a9819381438182a0a250 box17503_5_gram685_run8_eq (box17503_5_gram685_run16_eq))

def box17503_5_gram685 : Tree 11 := .close 21 0x312032a92198a2859285a943954354a1a9819381438182a0a25053a851a850a8918484a1a381a0818031
private theorem box17503_5_gram685_checked : box17503_5_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram684_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram685_run (by decide +kernel)

private def box17503_5_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram684_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram686_run0 : Option (Grid 11) := box17503_5_gram686_run0Rows.map Grid.ofRows
private theorem box17503_5_gram686_run0_eq : (box17503_5_gram684_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031)) = box17503_5_gram686_run0 := by decide +kernel

private def box17503_5_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram686_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a250))).map Grid.toRows)
private def box17503_5_gram686_run8 : Option (Grid 11) := box17503_5_gram686_run8Rows.map Grid.ofRows
private theorem box17503_5_gram686_run8_eq : (box17503_5_gram686_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a250)) = box17503_5_gram686_run8 := by decide +kernel

private def box17503_5_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram686_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_5_gram686_run16 : Option (Grid 11) := box17503_5_gram686_run16Rows.map Grid.ofRows
private theorem box17503_5_gram686_run16_eq : (box17503_5_gram686_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_5_gram686_run16 := by decide +kernel

private theorem box17503_5_gram686_run : box17503_5_gram684_right.bind (run row17503Orientation.signs 18 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031) = box17503_5_gram686_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031 box17503_5_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a28591a4a9439381438182a0a250 box17503_5_gram686_run8_eq (box17503_5_gram686_run16_eq))

def box17503_5_gram686 : Tree 11 := .close 18 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031
private theorem box17503_5_gram686_checked : box17503_5_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram684_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram686_run (by decide +kernel)

def box17503_5_gram684 : Tree 11 := .split 1 0x51a4 1 8 (110250863233233) box17503_5_gram685 box17503_5_gram686
private theorem box17503_5_gram684_checked : box17503_5_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram683_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram684_run box17503_5_gram684_left_eq box17503_5_gram684_right_eq box17503_5_gram685_checked box17503_5_gram686_checked

private def box17503_5_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram683_right.bind (run row17503Orientation.signs 7 0x91a4a98191a453a891a884a1a381))).map Grid.toRows)
private def box17503_5_gram687_run0 : Option (Grid 11) := box17503_5_gram687_run0Rows.map Grid.ofRows
private theorem box17503_5_gram687_run0_eq : (box17503_5_gram683_right.bind (run row17503Orientation.signs 7 0x91a4a98191a453a891a884a1a381)) = box17503_5_gram687_run0 := by decide +kernel

private theorem box17503_5_gram687_run : box17503_5_gram683_right.bind (run row17503Orientation.signs 7 0x91a4a98191a453a891a884a1a381) = box17503_5_gram687_run0 :=
  box17503_5_gram687_run0_eq

private def box17503_5_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram687_run0 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram687_left : Option (Grid 11) := box17503_5_gram687_leftRows.map Grid.ofRows
private theorem box17503_5_gram687_left_eq : splitChild? row17503Orientation.signs box17503_5_gram687_run0 0 0 1 8 (110250863233233) false = box17503_5_gram687_left := by decide +kernel

private def box17503_5_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram687_run0 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram687_right : Option (Grid 11) := box17503_5_gram687_rightRows.map Grid.ofRows
private theorem box17503_5_gram687_right_eq : splitChild? row17503Orientation.signs box17503_5_gram687_run0 0 0 1 8 (110250863233233) true = box17503_5_gram687_right := by decide +kernel

private def box17503_5_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram687_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a891a451a4a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram688_run0 : Option (Grid 11) := box17503_5_gram688_run0Rows.map Grid.ofRows
private theorem box17503_5_gram688_run0_eq : (box17503_5_gram687_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a891a451a4a94384a1a38193814381a0818031)) = box17503_5_gram688_run0 := by decide +kernel

private def box17503_5_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram688_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a891a4))).map Grid.toRows)
private def box17503_5_gram688_run8 : Option (Grid 11) := box17503_5_gram688_run8Rows.map Grid.ofRows
private theorem box17503_5_gram688_run8_eq : (box17503_5_gram688_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a891a4)) = box17503_5_gram688_run8 := by decide +kernel

private def box17503_5_gram688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram688_run8.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a193814381))).map Grid.toRows)
private def box17503_5_gram688_run16 : Option (Grid 11) := box17503_5_gram688_run16Rows.map Grid.ofRows
private theorem box17503_5_gram688_run16_eq : (box17503_5_gram688_run8.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a193814381)) = box17503_5_gram688_run16 := by decide +kernel

private def box17503_5_gram688_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram688_run16.bind (run row17503Orientation.signs 3 0x321032a92198))).map Grid.toRows)
private def box17503_5_gram688_run24 : Option (Grid 11) := box17503_5_gram688_run24Rows.map Grid.ofRows
private theorem box17503_5_gram688_run24_eq : (box17503_5_gram688_run16.bind (run row17503Orientation.signs 3 0x321032a92198)) = box17503_5_gram688_run24 := by decide +kernel

private theorem box17503_5_gram688_run : box17503_5_gram687_left.bind (run row17503Orientation.signs 27 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a891a451a4a94384a1a38193814381a0818031) = box17503_5_gram688_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a891a451a4a94384a1a38193814381a0818031 box17503_5_gram688_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a891a4 box17503_5_gram688_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a92198a285928591a4a943954354a193814381 box17503_5_gram688_run16_eq (box17503_5_gram688_run24_eq)))

def box17503_5_gram688 : Tree 11 := .close 27 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a891a451a4a94384a1a38193814381a0818031
private theorem box17503_5_gram688_checked : box17503_5_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram687_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram688_run (by decide +kernel)

private def box17503_5_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram687_right.bind (run row17503Orientation.signs 8 0x905292a1a9819081a251903121802150519891a4a94350434381408195a853a891a8a98595a354a3a94384a1a381938143818031))).map Grid.toRows)
private def box17503_5_gram689_run0 : Option (Grid 11) := box17503_5_gram689_run0Rows.map Grid.ofRows
private theorem box17503_5_gram689_run0_eq : (box17503_5_gram687_right.bind (run row17503Orientation.signs 8 0x905292a1a9819081a251903121802150519891a4a94350434381408195a853a891a8a98595a354a3a94384a1a381938143818031)) = box17503_5_gram689_run0 := by decide +kernel

private def box17503_5_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram689_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081a251903121802150519891a4a94350434381408195a853a891a8a985))).map Grid.toRows)
private def box17503_5_gram689_run8 : Option (Grid 11) := box17503_5_gram689_run8Rows.map Grid.ofRows
private theorem box17503_5_gram689_run8_eq : (box17503_5_gram689_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081a251903121802150519891a4a94350434381408195a853a891a8a985)) = box17503_5_gram689_run8 := by decide +kernel

private def box17503_5_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram689_run8.bind (run row17503Orientation.signs 8 0x905292a1a9819081a251903121802150519891a4))).map Grid.toRows)
private def box17503_5_gram689_run16 : Option (Grid 11) := box17503_5_gram689_run16Rows.map Grid.ofRows
private theorem box17503_5_gram689_run16_eq : (box17503_5_gram689_run8.bind (run row17503Orientation.signs 8 0x905292a1a9819081a251903121802150519891a4)) = box17503_5_gram689_run16 := by decide +kernel

private def box17503_5_gram689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram689_run16.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_5_gram689_run24 : Option (Grid 11) := box17503_5_gram689_run24Rows.map Grid.ofRows
private theorem box17503_5_gram689_run24_eq : (box17503_5_gram689_run16.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_5_gram689_run24 := by decide +kernel

private theorem box17503_5_gram689_run : box17503_5_gram687_right.bind (run row17503Orientation.signs 26 0x905292a1a9819081a251903121802150519891a4a94350434381408195a853a891a8a98595a354a3a94384a1a381938143818031) = box17503_5_gram689_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292a1a9819081a251903121802150519891a4a94350434381408195a853a891a8a98595a354a3a94384a1a381938143818031 box17503_5_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a9819081a251903121802150519891a4a94350434381408195a853a891a8a985 box17503_5_gram689_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a9819081a251903121802150519891a4 box17503_5_gram689_run16_eq (box17503_5_gram689_run24_eq)))

def box17503_5_gram689 : Tree 11 := .close 26 0x905292a1a9819081a251903121802150519891a4a94350434381408195a853a891a8a98595a354a3a94384a1a381938143818031
private theorem box17503_5_gram689_checked : box17503_5_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram687_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram689_run (by decide +kernel)

def box17503_5_gram687 : Tree 11 := .split 7 0x91a4a98191a453a891a884a1a381 1 8 (110250863233233) box17503_5_gram688 box17503_5_gram689
private theorem box17503_5_gram687_checked : box17503_5_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram683_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram687_run box17503_5_gram687_left_eq box17503_5_gram687_right_eq box17503_5_gram688_checked box17503_5_gram689_checked

def box17503_5_gram683 : Tree 11 := .split 2 0x91a882a5 1 10 (158493211937338) box17503_5_gram684 box17503_5_gram687
private theorem box17503_5_gram683_checked : box17503_5_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram682_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram683_run box17503_5_gram683_left_eq box17503_5_gram683_right_eq box17503_5_gram684_checked box17503_5_gram687_checked

private theorem box17503_5_gram690_run : box17503_5_gram682_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram682_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram682_right

private def box17503_5_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram682_right 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram690_left : Option (Grid 11) := box17503_5_gram690_leftRows.map Grid.ofRows
private theorem box17503_5_gram690_left_eq : splitChild? row17503Orientation.signs box17503_5_gram682_right 0 0 1 10 (158493211937338) false = box17503_5_gram690_left := by decide +kernel

private def box17503_5_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram682_right 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram690_right : Option (Grid 11) := box17503_5_gram690_rightRows.map Grid.ofRows
private theorem box17503_5_gram690_right_eq : splitChild? row17503Orientation.signs box17503_5_gram682_right 0 0 1 10 (158493211937338) true = box17503_5_gram690_right := by decide +kernel

private def box17503_5_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram690_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a221a0a285a9819381904182a0a28591a482a054a1a98143814081a25153a851a850a891a451a484a1a081))).map Grid.toRows)
private def box17503_5_gram691_run0 : Option (Grid 11) := box17503_5_gram691_run0Rows.map Grid.ofRows
private theorem box17503_5_gram691_run0_eq : (box17503_5_gram690_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a221a0a285a9819381904182a0a28591a482a054a1a98143814081a25153a851a850a891a451a484a1a081)) = box17503_5_gram691_run0 := by decide +kernel

private def box17503_5_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram691_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a221a0a285a9819381904182a0a28591a482a054a1a98143814081))).map Grid.toRows)
private def box17503_5_gram691_run8 : Option (Grid 11) := box17503_5_gram691_run8Rows.map Grid.ofRows
private theorem box17503_5_gram691_run8_eq : (box17503_5_gram691_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a221a0a285a9819381904182a0a28591a482a054a1a98143814081)) = box17503_5_gram691_run8 := by decide +kernel

private def box17503_5_gram691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram691_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a221a0a285a98193819041))).map Grid.toRows)
private def box17503_5_gram691_run16 : Option (Grid 11) := box17503_5_gram691_run16Rows.map Grid.ofRows
private theorem box17503_5_gram691_run16_eq : (box17503_5_gram691_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a221a0a285a98193819041)) = box17503_5_gram691_run16 := by decide +kernel

private def box17503_5_gram691_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram691_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_5_gram691_run24 : Option (Grid 11) := box17503_5_gram691_run24Rows.map Grid.ofRows
private theorem box17503_5_gram691_run24_eq : (box17503_5_gram691_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_5_gram691_run24 := by decide +kernel

private theorem box17503_5_gram691_run : box17503_5_gram690_left.bind (run row17503Orientation.signs 28 0x809490a2905292a1a941954391a221a0a285a9819381904182a0a28591a482a054a1a98143814081a25153a851a850a891a451a484a1a081) = box17503_5_gram691_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a1a941954391a221a0a285a9819381904182a0a28591a482a054a1a98143814081a25153a851a850a891a451a484a1a081 box17503_5_gram691_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a1a941954391a221a0a285a9819381904182a0a28591a482a054a1a98143814081 box17503_5_gram691_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a941954391a221a0a285a98193819041 box17503_5_gram691_run16_eq (box17503_5_gram691_run24_eq)))

def box17503_5_gram691 : Tree 11 := .close 28 0x809490a2905292a1a941954391a221a0a285a9819381904182a0a28591a482a054a1a98143814081a25153a851a850a891a451a484a1a081
private theorem box17503_5_gram691_checked : box17503_5_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram690_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram691_run (by decide +kernel)

private def box17503_5_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram690_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_5_gram692_run0 : Option (Grid 11) := box17503_5_gram692_run0Rows.map Grid.ofRows
private theorem box17503_5_gram692_run0_eq : (box17503_5_gram690_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_5_gram692_run0 := by decide +kernel

private theorem box17503_5_gram692_run : box17503_5_gram690_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_5_gram692_run0 :=
  box17503_5_gram692_run0_eq

private def box17503_5_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram692_run0 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram692_left : Option (Grid 11) := box17503_5_gram692_leftRows.map Grid.ofRows
private theorem box17503_5_gram692_left_eq : splitChild? row17503Orientation.signs box17503_5_gram692_run0 0 0 1 8 (110250863233233) false = box17503_5_gram692_left := by decide +kernel

private def box17503_5_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram692_run0 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram692_right : Option (Grid 11) := box17503_5_gram692_rightRows.map Grid.ofRows
private theorem box17503_5_gram692_right_eq : splitChild? row17503Orientation.signs box17503_5_gram692_run0 0 0 1 8 (110250863233233) true = box17503_5_gram692_right := by decide +kernel

private def box17503_5_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram692_left.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a19381438182a0a25053a851a850a8918484a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram693_run0 : Option (Grid 11) := box17503_5_gram693_run0Rows.map Grid.ofRows
private theorem box17503_5_gram693_run0_eq : (box17503_5_gram692_left.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a19381438182a0a25053a851a850a8918484a1a981a381a0818031)) = box17503_5_gram693_run0 := by decide +kernel

private def box17503_5_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram693_run0.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a19381438182a0a25053a8))).map Grid.toRows)
private def box17503_5_gram693_run8 : Option (Grid 11) := box17503_5_gram693_run8Rows.map Grid.ofRows
private theorem box17503_5_gram693_run8_eq : (box17503_5_gram693_run0.bind (run row17503Orientation.signs 8 0x312032a92198a2859285a943954354a19381438182a0a25053a8)) = box17503_5_gram693_run8 := by decide +kernel

private def box17503_5_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram693_run8.bind (run row17503Orientation.signs 5 0x312032a92198a2859285))).map Grid.toRows)
private def box17503_5_gram693_run16 : Option (Grid 11) := box17503_5_gram693_run16Rows.map Grid.ofRows
private theorem box17503_5_gram693_run16_eq : (box17503_5_gram693_run8.bind (run row17503Orientation.signs 5 0x312032a92198a2859285)) = box17503_5_gram693_run16 := by decide +kernel

private theorem box17503_5_gram693_run : box17503_5_gram692_left.bind (run row17503Orientation.signs 21 0x312032a92198a2859285a943954354a19381438182a0a25053a851a850a8918484a1a981a381a0818031) = box17503_5_gram693_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a92198a2859285a943954354a19381438182a0a25053a851a850a8918484a1a981a381a0818031 box17503_5_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a92198a2859285a943954354a19381438182a0a25053a8 box17503_5_gram693_run8_eq (box17503_5_gram693_run16_eq))

def box17503_5_gram693 : Tree 11 := .close 21 0x312032a92198a2859285a943954354a19381438182a0a25053a851a850a8918484a1a981a381a0818031
private theorem box17503_5_gram693_checked : box17503_5_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram692_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram693_run (by decide +kernel)

private def box17503_5_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram692_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram694_run0 : Option (Grid 11) := box17503_5_gram694_run0Rows.map Grid.ofRows
private theorem box17503_5_gram694_run0_eq : (box17503_5_gram692_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031)) = box17503_5_gram694_run0 := by decide +kernel

private def box17503_5_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram694_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a250))).map Grid.toRows)
private def box17503_5_gram694_run8 : Option (Grid 11) := box17503_5_gram694_run8Rows.map Grid.ofRows
private theorem box17503_5_gram694_run8_eq : (box17503_5_gram694_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a250)) = box17503_5_gram694_run8 := by decide +kernel

private def box17503_5_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram694_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_5_gram694_run16 : Option (Grid 11) := box17503_5_gram694_run16Rows.map Grid.ofRows
private theorem box17503_5_gram694_run16_eq : (box17503_5_gram694_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_5_gram694_run16 := by decide +kernel

private theorem box17503_5_gram694_run : box17503_5_gram692_right.bind (run row17503Orientation.signs 18 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031) = box17503_5_gram694_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031 box17503_5_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a28591a4a9439381438182a0a250 box17503_5_gram694_run8_eq (box17503_5_gram694_run16_eq))

def box17503_5_gram694 : Tree 11 := .close 18 0x312032a921a9a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031
private theorem box17503_5_gram694_checked : box17503_5_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram692_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram694_run (by decide +kernel)

def box17503_5_gram692 : Tree 11 := .split 1 0x51a4 1 8 (110250863233233) box17503_5_gram693 box17503_5_gram694
private theorem box17503_5_gram692_checked : box17503_5_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram690_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram692_run box17503_5_gram692_left_eq box17503_5_gram692_right_eq box17503_5_gram693_checked box17503_5_gram694_checked

def box17503_5_gram690 : Tree 11 := .split 0 0x0 1 10 (158493211937338) box17503_5_gram691 box17503_5_gram692
private theorem box17503_5_gram690_checked : box17503_5_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram682_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram690_run box17503_5_gram690_left_eq box17503_5_gram690_right_eq box17503_5_gram691_checked box17503_5_gram692_checked

def box17503_5_gram682 : Tree 11 := .split 1 0x8031 8 10 (-107421595418692) box17503_5_gram683 box17503_5_gram690
private theorem box17503_5_gram682_checked : box17503_5_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram681_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram682_run box17503_5_gram682_left_eq box17503_5_gram682_right_eq box17503_5_gram683_checked box17503_5_gram690_checked

private def box17503_5_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram681_right.bind (run row17503Orientation.signs 8 0x938191a451a4a98191a440a14381a0818031))).map Grid.toRows)
private def box17503_5_gram695_run0 : Option (Grid 11) := box17503_5_gram695_run0Rows.map Grid.ofRows
private theorem box17503_5_gram695_run0_eq : (box17503_5_gram681_right.bind (run row17503Orientation.signs 8 0x938191a451a4a98191a440a14381a0818031)) = box17503_5_gram695_run0 := by decide +kernel

private def box17503_5_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram695_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_5_gram695_run8 : Option (Grid 11) := box17503_5_gram695_run8Rows.map Grid.ofRows
private theorem box17503_5_gram695_run8_eq : (box17503_5_gram695_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_5_gram695_run8 := by decide +kernel

private theorem box17503_5_gram695_run : box17503_5_gram681_right.bind (run row17503Orientation.signs 9 0x938191a451a4a98191a440a14381a0818031) = box17503_5_gram695_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938191a451a4a98191a440a14381a0818031 box17503_5_gram695_run0_eq (box17503_5_gram695_run8_eq)

private def box17503_5_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram695_run8 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram695_left : Option (Grid 11) := box17503_5_gram695_leftRows.map Grid.ofRows
private theorem box17503_5_gram695_left_eq : splitChild? row17503Orientation.signs box17503_5_gram695_run8 0 0 8 10 (-107421595418692) false = box17503_5_gram695_left := by decide +kernel

private def box17503_5_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram695_run8 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram695_right : Option (Grid 11) := box17503_5_gram695_rightRows.map Grid.ofRows
private theorem box17503_5_gram695_right_eq : splitChild? row17503Orientation.signs box17503_5_gram695_run8 0 0 8 10 (-107421595418692) true = box17503_5_gram695_right := by decide +kernel

private def box17503_5_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram695_left.bind (run row17503Orientation.signs 8 0x53a891a4504354a193814381a371a94153a891a851a8718387a184a1a381))).map Grid.toRows)
private def box17503_5_gram696_run0 : Option (Grid 11) := box17503_5_gram696_run0Rows.map Grid.ofRows
private theorem box17503_5_gram696_run0_eq : (box17503_5_gram695_left.bind (run row17503Orientation.signs 8 0x53a891a4504354a193814381a371a94153a891a851a8718387a184a1a381)) = box17503_5_gram696_run0 := by decide +kernel

private def box17503_5_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram696_run0.bind (run row17503Orientation.signs 7 0x53a891a4504354a193814381a371))).map Grid.toRows)
private def box17503_5_gram696_run8 : Option (Grid 11) := box17503_5_gram696_run8Rows.map Grid.ofRows
private theorem box17503_5_gram696_run8_eq : (box17503_5_gram696_run0.bind (run row17503Orientation.signs 7 0x53a891a4504354a193814381a371)) = box17503_5_gram696_run8 := by decide +kernel

private theorem box17503_5_gram696_run : box17503_5_gram695_left.bind (run row17503Orientation.signs 15 0x53a891a4504354a193814381a371a94153a891a851a8718387a184a1a381) = box17503_5_gram696_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a891a4504354a193814381a371a94153a891a851a8718387a184a1a381 box17503_5_gram696_run0_eq (box17503_5_gram696_run8_eq)

private def box17503_5_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram696_run8 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram696_left : Option (Grid 11) := box17503_5_gram696_leftRows.map Grid.ofRows
private theorem box17503_5_gram696_left_eq : splitChild? row17503Orientation.signs box17503_5_gram696_run8 0 0 1 10 (158493211937338) false = box17503_5_gram696_left := by decide +kernel

private def box17503_5_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram696_run8 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram696_right : Option (Grid 11) := box17503_5_gram696_rightRows.map Grid.ofRows
private theorem box17503_5_gram696_right_eq : splitChild? row17503Orientation.signs box17503_5_gram696_run8 0 0 1 10 (158493211937338) true = box17503_5_gram696_right := by decide +kernel

private def box17503_5_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram696_left.bind (run row17503Orientation.signs 8 0x54a151a454a191a451a47451a94175a853a851a884a1a371))).map Grid.toRows)
private def box17503_5_gram697_run0 : Option (Grid 11) := box17503_5_gram697_run0Rows.map Grid.ofRows
private theorem box17503_5_gram697_run0_eq : (box17503_5_gram696_left.bind (run row17503Orientation.signs 8 0x54a151a454a191a451a47451a94175a853a851a884a1a371)) = box17503_5_gram697_run0 := by decide +kernel

private def box17503_5_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram697_run0.bind (run row17503Orientation.signs 4 0x54a151a454a191a4))).map Grid.toRows)
private def box17503_5_gram697_run8 : Option (Grid 11) := box17503_5_gram697_run8Rows.map Grid.ofRows
private theorem box17503_5_gram697_run8_eq : (box17503_5_gram697_run0.bind (run row17503Orientation.signs 4 0x54a151a454a191a4)) = box17503_5_gram697_run8 := by decide +kernel

private theorem box17503_5_gram697_run : box17503_5_gram696_left.bind (run row17503Orientation.signs 12 0x54a151a454a191a451a47451a94175a853a851a884a1a371) = box17503_5_gram697_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a151a454a191a451a47451a94175a853a851a884a1a371 box17503_5_gram697_run0_eq (box17503_5_gram697_run8_eq)

private def box17503_5_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram697_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram697_left : Option (Grid 11) := box17503_5_gram697_leftRows.map Grid.ofRows
private theorem box17503_5_gram697_left_eq : splitChild? row17503Orientation.signs box17503_5_gram697_run8 0 0 1 8 (134978309259830) false = box17503_5_gram697_left := by decide +kernel

private def box17503_5_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram697_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram697_right : Option (Grid 11) := box17503_5_gram697_rightRows.map Grid.ofRows
private theorem box17503_5_gram697_right_eq : splitChild? row17503Orientation.signs box17503_5_gram697_run8 0 0 1 8 (134978309259830) true = box17503_5_gram697_right := by decide +kernel

private def box17503_5_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram697_left.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a143814081215053a851a850a85198a9857183954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram698_run0 : Option (Grid 11) := box17503_5_gram698_run0Rows.map Grid.ofRows
private theorem box17503_5_gram698_run0_eq : (box17503_5_gram697_left.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a143814081215053a851a850a85198a9857183954387a184a1a38193814381a0818031)) = box17503_5_gram698_run0 := by decide +kernel

private def box17503_5_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram698_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a143814081215053a851a850a85198a9857183))).map Grid.toRows)
private def box17503_5_gram698_run8 : Option (Grid 11) := box17503_5_gram698_run8Rows.map Grid.ofRows
private theorem box17503_5_gram698_run8_eq : (box17503_5_gram698_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a143814081215053a851a850a85198a9857183)) = box17503_5_gram698_run8 := by decide +kernel

private def box17503_5_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram698_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a14381))).map Grid.toRows)
private def box17503_5_gram698_run16 : Option (Grid 11) := box17503_5_gram698_run16Rows.map Grid.ofRows
private theorem box17503_5_gram698_run16_eq : (box17503_5_gram698_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a14381)) = box17503_5_gram698_run16 := by decide +kernel

private def box17503_5_gram698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram698_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198))).map Grid.toRows)
private def box17503_5_gram698_run24 : Option (Grid 11) := box17503_5_gram698_run24Rows.map Grid.ofRows
private theorem box17503_5_gram698_run24_eq : (box17503_5_gram698_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198)) = box17503_5_gram698_run24 := by decide +kernel

private def box17503_5_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram698_run24.bind (run row17503Orientation.signs 7 0x321032a921a9927691a4a253a943))).map Grid.toRows)
private def box17503_5_gram698_run32 : Option (Grid 11) := box17503_5_gram698_run32Rows.map Grid.ofRows
private theorem box17503_5_gram698_run32_eq : (box17503_5_gram698_run24.bind (run row17503Orientation.signs 7 0x321032a921a9927691a4a253a943)) = box17503_5_gram698_run32 := by decide +kernel

private theorem box17503_5_gram698_run : box17503_5_gram697_left.bind (run row17503Orientation.signs 39 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a143814081215053a851a850a85198a9857183954387a184a1a38193814381a0818031) = box17503_5_gram698_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a143814081215053a851a850a85198a9857183954387a184a1a38193814381a0818031 box17503_5_gram698_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a143814081215053a851a850a85198a9857183 box17503_5_gram698_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a14381 box17503_5_gram698_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198 box17503_5_gram698_run24_eq (box17503_5_gram698_run32_eq))))

def box17503_5_gram698 : Tree 11 := .close 39 0x321032a921a9927691a4a253a94397a19381a25172512150321091a85198a98591a4a9439543504375a154a143814081215053a851a850a85198a9857183954387a184a1a38193814381a0818031
private theorem box17503_5_gram698_checked : box17503_5_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram697_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram698_run (by decide +kernel)

private def box17503_5_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram697_right.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251215075a853a891a851a850a85198a98595a3718387a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram699_run0 : Option (Grid 11) := box17503_5_gram699_run0Rows.map Grid.ofRows
private theorem box17503_5_gram699_run0_eq : (box17503_5_gram697_right.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251215075a853a891a851a850a85198a98595a3718387a1a981a3819381a0818031)) = box17503_5_gram699_run0 := by decide +kernel

private def box17503_5_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram699_run0.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251215075a853a891a851a850a85198a985))).map Grid.toRows)
private def box17503_5_gram699_run8 : Option (Grid 11) := box17503_5_gram699_run8Rows.map Grid.ofRows
private theorem box17503_5_gram699_run8_eq : (box17503_5_gram699_run0.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251215075a853a891a851a850a85198a985)) = box17503_5_gram699_run8 := by decide +kernel

private def box17503_5_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram699_run8.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251))).map Grid.toRows)
private def box17503_5_gram699_run16 : Option (Grid 11) := box17503_5_gram699_run16Rows.map Grid.ofRows
private theorem box17503_5_gram699_run16_eq : (box17503_5_gram699_run8.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251)) = box17503_5_gram699_run16 := by decide +kernel

private def box17503_5_gram699_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram699_run16.bind (run row17503Orientation.signs 7 0x321032a921977296927697a491a4))).map Grid.toRows)
private def box17503_5_gram699_run24 : Option (Grid 11) := box17503_5_gram699_run24Rows.map Grid.ofRows
private theorem box17503_5_gram699_run24_eq : (box17503_5_gram699_run16.bind (run row17503Orientation.signs 7 0x321032a921977296927697a491a4)) = box17503_5_gram699_run24 := by decide +kernel

private theorem box17503_5_gram699_run : box17503_5_gram697_right.bind (run row17503Orientation.signs 31 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251215075a853a891a851a850a85198a98595a3718387a1a981a3819381a0818031) = box17503_5_gram699_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251215075a853a891a851a850a85198a98595a3718387a1a981a3819381a0818031 box17503_5_gram699_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251215075a853a891a851a850a85198a985 box17503_5_gram699_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251 box17503_5_gram699_run16_eq (box17503_5_gram699_run24_eq)))

def box17503_5_gram699 : Tree 11 := .close 31 0x321032a921977296927697a491a492a3a25374a197819381a371a2517251215075a853a891a851a850a85198a98595a3718387a1a981a3819381a0818031
private theorem box17503_5_gram699_checked : box17503_5_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram697_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram699_run (by decide +kernel)

def box17503_5_gram697 : Tree 11 := .split 12 0x54a151a454a191a451a47451a94175a853a851a884a1a371 1 8 (134978309259830) box17503_5_gram698 box17503_5_gram699
private theorem box17503_5_gram697_checked : box17503_5_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram696_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram697_run box17503_5_gram697_left_eq box17503_5_gram697_right_eq box17503_5_gram698_checked box17503_5_gram699_checked

private def box17503_5_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram696_right.bind (run row17503Orientation.signs 8 0x321032a921a991a4a2539381a251a941215053a85198a98591a495a3a37153a891a851a850a8a98595a3718387a1a981a081a371))).map Grid.toRows)
private def box17503_5_gram700_run0 : Option (Grid 11) := box17503_5_gram700_run0Rows.map Grid.ofRows
private theorem box17503_5_gram700_run0_eq : (box17503_5_gram696_right.bind (run row17503Orientation.signs 8 0x321032a921a991a4a2539381a251a941215053a85198a98591a495a3a37153a891a851a850a8a98595a3718387a1a981a081a371)) = box17503_5_gram700_run0 := by decide +kernel

private def box17503_5_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram700_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a2539381a251a941215053a85198a98591a495a3a37153a891a851a8))).map Grid.toRows)
private def box17503_5_gram700_run8 : Option (Grid 11) := box17503_5_gram700_run8Rows.map Grid.ofRows
private theorem box17503_5_gram700_run8_eq : (box17503_5_gram700_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a2539381a251a941215053a85198a98591a495a3a37153a891a851a8)) = box17503_5_gram700_run8 := by decide +kernel

private def box17503_5_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram700_run8.bind (run row17503Orientation.signs 8 0x321032a921a991a4a2539381a251a941215053a8))).map Grid.toRows)
private def box17503_5_gram700_run16 : Option (Grid 11) := box17503_5_gram700_run16Rows.map Grid.ofRows
private theorem box17503_5_gram700_run16_eq : (box17503_5_gram700_run8.bind (run row17503Orientation.signs 8 0x321032a921a991a4a2539381a251a941215053a8)) = box17503_5_gram700_run16 := by decide +kernel

private def box17503_5_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram700_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_5_gram700_run24 : Option (Grid 11) := box17503_5_gram700_run24Rows.map Grid.ofRows
private theorem box17503_5_gram700_run24_eq : (box17503_5_gram700_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_5_gram700_run24 := by decide +kernel

private theorem box17503_5_gram700_run : box17503_5_gram696_right.bind (run row17503Orientation.signs 26 0x321032a921a991a4a2539381a251a941215053a85198a98591a495a3a37153a891a851a850a8a98595a3718387a1a981a081a371) = box17503_5_gram700_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a991a4a2539381a251a941215053a85198a98591a495a3a37153a891a851a850a8a98595a3718387a1a981a081a371 box17503_5_gram700_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a991a4a2539381a251a941215053a85198a98591a495a3a37153a891a851a8 box17503_5_gram700_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a991a4a2539381a251a941215053a8 box17503_5_gram700_run16_eq (box17503_5_gram700_run24_eq)))

def box17503_5_gram700 : Tree 11 := .close 26 0x321032a921a991a4a2539381a251a941215053a85198a98591a495a3a37153a891a851a850a8a98595a3718387a1a981a081a371
private theorem box17503_5_gram700_checked : box17503_5_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram696_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram700_run (by decide +kernel)

def box17503_5_gram696 : Tree 11 := .split 15 0x53a891a4504354a193814381a371a94153a891a851a8718387a184a1a381 1 10 (158493211937338) box17503_5_gram697 box17503_5_gram700
private theorem box17503_5_gram696_checked : box17503_5_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram695_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram696_run box17503_5_gram696_left_eq box17503_5_gram696_right_eq box17503_5_gram697_checked box17503_5_gram700_checked

private def box17503_5_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram695_right.bind (run row17503Orientation.signs 5 0x903153a891a851a8a381))).map Grid.toRows)
private def box17503_5_gram701_run0 : Option (Grid 11) := box17503_5_gram701_run0Rows.map Grid.ofRows
private theorem box17503_5_gram701_run0_eq : (box17503_5_gram695_right.bind (run row17503Orientation.signs 5 0x903153a891a851a8a381)) = box17503_5_gram701_run0 := by decide +kernel

private theorem box17503_5_gram701_run : box17503_5_gram695_right.bind (run row17503Orientation.signs 5 0x903153a891a851a8a381) = box17503_5_gram701_run0 :=
  box17503_5_gram701_run0_eq

private def box17503_5_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram701_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram701_left : Option (Grid 11) := box17503_5_gram701_leftRows.map Grid.ofRows
private theorem box17503_5_gram701_left_eq : splitChild? row17503Orientation.signs box17503_5_gram701_run0 0 0 1 10 (158493211937338) false = box17503_5_gram701_left := by decide +kernel

private def box17503_5_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram701_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram701_right : Option (Grid 11) := box17503_5_gram701_rightRows.map Grid.ofRows
private theorem box17503_5_gram701_right_eq : splitChild? row17503Orientation.signs box17503_5_gram701_run0 0 0 1 10 (158493211937338) true = box17503_5_gram701_right := by decide +kernel

private def box17503_5_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram701_left.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981))).map Grid.toRows)
private def box17503_5_gram702_run0 : Option (Grid 11) := box17503_5_gram702_run0Rows.map Grid.ofRows
private theorem box17503_5_gram702_run0_eq : (box17503_5_gram701_left.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981)) = box17503_5_gram702_run0 := by decide +kernel

private theorem box17503_5_gram702_run : box17503_5_gram701_left.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981) = box17503_5_gram702_run0 :=
  box17503_5_gram702_run0_eq

private def box17503_5_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram702_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram702_left : Option (Grid 11) := box17503_5_gram702_leftRows.map Grid.ofRows
private theorem box17503_5_gram702_left_eq : splitChild? row17503Orientation.signs box17503_5_gram702_run0 0 0 1 8 (134978309259830) false = box17503_5_gram702_left := by decide +kernel

private def box17503_5_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram702_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram702_right : Option (Grid 11) := box17503_5_gram702_rightRows.map Grid.ofRows
private theorem box17503_5_gram702_right_eq : splitChild? row17503Orientation.signs box17503_5_gram702_run0 0 0 1 8 (134978309259830) true = box17503_5_gram702_right := by decide +kernel

private def box17503_5_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram702_left.bind (run row17503Orientation.signs 8 0x9052953292a193812130321032a921a991a8a985a285928591a4a943954354a193814381908182a0a250215053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram703_run0 : Option (Grid 11) := box17503_5_gram703_run0Rows.map Grid.ofRows
private theorem box17503_5_gram703_run0_eq : (box17503_5_gram702_left.bind (run row17503Orientation.signs 8 0x9052953292a193812130321032a921a991a8a985a285928591a4a943954354a193814381908182a0a250215053a851a850a884a1a381a0818031)) = box17503_5_gram703_run0 := by decide +kernel

private def box17503_5_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram703_run0.bind (run row17503Orientation.signs 8 0x9052953292a193812130321032a921a991a8a985a285928591a4a943954354a193814381908182a0a250))).map Grid.toRows)
private def box17503_5_gram703_run8 : Option (Grid 11) := box17503_5_gram703_run8Rows.map Grid.ofRows
private theorem box17503_5_gram703_run8_eq : (box17503_5_gram703_run0.bind (run row17503Orientation.signs 8 0x9052953292a193812130321032a921a991a8a985a285928591a4a943954354a193814381908182a0a250)) = box17503_5_gram703_run8 := by decide +kernel

private def box17503_5_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram703_run8.bind (run row17503Orientation.signs 8 0x9052953292a193812130321032a921a991a8a985a285928591a4))).map Grid.toRows)
private def box17503_5_gram703_run16 : Option (Grid 11) := box17503_5_gram703_run16Rows.map Grid.ofRows
private theorem box17503_5_gram703_run16_eq : (box17503_5_gram703_run8.bind (run row17503Orientation.signs 8 0x9052953292a193812130321032a921a991a8a985a285928591a4)) = box17503_5_gram703_run16 := by decide +kernel

private def box17503_5_gram703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram703_run16.bind (run row17503Orientation.signs 5 0x9052953292a193812130))).map Grid.toRows)
private def box17503_5_gram703_run24 : Option (Grid 11) := box17503_5_gram703_run24Rows.map Grid.ofRows
private theorem box17503_5_gram703_run24_eq : (box17503_5_gram703_run16.bind (run row17503Orientation.signs 5 0x9052953292a193812130)) = box17503_5_gram703_run24 := by decide +kernel

private theorem box17503_5_gram703_run : box17503_5_gram702_left.bind (run row17503Orientation.signs 29 0x9052953292a193812130321032a921a991a8a985a285928591a4a943954354a193814381908182a0a250215053a851a850a884a1a381a0818031) = box17503_5_gram703_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9052953292a193812130321032a921a991a8a985a285928591a4a943954354a193814381908182a0a250215053a851a850a884a1a381a0818031 box17503_5_gram703_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9052953292a193812130321032a921a991a8a985a285928591a4a943954354a193814381908182a0a250 box17503_5_gram703_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9052953292a193812130321032a921a991a8a985a285928591a4 box17503_5_gram703_run16_eq (box17503_5_gram703_run24_eq)))

def box17503_5_gram703 : Tree 11 := .close 29 0x9052953292a193812130321032a921a991a8a985a285928591a4a943954354a193814381908182a0a250215053a851a850a884a1a381a0818031
private theorem box17503_5_gram703_checked : box17503_5_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram702_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram703_run (by decide +kernel)

private def box17503_5_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram702_right.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1849193814381a941703153a891a851a891a4718387a184a18491a981a3818031))).map Grid.toRows)
private def box17503_5_gram704_run0 : Option (Grid 11) := box17503_5_gram704_run0Rows.map Grid.ofRows
private theorem box17503_5_gram704_run0_eq : (box17503_5_gram702_right.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1849193814381a941703153a891a851a891a4718387a184a18491a981a3818031)) = box17503_5_gram704_run0 := by decide +kernel

private def box17503_5_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram704_run0.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1849193814381a941703153a891a851a8))).map Grid.toRows)
private def box17503_5_gram704_run8 : Option (Grid 11) := box17503_5_gram704_run8Rows.map Grid.ofRows
private theorem box17503_5_gram704_run8_eq : (box17503_5_gram704_run0.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1849193814381a941703153a891a851a8)) = box17503_5_gram704_run8 := by decide +kernel

private def box17503_5_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram704_run8.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1))).map Grid.toRows)
private def box17503_5_gram704_run16 : Option (Grid 11) := box17503_5_gram704_run16Rows.map Grid.ofRows
private theorem box17503_5_gram704_run16_eq : (box17503_5_gram704_run8.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1)) = box17503_5_gram704_run16 := by decide +kernel

private def box17503_5_gram704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram704_run16.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381))).map Grid.toRows)
private def box17503_5_gram704_run24 : Option (Grid 11) := box17503_5_gram704_run24Rows.map Grid.ofRows
private theorem box17503_5_gram704_run24_eq : (box17503_5_gram704_run16.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381)) = box17503_5_gram704_run24 := by decide +kernel

private def box17503_5_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram704_run24.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a94121505198))).map Grid.toRows)
private def box17503_5_gram704_run32 : Option (Grid 11) := box17503_5_gram704_run32Rows.map Grid.ofRows
private theorem box17503_5_gram704_run32_eq : (box17503_5_gram704_run24.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19081a251a94121505198)) = box17503_5_gram704_run32 := by decide +kernel

private def box17503_5_gram704_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram704_run32.bind (run row17503Orientation.signs 3 0x907660929052))).map Grid.toRows)
private def box17503_5_gram704_run40 : Option (Grid 11) := box17503_5_gram704_run40Rows.map Grid.ofRows
private theorem box17503_5_gram704_run40_eq : (box17503_5_gram704_run32.bind (run row17503Orientation.signs 3 0x907660929052)) = box17503_5_gram704_run40 := by decide +kernel

private theorem box17503_5_gram704_run : box17503_5_gram702_right.bind (run row17503Orientation.signs 43 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1849193814381a941703153a891a851a891a4718387a184a18491a981a3818031) = box17503_5_gram704_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1849193814381a941703153a891a851a891a4718387a184a18491a981a3818031 box17503_5_gram704_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1849193814381a941703153a891a851a8 box17503_5_gram704_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1 box17503_5_gram704_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381 box17503_5_gram704_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x907660929052605297a192a19081a251a94121505198 box17503_5_gram704_run32_eq (box17503_5_gram704_run40_eq)))))

def box17503_5_gram704 : Tree 11 := .close 43 0x907660929052605297a192a19081a251a9412150519891a4a9439543504354a1978193814381408191a85198a98591a4954384a154a1849193814381a941703153a891a851a891a4718387a184a18491a981a3818031
private theorem box17503_5_gram704_checked : box17503_5_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram702_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram704_run (by decide +kernel)

def box17503_5_gram702 : Tree 11 := .split 4 0x91a4a98191a4a981 1 8 (134978309259830) box17503_5_gram703 box17503_5_gram704
private theorem box17503_5_gram702_checked : box17503_5_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram701_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram702_run box17503_5_gram702_left_eq box17503_5_gram702_right_eq box17503_5_gram703_checked box17503_5_gram704_checked

private def box17503_5_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram701_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a853a8a98595a39381a371a94153a891a891a47183504387a154a140a1a981a381))).map Grid.toRows)
private def box17503_5_gram705_run0 : Option (Grid 11) := box17503_5_gram705_run0Rows.map Grid.ofRows
private theorem box17503_5_gram705_run0_eq : (box17503_5_gram701_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a853a8a98595a39381a371a94153a891a891a47183504387a154a140a1a981a381)) = box17503_5_gram705_run0 := by decide +kernel

private def box17503_5_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram705_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a853a8a98595a39381a371a94153a891a8))).map Grid.toRows)
private def box17503_5_gram705_run8 : Option (Grid 11) := box17503_5_gram705_run8Rows.map Grid.ofRows
private theorem box17503_5_gram705_run8_eq : (box17503_5_gram705_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a853a8a98595a39381a371a94153a891a8)) = box17503_5_gram705_run8 := by decide +kernel

private def box17503_5_gram705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram705_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a8))).map Grid.toRows)
private def box17503_5_gram705_run16 : Option (Grid 11) := box17503_5_gram705_run16Rows.map Grid.ofRows
private theorem box17503_5_gram705_run16_eq : (box17503_5_gram705_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a8)) = box17503_5_gram705_run16 := by decide +kernel

private def box17503_5_gram705_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram705_run16.bind (run row17503Orientation.signs 8 0x905292a1a2519031213051985098329591a4905292a19381))).map Grid.toRows)
private def box17503_5_gram705_run24 : Option (Grid 11) := box17503_5_gram705_run24Rows.map Grid.ofRows
private theorem box17503_5_gram705_run24_eq : (box17503_5_gram705_run16.bind (run row17503Orientation.signs 8 0x905292a1a2519031213051985098329591a4905292a19381)) = box17503_5_gram705_run24 := by decide +kernel

private def box17503_5_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram705_run24.bind (run row17503Orientation.signs 4 0x905292a1a2519031))).map Grid.toRows)
private def box17503_5_gram705_run32 : Option (Grid 11) := box17503_5_gram705_run32Rows.map Grid.ofRows
private theorem box17503_5_gram705_run32_eq : (box17503_5_gram705_run24.bind (run row17503Orientation.signs 4 0x905292a1a2519031)) = box17503_5_gram705_run32 := by decide +kernel

private theorem box17503_5_gram705_run : box17503_5_gram701_right.bind (run row17503Orientation.signs 36 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a853a8a98595a39381a371a94153a891a891a47183504387a154a140a1a981a381) = box17503_5_gram705_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a853a8a98595a39381a371a94153a891a891a47183504387a154a140a1a981a381 box17503_5_gram705_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a853a8a98595a39381a371a94153a891a8 box17503_5_gram705_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a8 box17503_5_gram705_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a2519031213051985098329591a4905292a19381 box17503_5_gram705_run24_eq (box17503_5_gram705_run32_eq))))

def box17503_5_gram705 : Tree 11 := .close 36 0x905292a1a2519031213051985098329591a4905292a19381a94195a891a4a94191a8a98591a495a853a8a98595a39381a371a94153a891a891a47183504387a154a140a1a981a381
private theorem box17503_5_gram705_checked : box17503_5_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram701_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram705_run (by decide +kernel)

def box17503_5_gram701 : Tree 11 := .split 5 0x903153a891a851a8a381 1 10 (158493211937338) box17503_5_gram702 box17503_5_gram705
private theorem box17503_5_gram701_checked : box17503_5_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram695_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram701_run box17503_5_gram701_left_eq box17503_5_gram701_right_eq box17503_5_gram702_checked box17503_5_gram705_checked

def box17503_5_gram695 : Tree 11 := .split 9 0x938191a451a4a98191a440a14381a0818031 8 10 (-107421595418692) box17503_5_gram696 box17503_5_gram701
private theorem box17503_5_gram695_checked : box17503_5_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram695_run box17503_5_gram695_left_eq box17503_5_gram695_right_eq box17503_5_gram696_checked box17503_5_gram701_checked

def box17503_5_gram681 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram682 box17503_5_gram695
private theorem box17503_5_gram681_checked : box17503_5_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram665_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram681_run box17503_5_gram681_left_eq box17503_5_gram681_right_eq box17503_5_gram682_checked box17503_5_gram695_checked

def box17503_5_gram665 : Tree 11 := .split 0 0x0 8 10 (-120189499548354) box17503_5_gram666 box17503_5_gram681
theorem box17503_5_gram665_checked : box17503_5_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram664_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram665_run box17503_5_gram665_left_eq box17503_5_gram665_right_eq box17503_5_gram666_checked box17503_5_gram681_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
