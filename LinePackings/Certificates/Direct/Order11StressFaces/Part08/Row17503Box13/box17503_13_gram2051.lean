module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2050_left.bind (run row17503Orientation.signs 2 0x91a487a1))).map Grid.toRows)
private def box17503_13_gram2051_run0 : Option (Grid 11) := box17503_13_gram2051_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2051_run0_eq : (box17503_13_gram2050_left.bind (run row17503Orientation.signs 2 0x91a487a1)) = box17503_13_gram2051_run0 := by decide +kernel

private theorem box17503_13_gram2051_run : box17503_13_gram2050_left.bind (run row17503Orientation.signs 2 0x91a487a1) = box17503_13_gram2051_run0 :=
  box17503_13_gram2051_run0_eq

private def box17503_13_gram2051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2051_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram2051_left : Option (Grid 11) := box17503_13_gram2051_leftRows.map Grid.ofRows
private theorem box17503_13_gram2051_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2051_run0 0 0 1 8 (128102879811978) false = box17503_13_gram2051_left := by decide +kernel

private def box17503_13_gram2051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2051_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram2051_right : Option (Grid 11) := box17503_13_gram2051_rightRows.map Grid.ofRows
private theorem box17503_13_gram2051_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2051_run0 0 0 1 8 (128102879811978) true = box17503_13_gram2051_right := by decide +kernel

private def box17503_13_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2051_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram2052_run0 : Option (Grid 11) := box17503_13_gram2052_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2052_run0_eq : (box17503_13_gram2051_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram2052_run0 := by decide +kernel

private theorem box17503_13_gram2052_run : box17503_13_gram2051_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram2052_run0 :=
  box17503_13_gram2052_run0_eq

private def box17503_13_gram2052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2052_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2052_left : Option (Grid 11) := box17503_13_gram2052_leftRows.map Grid.ofRows
private theorem box17503_13_gram2052_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2052_run0 0 0 1 10 (187858038704699) false = box17503_13_gram2052_left := by decide +kernel

private def box17503_13_gram2052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2052_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2052_right : Option (Grid 11) := box17503_13_gram2052_rightRows.map Grid.ofRows
private theorem box17503_13_gram2052_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2052_run0 0 0 1 10 (187858038704699) true = box17503_13_gram2052_right := by decide +kernel

private def box17503_13_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2052_left.bind (run row17503Orientation.signs 8 0x903191a451a454a1a981938191a451a4a981a371a031))).map Grid.toRows)
private def box17503_13_gram2053_run0 : Option (Grid 11) := box17503_13_gram2053_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2053_run0_eq : (box17503_13_gram2052_left.bind (run row17503Orientation.signs 8 0x903191a451a454a1a981938191a451a4a981a371a031)) = box17503_13_gram2053_run0 := by decide +kernel

private def box17503_13_gram2053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2053_run0.bind (run row17503Orientation.signs 3 0x903191a451a4))).map Grid.toRows)
private def box17503_13_gram2053_run8 : Option (Grid 11) := box17503_13_gram2053_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2053_run8_eq : (box17503_13_gram2053_run0.bind (run row17503Orientation.signs 3 0x903191a451a4)) = box17503_13_gram2053_run8 := by decide +kernel

private theorem box17503_13_gram2053_run : box17503_13_gram2052_left.bind (run row17503Orientation.signs 11 0x903191a451a454a1a981938191a451a4a981a371a031) = box17503_13_gram2053_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x903191a451a454a1a981938191a451a4a981a371a031 box17503_13_gram2053_run0_eq (box17503_13_gram2053_run8_eq)

private def box17503_13_gram2053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2053_run8 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram2053_left : Option (Grid 11) := box17503_13_gram2053_leftRows.map Grid.ofRows
private theorem box17503_13_gram2053_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2053_run8 0 0 8 10 (-88835589508002) false = box17503_13_gram2053_left := by decide +kernel

private def box17503_13_gram2053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2053_run8 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram2053_right : Option (Grid 11) := box17503_13_gram2053_rightRows.map Grid.ofRows
private theorem box17503_13_gram2053_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2053_run8 0 0 8 10 (-88835589508002) true = box17503_13_gram2053_right := by decide +kernel

private def box17503_13_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2053_left.bind (run row17503Orientation.signs 8 0x6480849091a49081a94153a891a46052a98191a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_13_gram2054_run0 : Option (Grid 11) := box17503_13_gram2054_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2054_run0_eq : (box17503_13_gram2053_left.bind (run row17503Orientation.signs 8 0x6480849091a49081a94153a891a46052a98191a850a886a791a4718387a184a140a1a981a081)) = box17503_13_gram2054_run0 := by decide +kernel

private def box17503_13_gram2054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2054_run0.bind (run row17503Orientation.signs 8 0x6480849091a49081a94153a891a46052a98191a850a8))).map Grid.toRows)
private def box17503_13_gram2054_run8 : Option (Grid 11) := box17503_13_gram2054_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2054_run8_eq : (box17503_13_gram2054_run0.bind (run row17503Orientation.signs 8 0x6480849091a49081a94153a891a46052a98191a850a8)) = box17503_13_gram2054_run8 := by decide +kernel

private def box17503_13_gram2054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2054_run8.bind (run row17503Orientation.signs 3 0x6480849091a4))).map Grid.toRows)
private def box17503_13_gram2054_run16 : Option (Grid 11) := box17503_13_gram2054_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2054_run16_eq : (box17503_13_gram2054_run8.bind (run row17503Orientation.signs 3 0x6480849091a4)) = box17503_13_gram2054_run16 := by decide +kernel

private theorem box17503_13_gram2054_run : box17503_13_gram2053_left.bind (run row17503Orientation.signs 19 0x6480849091a49081a94153a891a46052a98191a850a886a791a4718387a184a140a1a981a081) = box17503_13_gram2054_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x6480849091a49081a94153a891a46052a98191a850a886a791a4718387a184a140a1a981a081 box17503_13_gram2054_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x6480849091a49081a94153a891a46052a98191a850a8 box17503_13_gram2054_run8_eq (box17503_13_gram2054_run16_eq))

private def box17503_13_gram2054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2054_run16 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2054_left : Option (Grid 11) := box17503_13_gram2054_leftRows.map Grid.ofRows
private theorem box17503_13_gram2054_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2054_run16 0 0 1 8 (116080718971593) false = box17503_13_gram2054_left := by decide +kernel

private def box17503_13_gram2054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2054_run16 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2054_right : Option (Grid 11) := box17503_13_gram2054_rightRows.map Grid.ofRows
private theorem box17503_13_gram2054_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2054_run16 0 0 1 8 (116080718971593) true = box17503_13_gram2054_right := by decide +kernel

private def box17503_13_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2054_left.bind (run row17503Orientation.signs 8 0xa840841040966094906260529081408192712150652051a850a891a46084a94384a19781a38193814381a08140818031))).map Grid.toRows)
private def box17503_13_gram2055_run0 : Option (Grid 11) := box17503_13_gram2055_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2055_run0_eq : (box17503_13_gram2054_left.bind (run row17503Orientation.signs 8 0xa840841040966094906260529081408192712150652051a850a891a46084a94384a19781a38193814381a08140818031)) = box17503_13_gram2055_run0 := by decide +kernel

private def box17503_13_gram2055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2055_run0.bind (run row17503Orientation.signs 8 0xa840841040966094906260529081408192712150652051a850a891a46084a943))).map Grid.toRows)
private def box17503_13_gram2055_run8 : Option (Grid 11) := box17503_13_gram2055_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2055_run8_eq : (box17503_13_gram2055_run0.bind (run row17503Orientation.signs 8 0xa840841040966094906260529081408192712150652051a850a891a46084a943)) = box17503_13_gram2055_run8 := by decide +kernel

private def box17503_13_gram2055_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2055_run8.bind (run row17503Orientation.signs 8 0xa8408410409660949062605290814081))).map Grid.toRows)
private def box17503_13_gram2055_run16 : Option (Grid 11) := box17503_13_gram2055_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2055_run16_eq : (box17503_13_gram2055_run8.bind (run row17503Orientation.signs 8 0xa8408410409660949062605290814081)) = box17503_13_gram2055_run16 := by decide +kernel

private theorem box17503_13_gram2055_run : box17503_13_gram2054_left.bind (run row17503Orientation.signs 24 0xa840841040966094906260529081408192712150652051a850a891a46084a94384a19781a38193814381a08140818031) = box17503_13_gram2055_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa840841040966094906260529081408192712150652051a850a891a46084a94384a19781a38193814381a08140818031 box17503_13_gram2055_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa840841040966094906260529081408192712150652051a850a891a46084a943 box17503_13_gram2055_run8_eq (box17503_13_gram2055_run16_eq))

def box17503_13_gram2055 : Tree 11 := .close 24 0xa840841040966094906260529081408192712150652051a850a891a46084a94384a19781a38193814381a08140818031
private theorem box17503_13_gram2055_checked : box17503_13_gram2055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2054_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2055_run (by decide +kernel)

private def box17503_13_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2054_right.bind (run row17503Orientation.signs 8 0x31909180906260529381908192712150652091a851a850a891a451a4608484a354a37183a94387a184a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2056_run0 : Option (Grid 11) := box17503_13_gram2056_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2056_run0_eq : (box17503_13_gram2054_right.bind (run row17503Orientation.signs 8 0x31909180906260529381908192712150652091a851a850a891a451a4608484a354a37183a94387a184a140a19781a38193814381a0818031)) = box17503_13_gram2056_run0 := by decide +kernel

private def box17503_13_gram2056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2056_run0.bind (run row17503Orientation.signs 8 0x31909180906260529381908192712150652091a851a850a891a451a4608484a354a37183a94387a1))).map Grid.toRows)
private def box17503_13_gram2056_run8 : Option (Grid 11) := box17503_13_gram2056_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2056_run8_eq : (box17503_13_gram2056_run0.bind (run row17503Orientation.signs 8 0x31909180906260529381908192712150652091a851a850a891a451a4608484a354a37183a94387a1)) = box17503_13_gram2056_run8 := by decide +kernel

private def box17503_13_gram2056_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2056_run8.bind (run row17503Orientation.signs 8 0x31909180906260529381908192712150652091a851a850a8))).map Grid.toRows)
private def box17503_13_gram2056_run16 : Option (Grid 11) := box17503_13_gram2056_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2056_run16_eq : (box17503_13_gram2056_run8.bind (run row17503Orientation.signs 8 0x31909180906260529381908192712150652091a851a850a8)) = box17503_13_gram2056_run16 := by decide +kernel

private def box17503_13_gram2056_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2056_run16.bind (run row17503Orientation.signs 4 0x3190918090626052))).map Grid.toRows)
private def box17503_13_gram2056_run24 : Option (Grid 11) := box17503_13_gram2056_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2056_run24_eq : (box17503_13_gram2056_run16.bind (run row17503Orientation.signs 4 0x3190918090626052)) = box17503_13_gram2056_run24 := by decide +kernel

private theorem box17503_13_gram2056_run : box17503_13_gram2054_right.bind (run row17503Orientation.signs 28 0x31909180906260529381908192712150652091a851a850a891a451a4608484a354a37183a94387a184a140a19781a38193814381a0818031) = box17503_13_gram2056_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x31909180906260529381908192712150652091a851a850a891a451a4608484a354a37183a94387a184a140a19781a38193814381a0818031 box17503_13_gram2056_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x31909180906260529381908192712150652091a851a850a891a451a4608484a354a37183a94387a1 box17503_13_gram2056_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x31909180906260529381908192712150652091a851a850a8 box17503_13_gram2056_run16_eq (box17503_13_gram2056_run24_eq)))

def box17503_13_gram2056 : Tree 11 := .close 28 0x31909180906260529381908192712150652091a851a850a891a451a4608484a354a37183a94387a184a140a19781a38193814381a0818031
private theorem box17503_13_gram2056_checked : box17503_13_gram2056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2054_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2056_run (by decide +kernel)

def box17503_13_gram2054 : Tree 11 := .split 19 0x6480849091a49081a94153a891a46052a98191a850a886a791a4718387a184a140a1a981a081 1 8 (116080718971593) box17503_13_gram2055 box17503_13_gram2056
private theorem box17503_13_gram2054_checked : box17503_13_gram2054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2053_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2054_run box17503_13_gram2054_left_eq box17503_13_gram2054_right_eq box17503_13_gram2055_checked box17503_13_gram2056_checked

private def box17503_13_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2053_right.bind (run row17503Orientation.signs 6 0x605253a891a850a886a784a1))).map Grid.toRows)
private def box17503_13_gram2057_run0 : Option (Grid 11) := box17503_13_gram2057_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2057_run0_eq : (box17503_13_gram2053_right.bind (run row17503Orientation.signs 6 0x605253a891a850a886a784a1)) = box17503_13_gram2057_run0 := by decide +kernel

private theorem box17503_13_gram2057_run : box17503_13_gram2053_right.bind (run row17503Orientation.signs 6 0x605253a891a850a886a784a1) = box17503_13_gram2057_run0 :=
  box17503_13_gram2057_run0_eq

private def box17503_13_gram2057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2057_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2057_left : Option (Grid 11) := box17503_13_gram2057_leftRows.map Grid.ofRows
private theorem box17503_13_gram2057_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2057_run0 0 0 1 8 (116080718971593) false = box17503_13_gram2057_left := by decide +kernel

private def box17503_13_gram2057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2057_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2057_right : Option (Grid 11) := box17503_13_gram2057_rightRows.map Grid.ofRows
private theorem box17503_13_gram2057_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2057_run0 0 0 1 8 (116080718971593) true = box17503_13_gram2057_right := by decide +kernel

private def box17503_13_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2057_left.bind (run row17503Orientation.signs 8 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081425182a06480a250215051a890a850a891a4a94384a1a3814381a08140818031))).map Grid.toRows)
private def box17503_13_gram2058_run0 : Option (Grid 11) := box17503_13_gram2058_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2058_run0_eq : (box17503_13_gram2057_left.bind (run row17503Orientation.signs 8 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081425182a06480a250215051a890a850a891a4a94384a1a3814381a08140818031)) = box17503_13_gram2058_run0 := by decide +kernel

private def box17503_13_gram2058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2058_run0.bind (run row17503Orientation.signs 8 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081425182a06480a250215051a890a850a8))).map Grid.toRows)
private def box17503_13_gram2058_run8 : Option (Grid 11) := box17503_13_gram2058_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2058_run8_eq : (box17503_13_gram2058_run0.bind (run row17503Orientation.signs 8 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081425182a06480a250215051a890a850a8)) = box17503_13_gram2058_run8 := by decide +kernel

private def box17503_13_gram2058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2058_run8.bind (run row17503Orientation.signs 8 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081))).map Grid.toRows)
private def box17503_13_gram2058_run16 : Option (Grid 11) := box17503_13_gram2058_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2058_run16_eq : (box17503_13_gram2058_run8.bind (run row17503Orientation.signs 8 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081)) = box17503_13_gram2058_run16 := by decide +kernel

private def box17503_13_gram2058_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2058_run16.bind (run row17503Orientation.signs 8 0x2096609492a39062605292a190816480324065204296a2859285))).map Grid.toRows)
private def box17503_13_gram2058_run24 : Option (Grid 11) := box17503_13_gram2058_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2058_run24_eq : (box17503_13_gram2058_run16.bind (run row17503Orientation.signs 8 0x2096609492a39062605292a190816480324065204296a2859285)) = box17503_13_gram2058_run24 := by decide +kernel

private def box17503_13_gram2058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2058_run24.bind (run row17503Orientation.signs 5 0x2096609492a390626052))).map Grid.toRows)
private def box17503_13_gram2058_run32 : Option (Grid 11) := box17503_13_gram2058_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2058_run32_eq : (box17503_13_gram2058_run24.bind (run row17503Orientation.signs 5 0x2096609492a390626052)) = box17503_13_gram2058_run32 := by decide +kernel

private theorem box17503_13_gram2058_run : box17503_13_gram2057_left.bind (run row17503Orientation.signs 37 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081425182a06480a250215051a890a850a891a4a94384a1a3814381a08140818031) = box17503_13_gram2058_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081425182a06480a250215051a890a850a891a4a94384a1a3814381a08140818031 box17503_13_gram2058_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081425182a06480a250215051a890a850a8 box17503_13_gram2058_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081 box17503_13_gram2058_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x2096609492a39062605292a190816480324065204296a2859285 box17503_13_gram2058_run24_eq (box17503_13_gram2058_run32_eq))))

def box17503_13_gram2058 : Tree 11 := .close 37 0x2096609492a39062605292a190816480324065204296a285928591a46084a943954354a1938143814081425182a06480a250215051a890a850a891a4a94384a1a3814381a08140818031
private theorem box17503_13_gram2058_checked : box17503_13_gram2058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2057_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2058_run (by decide +kernel)

private def box17503_13_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2057_right.bind (run row17503Orientation.signs 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a853a851a850a886a795a354a37183a94387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_13_gram2059_run0 : Option (Grid 11) := box17503_13_gram2059_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2059_run0_eq : (box17503_13_gram2057_right.bind (run row17503Orientation.signs 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a853a851a850a886a795a354a37183a94387a184a1a38193814381a08140818031)) = box17503_13_gram2059_run0 := by decide +kernel

private def box17503_13_gram2059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2059_run0.bind (run row17503Orientation.signs 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a853a851a850a886a795a354a37183a943))).map Grid.toRows)
private def box17503_13_gram2059_run8 : Option (Grid 11) := box17503_13_gram2059_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2059_run8_eq : (box17503_13_gram2059_run0.bind (run row17503Orientation.signs 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a853a851a850a886a795a354a37183a943)) = box17503_13_gram2059_run8 := by decide +kernel

private def box17503_13_gram2059_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2059_run8.bind (run row17503Orientation.signs 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a8))).map Grid.toRows)
private def box17503_13_gram2059_run16 : Option (Grid 11) := box17503_13_gram2059_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2059_run16_eq : (box17503_13_gram2059_run8.bind (run row17503Orientation.signs 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a8)) = box17503_13_gram2059_run16 := by decide +kernel

private def box17503_13_gram2059_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2059_run16.bind (run row17503Orientation.signs 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052))).map Grid.toRows)
private def box17503_13_gram2059_run24 : Option (Grid 11) := box17503_13_gram2059_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2059_run24_eq : (box17503_13_gram2059_run16.bind (run row17503Orientation.signs 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052)) = box17503_13_gram2059_run24 := by decide +kernel

private def box17503_13_gram2059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2059_run24.bind (run row17503Orientation.signs 8 0x54324381849032404296928590629271))).map Grid.toRows)
private def box17503_13_gram2059_run32 : Option (Grid 11) := box17503_13_gram2059_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2059_run32_eq : (box17503_13_gram2059_run24.bind (run row17503Orientation.signs 8 0x54324381849032404296928590629271)) = box17503_13_gram2059_run32 := by decide +kernel

private theorem box17503_13_gram2059_run : box17503_13_gram2057_right.bind (run row17503Orientation.signs 40 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a853a851a850a886a795a354a37183a94387a184a1a38193814381a08140818031) = box17503_13_gram2059_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a853a851a850a886a795a354a37183a94387a184a1a38193814381a08140818031 box17503_13_gram2059_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a853a851a850a886a795a354a37183a943 box17503_13_gram2059_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a8 box17503_13_gram2059_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052 box17503_13_gram2059_run24_eq (box17503_13_gram2059_run32_eq))))

def box17503_13_gram2059 : Tree 11 := .close 40 0x5432438184903240429692859062927182a0648095a891a4608454a3a9436052978143814081a25142516480215093a853a851a850a886a795a354a37183a94387a184a1a38193814381a08140818031
private theorem box17503_13_gram2059_checked : box17503_13_gram2059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2057_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2059_run (by decide +kernel)

def box17503_13_gram2057 : Tree 11 := .split 6 0x605253a891a850a886a784a1 1 8 (116080718971593) box17503_13_gram2058 box17503_13_gram2059
private theorem box17503_13_gram2057_checked : box17503_13_gram2057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2053_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2057_run box17503_13_gram2057_left_eq box17503_13_gram2057_right_eq box17503_13_gram2058_checked box17503_13_gram2059_checked

def box17503_13_gram2053 : Tree 11 := .split 11 0x903191a451a454a1a981938191a451a4a981a371a031 8 10 (-88835589508002) box17503_13_gram2054 box17503_13_gram2057
private theorem box17503_13_gram2053_checked : box17503_13_gram2053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2052_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2053_run box17503_13_gram2053_left_eq box17503_13_gram2053_right_eq box17503_13_gram2054_checked box17503_13_gram2057_checked

private def box17503_13_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2052_right.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a943605293814381a37184a082a091a850a886a791a4718387a184a140a1a981a271a041a031))).map Grid.toRows)
private def box17503_13_gram2060_run0 : Option (Grid 11) := box17503_13_gram2060_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2060_run0_eq : (box17503_13_gram2052_right.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a943605293814381a37184a082a091a850a886a791a4718387a184a140a1a981a271a041a031)) = box17503_13_gram2060_run0 := by decide +kernel

private def box17503_13_gram2060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2060_run0.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a943605293814381a37184a082a091a850a886a791a4))).map Grid.toRows)
private def box17503_13_gram2060_run8 : Option (Grid 11) := box17503_13_gram2060_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2060_run8_eq : (box17503_13_gram2060_run0.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a943605293814381a37184a082a091a850a886a791a4)) = box17503_13_gram2060_run8 := by decide +kernel

private def box17503_13_gram2060_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2060_run8.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a94360529381))).map Grid.toRows)
private def box17503_13_gram2060_run16 : Option (Grid 11) := box17503_13_gram2060_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2060_run16_eq : (box17503_13_gram2060_run8.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a94360529381)) = box17503_13_gram2060_run16 := by decide +kernel

private def box17503_13_gram2060_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2060_run16.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938182a0))).map Grid.toRows)
private def box17503_13_gram2060_run24 : Option (Grid 11) := box17503_13_gram2060_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2060_run24_eq : (box17503_13_gram2060_run16.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938182a0)) = box17503_13_gram2060_run24 := by decide +kernel

private theorem box17503_13_gram2060_run : box17503_13_gram2052_right.bind (run row17503Orientation.signs 32 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a943605293814381a37184a082a091a850a886a791a4718387a184a140a1a981a271a041a031) = box17503_13_gram2060_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a943605293814381a37184a082a091a850a886a791a4718387a184a140a1a981a271a041a031 box17503_13_gram2060_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a943605293814381a37184a082a091a850a886a791a4 box17503_13_gram2060_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a94360529381 box17503_13_gram2060_run16_eq (box17503_13_gram2060_run24_eq)))

def box17503_13_gram2060 : Tree 11 := .close 32 0x50424296928595a354a3a943938182a042a0648053a8a28591a4a943605293814381a37184a082a091a850a886a791a4718387a184a140a1a981a271a041a031
private theorem box17503_13_gram2060_checked : box17503_13_gram2060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2052_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2060_run (by decide +kernel)

def box17503_13_gram2052 : Tree 11 := .split 1 0x8031 1 10 (187858038704699) box17503_13_gram2053 box17503_13_gram2060
private theorem box17503_13_gram2052_checked : box17503_13_gram2052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2051_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2052_run box17503_13_gram2052_left_eq box17503_13_gram2052_right_eq box17503_13_gram2053_checked box17503_13_gram2060_checked

private def box17503_13_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2051_right.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a454a1a371a94191a861a8519886a791a451a4718387a184a140a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram2061_run0 : Option (Grid 11) := box17503_13_gram2061_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2061_run0_eq : (box17503_13_gram2051_right.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a454a1a371a94191a861a8519886a791a451a4718387a184a140a1a981a0818031)) = box17503_13_gram2061_run0 := by decide +kernel

private def box17503_13_gram2061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2061_run0.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a454a1a371a94191a861a8519886a791a4))).map Grid.toRows)
private def box17503_13_gram2061_run8 : Option (Grid 11) := box17503_13_gram2061_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2061_run8_eq : (box17503_13_gram2061_run0.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a454a1a371a94191a861a8519886a791a4)) = box17503_13_gram2061_run8 := by decide +kernel

private def box17503_13_gram2061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2061_run8.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a4))).map Grid.toRows)
private def box17503_13_gram2061_run16 : Option (Grid 11) := box17503_13_gram2061_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2061_run16_eq : (box17503_13_gram2061_run8.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a4)) = box17503_13_gram2061_run16 := by decide +kernel

private def box17503_13_gram2061_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2061_run16.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a48491978186716194a941648091a46052))).map Grid.toRows)
private def box17503_13_gram2061_run24 : Option (Grid 11) := box17503_13_gram2061_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2061_run24_eq : (box17503_13_gram2061_run16.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a48491978186716194a941648091a46052)) = box17503_13_gram2061_run24 := by decide +kernel

private def box17503_13_gram2061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2061_run24.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a4))).map Grid.toRows)
private def box17503_13_gram2061_run32 : Option (Grid 11) := box17503_13_gram2061_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2061_run32_eq : (box17503_13_gram2061_run24.bind (run row17503Orientation.signs 8 0x86714251619454a393814381648091a4)) = box17503_13_gram2061_run32 := by decide +kernel

private theorem box17503_13_gram2061_run : box17503_13_gram2051_right.bind (run row17503Orientation.signs 40 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a454a1a371a94191a861a8519886a791a451a4718387a184a140a1a981a0818031) = box17503_13_gram2061_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a454a1a371a94191a861a8519886a791a451a4718387a184a140a1a981a0818031 box17503_13_gram2061_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a454a1a371a94191a861a8519886a791a4 box17503_13_gram2061_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a4 box17503_13_gram2061_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x86714251619454a393814381648091a48491978186716194a941648091a46052 box17503_13_gram2061_run24_eq (box17503_13_gram2061_run32_eq))))

private def box17503_13_gram2061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2061_run32 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2061_left : Option (Grid 11) := box17503_13_gram2061_leftRows.map Grid.ofRows
private theorem box17503_13_gram2061_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2061_run32 0 0 1 10 (187858038704699) false = box17503_13_gram2061_left := by decide +kernel

private def box17503_13_gram2061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2061_run32 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2061_right : Option (Grid 11) := box17503_13_gram2061_rightRows.map Grid.ofRows
private theorem box17503_13_gram2061_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2061_run32 0 0 1 10 (187858038704699) true = box17503_13_gram2061_right := by decide +kernel

private def box17503_13_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2061_left.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2533240429643819271648091a484a140a1a371a271a941a031))).map Grid.toRows)
private def box17503_13_gram2062_run0 : Option (Grid 11) := box17503_13_gram2062_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2062_run0_eq : (box17503_13_gram2061_left.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2533240429643819271648091a484a140a1a371a271a941a031)) = box17503_13_gram2062_run0 := by decide +kernel

private def box17503_13_gram2062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2062_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2533240429643819271))).map Grid.toRows)
private def box17503_13_gram2062_run8 : Option (Grid 11) := box17503_13_gram2062_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2062_run8_eq : (box17503_13_gram2062_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2533240429643819271)) = box17503_13_gram2062_run8 := by decide +kernel

private def box17503_13_gram2062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2062_run8.bind (run row17503Orientation.signs 4 0xa142213032a94296))).map Grid.toRows)
private def box17503_13_gram2062_run16 : Option (Grid 11) := box17503_13_gram2062_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2062_run16_eq : (box17503_13_gram2062_run8.bind (run row17503Orientation.signs 4 0xa142213032a94296)) = box17503_13_gram2062_run16 := by decide +kernel

private theorem box17503_13_gram2062_run : box17503_13_gram2061_left.bind (run row17503Orientation.signs 20 0xa142213032a94296a28592a382a3a2533240429643819271648091a484a140a1a371a271a941a031) = box17503_13_gram2062_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa142213032a94296a28592a382a3a2533240429643819271648091a484a140a1a371a271a941a031 box17503_13_gram2062_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa142213032a94296a28592a382a3a2533240429643819271 box17503_13_gram2062_run8_eq (box17503_13_gram2062_run16_eq))

def box17503_13_gram2062 : Tree 11 := .close 20 0xa142213032a94296a28592a382a3a2533240429643819271648091a484a140a1a371a271a941a031
private theorem box17503_13_gram2062_checked : box17503_13_gram2062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2061_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2062_run (by decide +kernel)

private def box17503_13_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2061_right.bind (run row17503Orientation.signs 8 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187429691a4619495a354a392a381a3a18387a140a1a981a081a371a271a0316480))).map Grid.toRows)
private def box17503_13_gram2063_run0 : Option (Grid 11) := box17503_13_gram2063_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2063_run0_eq : (box17503_13_gram2061_right.bind (run row17503Orientation.signs 8 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187429691a4619495a354a392a381a3a18387a140a1a981a081a371a271a0316480)) = box17503_13_gram2063_run0 := by decide +kernel

private def box17503_13_gram2063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2063_run0.bind (run row17503Orientation.signs 8 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187429691a4619495a354a392a381a3a183))).map Grid.toRows)
private def box17503_13_gram2063_run8 : Option (Grid 11) := box17503_13_gram2063_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2063_run8_eq : (box17503_13_gram2063_run0.bind (run row17503Orientation.signs 8 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187429691a4619495a354a392a381a3a183)) = box17503_13_gram2063_run8 := by decide +kernel

private def box17503_13_gram2063_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2063_run8.bind (run row17503Orientation.signs 8 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187))).map Grid.toRows)
private def box17503_13_gram2063_run16 : Option (Grid 11) := box17503_13_gram2063_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2063_run16_eq : (box17503_13_gram2063_run8.bind (run row17503Orientation.signs 8 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187)) = box17503_13_gram2063_run16 := by decide +kernel

private def box17503_13_gram2063_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2063_run16.bind (run row17503Orientation.signs 8 0x9052504240a1a0819081927197617261a031))).map Grid.toRows)
private def box17503_13_gram2063_run24 : Option (Grid 11) := box17503_13_gram2063_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2063_run24_eq : (box17503_13_gram2063_run16.bind (run row17503Orientation.signs 8 0x9052504240a1a0819081927197617261a031)) = box17503_13_gram2063_run24 := by decide +kernel

private def box17503_13_gram2063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2063_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram2063_run32 : Option (Grid 11) := box17503_13_gram2063_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2063_run32_eq : (box17503_13_gram2063_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram2063_run32 := by decide +kernel

private theorem box17503_13_gram2063_run : box17503_13_gram2061_right.bind (run row17503Orientation.signs 33 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187429691a4619495a354a392a381a3a18387a140a1a981a081a371a271a0316480) = box17503_13_gram2063_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187429691a4619495a354a392a381a3a18387a140a1a981a081a371a271a0316480 box17503_13_gram2063_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187429691a4619495a354a392a381a3a183 box17503_13_gram2063_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187 box17503_13_gram2063_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9052504240a1a0819081927197617261a031 box17503_13_gram2063_run24_eq (box17503_13_gram2063_run32_eq))))

def box17503_13_gram2063 : Tree 11 := .close 33 0x9052504240a1a0819081927197617261a0319031803121a0a250a24091a850a86187429691a4619495a354a392a381a3a18387a140a1a981a081a371a271a0316480
private theorem box17503_13_gram2063_checked : box17503_13_gram2063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2061_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2063_run (by decide +kernel)

def box17503_13_gram2061 : Tree 11 := .split 40 0x86714251619454a393814381648091a48491978186716194a941648091a4605250a8a941503153a8519891a451a450a454a1a371a94191a861a8519886a791a451a4718387a184a140a1a981a0818031 1 10 (187858038704699) box17503_13_gram2062 box17503_13_gram2063
private theorem box17503_13_gram2061_checked : box17503_13_gram2061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2051_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2061_run box17503_13_gram2061_left_eq box17503_13_gram2061_right_eq box17503_13_gram2062_checked box17503_13_gram2063_checked

def box17503_13_gram2051 : Tree 11 := .split 2 0x91a487a1 1 8 (128102879811978) box17503_13_gram2052 box17503_13_gram2061
theorem box17503_13_gram2051_checked : box17503_13_gram2051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2050_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2051_run box17503_13_gram2051_left_eq box17503_13_gram2051_right_eq box17503_13_gram2052_checked box17503_13_gram2061_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
