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
private theorem box17503_12_gram1906_run : box17503_12_gram1892_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1892_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1892_right

private def box17503_12_gram1906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1892_right 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1906_left : Option (Grid 11) := box17503_12_gram1906_leftRows.map Grid.ofRows
private theorem box17503_12_gram1906_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1892_right 0 0 1 8 (127412003606019) false = box17503_12_gram1906_left := by decide +kernel

private def box17503_12_gram1906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1892_right 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1906_right : Option (Grid 11) := box17503_12_gram1906_rightRows.map Grid.ofRows
private theorem box17503_12_gram1906_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1892_right 0 0 1 8 (127412003606019) true = box17503_12_gram1906_right := by decide +kernel

private def box17503_12_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1906_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1907_run0 : Option (Grid 11) := box17503_12_gram1907_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1907_run0_eq : (box17503_12_gram1906_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1907_run0 := by decide +kernel

private theorem box17503_12_gram1907_run : box17503_12_gram1906_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1907_run0 :=
  box17503_12_gram1907_run0_eq

private def box17503_12_gram1907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1907_run0 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram1907_left : Option (Grid 11) := box17503_12_gram1907_leftRows.map Grid.ofRows
private theorem box17503_12_gram1907_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1907_run0 0 0 1 10 (187378836967208) false = box17503_12_gram1907_left := by decide +kernel

private def box17503_12_gram1907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1907_run0 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram1907_right : Option (Grid 11) := box17503_12_gram1907_rightRows.map Grid.ofRows
private theorem box17503_12_gram1907_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1907_run0 0 0 1 10 (187378836967208) true = box17503_12_gram1907_right := by decide +kernel

private def box17503_12_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1907_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081))).map Grid.toRows)
private def box17503_12_gram1908_run0 : Option (Grid 11) := box17503_12_gram1908_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1908_run0_eq : (box17503_12_gram1907_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081)) = box17503_12_gram1908_run0 := by decide +kernel

private theorem box17503_12_gram1908_run : box17503_12_gram1907_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081) = box17503_12_gram1908_run0 :=
  box17503_12_gram1908_run0_eq

private def box17503_12_gram1908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1908_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1908_left : Option (Grid 11) := box17503_12_gram1908_leftRows.map Grid.ofRows
private theorem box17503_12_gram1908_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1908_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1908_left := by decide +kernel

private def box17503_12_gram1908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1908_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1908_right : Option (Grid 11) := box17503_12_gram1908_rightRows.map Grid.ofRows
private theorem box17503_12_gram1908_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1908_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1908_right := by decide +kernel

private def box17503_12_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1908_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28582a0a25151a891a484a1))).map Grid.toRows)
private def box17503_12_gram1909_run0 : Option (Grid 11) := box17503_12_gram1909_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1909_run0_eq : (box17503_12_gram1908_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28582a0a25151a891a484a1)) = box17503_12_gram1909_run0 := by decide +kernel

private def box17503_12_gram1909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1909_run0.bind (run row17503Orientation.signs 2 0xa28591a4))).map Grid.toRows)
private def box17503_12_gram1909_run8 : Option (Grid 11) := box17503_12_gram1909_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1909_run8_eq : (box17503_12_gram1909_run0.bind (run row17503Orientation.signs 2 0xa28591a4)) = box17503_12_gram1909_run8 := by decide +kernel

private theorem box17503_12_gram1909_run : box17503_12_gram1908_left.bind (run row17503Orientation.signs 10 0xa28591a4a98182a0a28582a0a25151a891a484a1) = box17503_12_gram1909_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28591a4a98182a0a28582a0a25151a891a484a1 box17503_12_gram1909_run0_eq (box17503_12_gram1909_run8_eq)

private def box17503_12_gram1909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1909_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1909_left : Option (Grid 11) := box17503_12_gram1909_leftRows.map Grid.ofRows
private theorem box17503_12_gram1909_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1909_run8 0 0 1 8 (115346340908974) false = box17503_12_gram1909_left := by decide +kernel

private def box17503_12_gram1909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1909_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1909_right : Option (Grid 11) := box17503_12_gram1909_rightRows.map Grid.ofRows
private theorem box17503_12_gram1909_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1909_run8 0 0 1 8 (115346340908974) true = box17503_12_gram1909_right := by decide +kernel

private def box17503_12_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1909_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a92092a8a2859285a94395439062605254a1a98193814381908182a053a850a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1910_run0 : Option (Grid 11) := box17503_12_gram1910_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1910_run0_eq : (box17503_12_gram1909_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a92092a8a2859285a94395439062605254a1a98193814381908182a053a850a891849084908384a140a1a3819381a0818031)) = box17503_12_gram1910_run0 := by decide +kernel

private def box17503_12_gram1910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1910_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a92092a8a2859285a94395439062605254a1a98193814381908182a053a850a89184))).map Grid.toRows)
private def box17503_12_gram1910_run8 : Option (Grid 11) := box17503_12_gram1910_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1910_run8_eq : (box17503_12_gram1910_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a92092a8a2859285a94395439062605254a1a98193814381908182a053a850a89184)) = box17503_12_gram1910_run8 := by decide +kernel

private def box17503_12_gram1910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1910_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a92092a8a2859285a94395439062605254a1))).map Grid.toRows)
private def box17503_12_gram1910_run16 : Option (Grid 11) := box17503_12_gram1910_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1910_run16_eq : (box17503_12_gram1910_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a92092a8a2859285a94395439062605254a1)) = box17503_12_gram1910_run16 := by decide +kernel

private def box17503_12_gram1910_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1910_run16.bind (run row17503Orientation.signs 4 0x90a2a0929052a920))).map Grid.toRows)
private def box17503_12_gram1910_run24 : Option (Grid 11) := box17503_12_gram1910_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1910_run24_eq : (box17503_12_gram1910_run16.bind (run row17503Orientation.signs 4 0x90a2a0929052a920)) = box17503_12_gram1910_run24 := by decide +kernel

private theorem box17503_12_gram1910_run : box17503_12_gram1909_left.bind (run row17503Orientation.signs 28 0x90a2a0929052a92092a8a2859285a94395439062605254a1a98193814381908182a053a850a891849084908384a140a1a3819381a0818031) = box17503_12_gram1910_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90a2a0929052a92092a8a2859285a94395439062605254a1a98193814381908182a053a850a891849084908384a140a1a3819381a0818031 box17503_12_gram1910_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90a2a0929052a92092a8a2859285a94395439062605254a1a98193814381908182a053a850a89184 box17503_12_gram1910_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a0929052a92092a8a2859285a94395439062605254a1 box17503_12_gram1910_run16_eq (box17503_12_gram1910_run24_eq)))

def box17503_12_gram1910 : Tree 11 := .close 28 0x90a2a0929052a92092a8a2859285a94395439062605254a1a98193814381908182a053a850a891849084908384a140a1a3819381a0818031
private theorem box17503_12_gram1910_checked : box17503_12_gram1910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1909_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1910_run (by decide +kernel)

private def box17503_12_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1909_right.bind (run row17503Orientation.signs 8 0x90a29081a94191809052908192a8a285928591a4a943954354a1438182a093a853a890a850a89083a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1911_run0 : Option (Grid 11) := box17503_12_gram1911_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1911_run0_eq : (box17503_12_gram1909_right.bind (run row17503Orientation.signs 8 0x90a29081a94191809052908192a8a285928591a4a943954354a1438182a093a853a890a850a89083a94384a1a981a38193814381a0818031)) = box17503_12_gram1911_run0 := by decide +kernel

private def box17503_12_gram1911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1911_run0.bind (run row17503Orientation.signs 8 0x90a29081a94191809052908192a8a285928591a4a943954354a1438182a093a853a890a850a89083))).map Grid.toRows)
private def box17503_12_gram1911_run8 : Option (Grid 11) := box17503_12_gram1911_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1911_run8_eq : (box17503_12_gram1911_run0.bind (run row17503Orientation.signs 8 0x90a29081a94191809052908192a8a285928591a4a943954354a1438182a093a853a890a850a89083)) = box17503_12_gram1911_run8 := by decide +kernel

private def box17503_12_gram1911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1911_run8.bind (run row17503Orientation.signs 8 0x90a29081a94191809052908192a8a285928591a4a9439543))).map Grid.toRows)
private def box17503_12_gram1911_run16 : Option (Grid 11) := box17503_12_gram1911_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1911_run16_eq : (box17503_12_gram1911_run8.bind (run row17503Orientation.signs 8 0x90a29081a94191809052908192a8a285928591a4a9439543)) = box17503_12_gram1911_run16 := by decide +kernel

private def box17503_12_gram1911_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1911_run16.bind (run row17503Orientation.signs 4 0x90a29081a9419180))).map Grid.toRows)
private def box17503_12_gram1911_run24 : Option (Grid 11) := box17503_12_gram1911_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1911_run24_eq : (box17503_12_gram1911_run16.bind (run row17503Orientation.signs 4 0x90a29081a9419180)) = box17503_12_gram1911_run24 := by decide +kernel

private theorem box17503_12_gram1911_run : box17503_12_gram1909_right.bind (run row17503Orientation.signs 28 0x90a29081a94191809052908192a8a285928591a4a943954354a1438182a093a853a890a850a89083a94384a1a981a38193814381a0818031) = box17503_12_gram1911_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90a29081a94191809052908192a8a285928591a4a943954354a1438182a093a853a890a850a89083a94384a1a981a38193814381a0818031 box17503_12_gram1911_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90a29081a94191809052908192a8a285928591a4a943954354a1438182a093a853a890a850a89083 box17503_12_gram1911_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90a29081a94191809052908192a8a285928591a4a9439543 box17503_12_gram1911_run16_eq (box17503_12_gram1911_run24_eq)))

def box17503_12_gram1911 : Tree 11 := .close 28 0x90a29081a94191809052908192a8a285928591a4a943954354a1438182a093a853a890a850a89083a94384a1a981a38193814381a0818031
private theorem box17503_12_gram1911_checked : box17503_12_gram1911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1909_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1911_run (by decide +kernel)

def box17503_12_gram1909 : Tree 11 := .split 10 0xa28591a4a98182a0a28582a0a25151a891a484a1 1 8 (115346340908974) box17503_12_gram1910 box17503_12_gram1911
private theorem box17503_12_gram1909_checked : box17503_12_gram1909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1908_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1909_run box17503_12_gram1909_left_eq box17503_12_gram1909_right_eq box17503_12_gram1910_checked box17503_12_gram1911_checked

private def box17503_12_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1908_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a081))).map Grid.toRows)
private def box17503_12_gram1912_run0 : Option (Grid 11) := box17503_12_gram1912_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1912_run0_eq : (box17503_12_gram1908_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a081)) = box17503_12_gram1912_run0 := by decide +kernel

private theorem box17503_12_gram1912_run : box17503_12_gram1908_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a081) = box17503_12_gram1912_run0 :=
  box17503_12_gram1912_run0_eq

private def box17503_12_gram1912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1912_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1912_left : Option (Grid 11) := box17503_12_gram1912_leftRows.map Grid.ofRows
private theorem box17503_12_gram1912_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1912_run0 0 0 1 8 (115346340908974) false = box17503_12_gram1912_left := by decide +kernel

private def box17503_12_gram1912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1912_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1912_right : Option (Grid 11) := box17503_12_gram1912_rightRows.map Grid.ofRows
private theorem box17503_12_gram1912_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1912_run0 0 0 1 8 (115346340908974) true = box17503_12_gram1912_right := by decide +kernel

private def box17503_12_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1912_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a943a932a9819381438182a032a04310918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1913_run0 : Option (Grid 11) := box17503_12_gram1913_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1913_run0_eq : (box17503_12_gram1912_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a943a932a9819381438182a032a04310918484a140a1a381a0818031)) = box17503_12_gram1913_run0 := by decide +kernel

private def box17503_12_gram1913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1913_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a943a932a9819381438182a0))).map Grid.toRows)
private def box17503_12_gram1913_run8 : Option (Grid 11) := box17503_12_gram1913_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1913_run8_eq : (box17503_12_gram1913_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a943a932a9819381438182a0)) = box17503_12_gram1913_run8 := by decide +kernel

private def box17503_12_gram1913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1913_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_12_gram1913_run16 : Option (Grid 11) := box17503_12_gram1913_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1913_run16_eq : (box17503_12_gram1913_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_12_gram1913_run16 := by decide +kernel

private theorem box17503_12_gram1913_run : box17503_12_gram1912_left.bind (run row17503Orientation.signs 20 0x312032a921a993a8a28591a4a943a932a9819381438182a032a04310918484a140a1a381a0818031) = box17503_12_gram1913_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a8a28591a4a943a932a9819381438182a032a04310918484a140a1a381a0818031 box17503_12_gram1913_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a8a28591a4a943a932a9819381438182a0 box17503_12_gram1913_run8_eq (box17503_12_gram1913_run16_eq))

def box17503_12_gram1913 : Tree 11 := .close 20 0x312032a921a993a8a28591a4a943a932a9819381438182a032a04310918484a140a1a381a0818031
private theorem box17503_12_gram1913_checked : box17503_12_gram1913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1912_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1913_run (by decide +kernel)

private def box17503_12_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1912_right.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a98193814381408153a851a850a8918484a1a381))).map Grid.toRows)
private def box17503_12_gram1914_run0 : Option (Grid 11) := box17503_12_gram1914_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1914_run0_eq : (box17503_12_gram1912_right.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a98193814381408153a851a850a8918484a1a381)) = box17503_12_gram1914_run0 := by decide +kernel

private def box17503_12_gram1914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1914_run0.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381))).map Grid.toRows)
private def box17503_12_gram1914_run8 : Option (Grid 11) := box17503_12_gram1914_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1914_run8_eq : (box17503_12_gram1914_run0.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381)) = box17503_12_gram1914_run8 := by decide +kernel

private def box17503_12_gram1914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1914_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram1914_run16 : Option (Grid 11) := box17503_12_gram1914_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1914_run16_eq : (box17503_12_gram1914_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram1914_run16 := by decide +kernel

private theorem box17503_12_gram1914_run : box17503_12_gram1912_right.bind (run row17503Orientation.signs 17 0x8094905292a89285a943954354a1a98193814381408153a851a850a8918484a1a381) = box17503_12_gram1914_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a89285a943954354a1a98193814381408153a851a850a8918484a1a381 box17503_12_gram1914_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a89285a943954354a1a9819381 box17503_12_gram1914_run8_eq (box17503_12_gram1914_run16_eq))

def box17503_12_gram1914 : Tree 11 := .close 17 0x8094905292a89285a943954354a1a98193814381408153a851a850a8918484a1a381
private theorem box17503_12_gram1914_checked : box17503_12_gram1914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1912_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1914_run (by decide +kernel)

def box17503_12_gram1912 : Tree 11 := .split 7 0xa28582a0a28582a0a28582a0a081 1 8 (115346340908974) box17503_12_gram1913 box17503_12_gram1914
private theorem box17503_12_gram1912_checked : box17503_12_gram1912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1908_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1912_run box17503_12_gram1912_left_eq box17503_12_gram1912_right_eq box17503_12_gram1913_checked box17503_12_gram1914_checked

def box17503_12_gram1908 : Tree 11 := .split 4 0x51a454a151a4a081 8 10 (-63107408756384) box17503_12_gram1909 box17503_12_gram1912
private theorem box17503_12_gram1908_checked : box17503_12_gram1908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1907_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1908_run box17503_12_gram1908_left_eq box17503_12_gram1908_right_eq box17503_12_gram1909_checked box17503_12_gram1912_checked

private def box17503_12_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1907_right.bind (run row17503Orientation.signs 8 0x82a0a28551a482a0a27150a4718387a140a1a041a031))).map Grid.toRows)
private def box17503_12_gram1915_run0 : Option (Grid 11) := box17503_12_gram1915_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1915_run0_eq : (box17503_12_gram1907_right.bind (run row17503Orientation.signs 8 0x82a0a28551a482a0a27150a4718387a140a1a041a031)) = box17503_12_gram1915_run0 := by decide +kernel

private def box17503_12_gram1915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1915_run0.bind (run row17503Orientation.signs 3 0x82a0a28551a4))).map Grid.toRows)
private def box17503_12_gram1915_run8 : Option (Grid 11) := box17503_12_gram1915_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1915_run8_eq : (box17503_12_gram1915_run0.bind (run row17503Orientation.signs 3 0x82a0a28551a4)) = box17503_12_gram1915_run8 := by decide +kernel

private theorem box17503_12_gram1915_run : box17503_12_gram1907_right.bind (run row17503Orientation.signs 11 0x82a0a28551a482a0a27150a4718387a140a1a041a031) = box17503_12_gram1915_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a0a28551a482a0a27150a4718387a140a1a041a031 box17503_12_gram1915_run0_eq (box17503_12_gram1915_run8_eq)

private def box17503_12_gram1915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1915_run8 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1915_left : Option (Grid 11) := box17503_12_gram1915_leftRows.map Grid.ofRows
private theorem box17503_12_gram1915_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1915_run8 0 0 8 10 (-63107408756384) false = box17503_12_gram1915_left := by decide +kernel

private def box17503_12_gram1915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1915_run8 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1915_right : Option (Grid 11) := box17503_12_gram1915_rightRows.map Grid.ofRows
private theorem box17503_12_gram1915_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1915_run8 0 0 8 10 (-63107408756384) true = box17503_12_gram1915_right := by decide +kernel

private def box17503_12_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1915_left.bind (run row17503Orientation.signs 8 0x648091a4a98191a4a981321053a886a791a4605254a1a981a37121a091a850a8a28591a4718387a184a1a981))).map Grid.toRows)
private def box17503_12_gram1916_run0 : Option (Grid 11) := box17503_12_gram1916_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1916_run0_eq : (box17503_12_gram1915_left.bind (run row17503Orientation.signs 8 0x648091a4a98191a4a981321053a886a791a4605254a1a981a37121a091a850a8a28591a4718387a184a1a981)) = box17503_12_gram1916_run0 := by decide +kernel

private def box17503_12_gram1916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1916_run0.bind (run row17503Orientation.signs 8 0x648091a4a98191a4a981321053a886a791a4605254a1a981a37121a0))).map Grid.toRows)
private def box17503_12_gram1916_run8 : Option (Grid 11) := box17503_12_gram1916_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1916_run8_eq : (box17503_12_gram1916_run0.bind (run row17503Orientation.signs 8 0x648091a4a98191a4a981321053a886a791a4605254a1a981a37121a0)) = box17503_12_gram1916_run8 := by decide +kernel

private def box17503_12_gram1916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1916_run8.bind (run row17503Orientation.signs 6 0x648091a4a98191a4a9813210))).map Grid.toRows)
private def box17503_12_gram1916_run16 : Option (Grid 11) := box17503_12_gram1916_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1916_run16_eq : (box17503_12_gram1916_run8.bind (run row17503Orientation.signs 6 0x648091a4a98191a4a9813210)) = box17503_12_gram1916_run16 := by decide +kernel

private theorem box17503_12_gram1916_run : box17503_12_gram1915_left.bind (run row17503Orientation.signs 22 0x648091a4a98191a4a981321053a886a791a4605254a1a981a37121a091a850a8a28591a4718387a184a1a981) = box17503_12_gram1916_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x648091a4a98191a4a981321053a886a791a4605254a1a981a37121a091a850a8a28591a4718387a184a1a981 box17503_12_gram1916_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x648091a4a98191a4a981321053a886a791a4605254a1a981a37121a0 box17503_12_gram1916_run8_eq (box17503_12_gram1916_run16_eq))

private def box17503_12_gram1916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1916_run16 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1916_left : Option (Grid 11) := box17503_12_gram1916_leftRows.map Grid.ofRows
private theorem box17503_12_gram1916_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1916_run16 0 0 1 8 (115346340908974) false = box17503_12_gram1916_left := by decide +kernel

private def box17503_12_gram1916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1916_run16 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1916_right : Option (Grid 11) := box17503_12_gram1916_rightRows.map Grid.ofRows
private theorem box17503_12_gram1916_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1916_run16 0 0 1 8 (115346340908974) true = box17503_12_gram1916_right := by decide +kernel

private def box17503_12_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1916_left.bind (run row17503Orientation.signs 8 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1917_run0 : Option (Grid 11) := box17503_12_gram1917_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1917_run0_eq : (box17503_12_gram1916_left.bind (run row17503Orientation.signs 8 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031)) = box17503_12_gram1917_run0 := by decide +kernel

private def box17503_12_gram1917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1917_run0.bind (run row17503Orientation.signs 6 0x5042408142a050a8429654a3))).map Grid.toRows)
private def box17503_12_gram1917_run8 : Option (Grid 11) := box17503_12_gram1917_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1917_run8_eq : (box17503_12_gram1917_run0.bind (run row17503Orientation.signs 6 0x5042408142a050a8429654a3)) = box17503_12_gram1917_run8 := by decide +kernel

private theorem box17503_12_gram1917_run : box17503_12_gram1916_left.bind (run row17503Orientation.signs 14 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031) = box17503_12_gram1917_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031 box17503_12_gram1917_run0_eq (box17503_12_gram1917_run8_eq)

def box17503_12_gram1917 : Tree 11 := .close 14 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031
private theorem box17503_12_gram1917_checked : box17503_12_gram1917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1916_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1917_run (by decide +kernel)

private def box17503_12_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1916_right.bind (run row17503Orientation.signs 8 0x504242a0429654a392a3a94340a1a38193814381a081))).map Grid.toRows)
private def box17503_12_gram1918_run0 : Option (Grid 11) := box17503_12_gram1918_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1918_run0_eq : (box17503_12_gram1916_right.bind (run row17503Orientation.signs 8 0x504242a0429654a392a3a94340a1a38193814381a081)) = box17503_12_gram1918_run0 := by decide +kernel

private def box17503_12_gram1918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1918_run0.bind (run row17503Orientation.signs 3 0x504242a04296))).map Grid.toRows)
private def box17503_12_gram1918_run8 : Option (Grid 11) := box17503_12_gram1918_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1918_run8_eq : (box17503_12_gram1918_run0.bind (run row17503Orientation.signs 3 0x504242a04296)) = box17503_12_gram1918_run8 := by decide +kernel

private theorem box17503_12_gram1918_run : box17503_12_gram1916_right.bind (run row17503Orientation.signs 11 0x504242a0429654a392a3a94340a1a38193814381a081) = box17503_12_gram1918_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x504242a0429654a392a3a94340a1a38193814381a081 box17503_12_gram1918_run0_eq (box17503_12_gram1918_run8_eq)

def box17503_12_gram1918 : Tree 11 := .close 11 0x504242a0429654a392a3a94340a1a38193814381a081
private theorem box17503_12_gram1918_checked : box17503_12_gram1918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1916_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1918_run (by decide +kernel)

def box17503_12_gram1916 : Tree 11 := .split 22 0x648091a4a98191a4a981321053a886a791a4605254a1a981a37121a091a850a8a28591a4718387a184a1a981 1 8 (115346340908974) box17503_12_gram1917 box17503_12_gram1918
private theorem box17503_12_gram1916_checked : box17503_12_gram1916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1915_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1916_run box17503_12_gram1916_left_eq box17503_12_gram1916_right_eq box17503_12_gram1917_checked box17503_12_gram1918_checked

private def box17503_12_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1915_right.bind (run row17503Orientation.signs 7 0x87a3a371605250a8a28540a1a081))).map Grid.toRows)
private def box17503_12_gram1919_run0 : Option (Grid 11) := box17503_12_gram1919_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1919_run0_eq : (box17503_12_gram1915_right.bind (run row17503Orientation.signs 7 0x87a3a371605250a8a28540a1a081)) = box17503_12_gram1919_run0 := by decide +kernel

private theorem box17503_12_gram1919_run : box17503_12_gram1915_right.bind (run row17503Orientation.signs 7 0x87a3a371605250a8a28540a1a081) = box17503_12_gram1919_run0 :=
  box17503_12_gram1919_run0_eq

private def box17503_12_gram1919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1919_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1919_left : Option (Grid 11) := box17503_12_gram1919_leftRows.map Grid.ofRows
private theorem box17503_12_gram1919_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1919_run0 0 0 1 8 (115346340908974) false = box17503_12_gram1919_left := by decide +kernel

private def box17503_12_gram1919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1919_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1919_right : Option (Grid 11) := box17503_12_gram1919_rightRows.map Grid.ofRows
private theorem box17503_12_gram1919_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1919_run0 0 0 1 8 (115346340908974) true = box17503_12_gram1919_right := by decide +kernel

private def box17503_12_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1919_left.bind (run row17503Orientation.signs 8 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a285928595a3a943a9819381438182a042a032a0431053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1920_run0 : Option (Grid 11) := box17503_12_gram1920_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1920_run0_eq : (box17503_12_gram1919_left.bind (run row17503Orientation.signs 8 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a285928595a3a943a9819381438182a042a032a0431053a8918484a140a1a381a0818031)) = box17503_12_gram1920_run0 := by decide +kernel

private def box17503_12_gram1920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1920_run0.bind (run row17503Orientation.signs 8 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a285928595a3a943a9819381438182a042a032a0))).map Grid.toRows)
private def box17503_12_gram1920_run8 : Option (Grid 11) := box17503_12_gram1920_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1920_run8_eq : (box17503_12_gram1920_run0.bind (run row17503Orientation.signs 8 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a285928595a3a943a9819381438182a042a032a0)) = box17503_12_gram1920_run8 := by decide +kernel

private def box17503_12_gram1920_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1920_run8.bind (run row17503Orientation.signs 8 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a2859285))).map Grid.toRows)
private def box17503_12_gram1920_run16 : Option (Grid 11) := box17503_12_gram1920_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1920_run16_eq : (box17503_12_gram1920_run8.bind (run row17503Orientation.signs 8 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a2859285)) = box17503_12_gram1920_run16 := by decide +kernel

private def box17503_12_gram1920_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1920_run16.bind (run row17503Orientation.signs 8 0x904393a290a243929052934242a192814081843182314321))).map Grid.toRows)
private def box17503_12_gram1920_run24 : Option (Grid 11) := box17503_12_gram1920_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1920_run24_eq : (box17503_12_gram1920_run16.bind (run row17503Orientation.signs 8 0x904393a290a243929052934242a192814081843182314321)) = box17503_12_gram1920_run24 := by decide +kernel

private def box17503_12_gram1920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1920_run24.bind (run row17503Orientation.signs 4 0x904393a290a24392))).map Grid.toRows)
private def box17503_12_gram1920_run32 : Option (Grid 11) := box17503_12_gram1920_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1920_run32_eq : (box17503_12_gram1920_run24.bind (run row17503Orientation.signs 4 0x904393a290a24392)) = box17503_12_gram1920_run32 := by decide +kernel

private theorem box17503_12_gram1920_run : box17503_12_gram1919_left.bind (run row17503Orientation.signs 36 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a285928595a3a943a9819381438182a042a032a0431053a8918484a140a1a381a0818031) = box17503_12_gram1920_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a285928595a3a943a9819381438182a042a032a0431053a8918484a140a1a381a0818031 box17503_12_gram1920_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a285928595a3a943a9819381438182a042a032a0 box17503_12_gram1920_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a2859285 box17503_12_gram1920_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x904393a290a243929052934242a192814081843182314321 box17503_12_gram1920_run24_eq (box17503_12_gram1920_run32_eq))))

def box17503_12_gram1920 : Tree 11 := .close 36 0x904393a290a243929052934242a19281408184318231432132804230213032a993a84298a285928595a3a943a9819381438182a042a032a0431053a8918484a140a1a381a0818031
private theorem box17503_12_gram1920_checked : box17503_12_gram1920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1919_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1920_run (by decide +kernel)

private def box17503_12_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1919_right.bind (run row17503Orientation.signs 8 0xa431432032a993a84296a285928595a3a943a981938143814081a37182a0648053a891a886a79184718387a184a18031))).map Grid.toRows)
private def box17503_12_gram1921_run0 : Option (Grid 11) := box17503_12_gram1921_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1921_run0_eq : (box17503_12_gram1919_right.bind (run row17503Orientation.signs 8 0xa431432032a993a84296a285928595a3a943a981938143814081a37182a0648053a891a886a79184718387a184a18031)) = box17503_12_gram1921_run0 := by decide +kernel

private def box17503_12_gram1921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1921_run0.bind (run row17503Orientation.signs 8 0xa431432032a993a84296a285928595a3a943a981938143814081a37182a06480))).map Grid.toRows)
private def box17503_12_gram1921_run8 : Option (Grid 11) := box17503_12_gram1921_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1921_run8_eq : (box17503_12_gram1921_run0.bind (run row17503Orientation.signs 8 0xa431432032a993a84296a285928595a3a943a981938143814081a37182a06480)) = box17503_12_gram1921_run8 := by decide +kernel

private def box17503_12_gram1921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1921_run8.bind (run row17503Orientation.signs 8 0xa431432032a993a84296a285928595a3))).map Grid.toRows)
private def box17503_12_gram1921_run16 : Option (Grid 11) := box17503_12_gram1921_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1921_run16_eq : (box17503_12_gram1921_run8.bind (run row17503Orientation.signs 8 0xa431432032a993a84296a285928595a3)) = box17503_12_gram1921_run16 := by decide +kernel

private theorem box17503_12_gram1921_run : box17503_12_gram1919_right.bind (run row17503Orientation.signs 24 0xa431432032a993a84296a285928595a3a943a981938143814081a37182a0648053a891a886a79184718387a184a18031) = box17503_12_gram1921_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa431432032a993a84296a285928595a3a943a981938143814081a37182a0648053a891a886a79184718387a184a18031 box17503_12_gram1921_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa431432032a993a84296a285928595a3a943a981938143814081a37182a06480 box17503_12_gram1921_run8_eq (box17503_12_gram1921_run16_eq))

def box17503_12_gram1921 : Tree 11 := .close 24 0xa431432032a993a84296a285928595a3a943a981938143814081a37182a0648053a891a886a79184718387a184a18031
private theorem box17503_12_gram1921_checked : box17503_12_gram1921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1919_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1921_run (by decide +kernel)

def box17503_12_gram1919 : Tree 11 := .split 7 0x87a3a371605250a8a28540a1a081 1 8 (115346340908974) box17503_12_gram1920 box17503_12_gram1921
private theorem box17503_12_gram1919_checked : box17503_12_gram1919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1915_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1919_run box17503_12_gram1919_left_eq box17503_12_gram1919_right_eq box17503_12_gram1920_checked box17503_12_gram1921_checked

def box17503_12_gram1915 : Tree 11 := .split 11 0x82a0a28551a482a0a27150a4718387a140a1a041a031 8 10 (-63107408756384) box17503_12_gram1916 box17503_12_gram1919
private theorem box17503_12_gram1915_checked : box17503_12_gram1915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1907_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1915_run box17503_12_gram1915_left_eq box17503_12_gram1915_right_eq box17503_12_gram1916_checked box17503_12_gram1919_checked

def box17503_12_gram1907 : Tree 11 := .split 1 0x8031 1 10 (187378836967208) box17503_12_gram1908 box17503_12_gram1915
private theorem box17503_12_gram1907_checked : box17503_12_gram1907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1906_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1907_run box17503_12_gram1907_left_eq box17503_12_gram1907_right_eq box17503_12_gram1908_checked box17503_12_gram1915_checked

private def box17503_12_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1906_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a487a3a981a37191a4718387a18031))).map Grid.toRows)
private def box17503_12_gram1922_run0 : Option (Grid 11) := box17503_12_gram1922_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1922_run0_eq : (box17503_12_gram1906_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a487a3a981a37191a4718387a18031)) = box17503_12_gram1922_run0 := by decide +kernel

private def box17503_12_gram1922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1922_run0.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981))).map Grid.toRows)
private def box17503_12_gram1922_run8 : Option (Grid 11) := box17503_12_gram1922_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1922_run8_eq : (box17503_12_gram1922_run0.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981)) = box17503_12_gram1922_run8 := by decide +kernel

private theorem box17503_12_gram1922_run : box17503_12_gram1906_right.bind (run row17503Orientation.signs 12 0x91a4a98191a4a98191a487a3a981a37191a4718387a18031) = box17503_12_gram1922_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a4a98191a4a98191a487a3a981a37191a4718387a18031 box17503_12_gram1922_run0_eq (box17503_12_gram1922_run8_eq)

private def box17503_12_gram1922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1922_run8 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram1922_left : Option (Grid 11) := box17503_12_gram1922_leftRows.map Grid.ofRows
private theorem box17503_12_gram1922_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1922_run8 0 0 1 10 (187378836967208) false = box17503_12_gram1922_left := by decide +kernel

private def box17503_12_gram1922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1922_run8 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram1922_right : Option (Grid 11) := box17503_12_gram1922_rightRows.map Grid.ofRows
private theorem box17503_12_gram1922_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1922_run8 0 0 1 10 (187378836967208) true = box17503_12_gram1922_right := by decide +kernel

private def box17503_12_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1922_left.bind (run row17503Orientation.signs 8 0x504354a151a454a1438184a053a851a851a484a140a1a031))).map Grid.toRows)
private def box17503_12_gram1923_run0 : Option (Grid 11) := box17503_12_gram1923_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1923_run0_eq : (box17503_12_gram1922_left.bind (run row17503Orientation.signs 8 0x504354a151a454a1438184a053a851a851a484a140a1a031)) = box17503_12_gram1923_run0 := by decide +kernel

private def box17503_12_gram1923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1923_run0.bind (run row17503Orientation.signs 4 0x504354a151a454a1))).map Grid.toRows)
private def box17503_12_gram1923_run8 : Option (Grid 11) := box17503_12_gram1923_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1923_run8_eq : (box17503_12_gram1923_run0.bind (run row17503Orientation.signs 4 0x504354a151a454a1)) = box17503_12_gram1923_run8 := by decide +kernel

private theorem box17503_12_gram1923_run : box17503_12_gram1922_left.bind (run row17503Orientation.signs 12 0x504354a151a454a1438184a053a851a851a484a140a1a031) = box17503_12_gram1923_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504354a151a454a1438184a053a851a851a484a140a1a031 box17503_12_gram1923_run0_eq (box17503_12_gram1923_run8_eq)

private def box17503_12_gram1923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1923_run8 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1923_left : Option (Grid 11) := box17503_12_gram1923_leftRows.map Grid.ofRows
private theorem box17503_12_gram1923_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1923_run8 0 0 8 10 (-63107408756384) false = box17503_12_gram1923_left := by decide +kernel

private def box17503_12_gram1923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1923_run8 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1923_right : Option (Grid 11) := box17503_12_gram1923_rightRows.map Grid.ofRows
private theorem box17503_12_gram1923_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1923_run8 0 0 8 10 (-63107408756384) true = box17503_12_gram1923_right := by decide +kernel

private def box17503_12_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1923_left.bind (run row17503Orientation.signs 8 0x93a8a943a37193a884a37183a94395434381903193a853a886a791a487a384a354a3a943605293814381a37150a8718387a184a1a981a081))).map Grid.toRows)
private def box17503_12_gram1924_run0 : Option (Grid 11) := box17503_12_gram1924_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1924_run0_eq : (box17503_12_gram1923_left.bind (run row17503Orientation.signs 8 0x93a8a943a37193a884a37183a94395434381903193a853a886a791a487a384a354a3a943605293814381a37150a8718387a184a1a981a081)) = box17503_12_gram1924_run0 := by decide +kernel

private def box17503_12_gram1924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1924_run0.bind (run row17503Orientation.signs 8 0x93a8a943a37193a884a37183a94395434381903193a853a886a791a487a384a354a3a94360529381))).map Grid.toRows)
private def box17503_12_gram1924_run8 : Option (Grid 11) := box17503_12_gram1924_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1924_run8_eq : (box17503_12_gram1924_run0.bind (run row17503Orientation.signs 8 0x93a8a943a37193a884a37183a94395434381903193a853a886a791a487a384a354a3a94360529381)) = box17503_12_gram1924_run8 := by decide +kernel

private def box17503_12_gram1924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1924_run8.bind (run row17503Orientation.signs 8 0x93a8a943a37193a884a37183a94395434381903193a853a8))).map Grid.toRows)
private def box17503_12_gram1924_run16 : Option (Grid 11) := box17503_12_gram1924_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1924_run16_eq : (box17503_12_gram1924_run8.bind (run row17503Orientation.signs 8 0x93a8a943a37193a884a37183a94395434381903193a853a8)) = box17503_12_gram1924_run16 := by decide +kernel

private def box17503_12_gram1924_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1924_run16.bind (run row17503Orientation.signs 4 0x93a8a943a37193a8))).map Grid.toRows)
private def box17503_12_gram1924_run24 : Option (Grid 11) := box17503_12_gram1924_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1924_run24_eq : (box17503_12_gram1924_run16.bind (run row17503Orientation.signs 4 0x93a8a943a37193a8)) = box17503_12_gram1924_run24 := by decide +kernel

private theorem box17503_12_gram1924_run : box17503_12_gram1923_left.bind (run row17503Orientation.signs 28 0x93a8a943a37193a884a37183a94395434381903193a853a886a791a487a384a354a3a943605293814381a37150a8718387a184a1a981a081) = box17503_12_gram1924_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a8a943a37193a884a37183a94395434381903193a853a886a791a487a384a354a3a943605293814381a37150a8718387a184a1a981a081 box17503_12_gram1924_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a8a943a37193a884a37183a94395434381903193a853a886a791a487a384a354a3a94360529381 box17503_12_gram1924_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a943a37193a884a37183a94395434381903193a853a8 box17503_12_gram1924_run16_eq (box17503_12_gram1924_run24_eq)))

private def box17503_12_gram1924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1924_run24 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1924_left : Option (Grid 11) := box17503_12_gram1924_leftRows.map Grid.ofRows
private theorem box17503_12_gram1924_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1924_run24 0 0 1 8 (139477666303064) false = box17503_12_gram1924_left := by decide +kernel

private def box17503_12_gram1924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1924_run24 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1924_right : Option (Grid 11) := box17503_12_gram1924_rightRows.map Grid.ofRows
private theorem box17503_12_gram1924_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1924_run24 0 0 1 8 (139477666303064) true = box17503_12_gram1924_right := by decide +kernel

private def box17503_12_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1924_left.bind (run row17503Orientation.signs 8 0x321021a4325442a3a2934293a25392539243425032404296438140819271a251425192316480215095a893a851a850a891a454a3a94384a140a197814381a0818031))).map Grid.toRows)
private def box17503_12_gram1925_run0 : Option (Grid 11) := box17503_12_gram1925_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1925_run0_eq : (box17503_12_gram1924_left.bind (run row17503Orientation.signs 8 0x321021a4325442a3a2934293a25392539243425032404296438140819271a251425192316480215095a893a851a850a891a454a3a94384a140a197814381a0818031)) = box17503_12_gram1925_run0 := by decide +kernel

private def box17503_12_gram1925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1925_run0.bind (run row17503Orientation.signs 8 0x321021a4325442a3a2934293a25392539243425032404296438140819271a251425192316480215095a893a851a850a891a4))).map Grid.toRows)
private def box17503_12_gram1925_run8 : Option (Grid 11) := box17503_12_gram1925_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1925_run8_eq : (box17503_12_gram1925_run0.bind (run row17503Orientation.signs 8 0x321021a4325442a3a2934293a25392539243425032404296438140819271a251425192316480215095a893a851a850a891a4)) = box17503_12_gram1925_run8 := by decide +kernel

private def box17503_12_gram1925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1925_run8.bind (run row17503Orientation.signs 8 0x321021a4325442a3a2934293a25392539243425032404296438140819271a2514251))).map Grid.toRows)
private def box17503_12_gram1925_run16 : Option (Grid 11) := box17503_12_gram1925_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1925_run16_eq : (box17503_12_gram1925_run8.bind (run row17503Orientation.signs 8 0x321021a4325442a3a2934293a25392539243425032404296438140819271a2514251)) = box17503_12_gram1925_run16 := by decide +kernel

private def box17503_12_gram1925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1925_run16.bind (run row17503Orientation.signs 8 0x321021a4325442a3a2934293a25392539243))).map Grid.toRows)
private def box17503_12_gram1925_run24 : Option (Grid 11) := box17503_12_gram1925_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1925_run24_eq : (box17503_12_gram1925_run16.bind (run row17503Orientation.signs 8 0x321021a4325442a3a2934293a25392539243)) = box17503_12_gram1925_run24 := by decide +kernel

private def box17503_12_gram1925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1925_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_12_gram1925_run32 : Option (Grid 11) := box17503_12_gram1925_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1925_run32_eq : (box17503_12_gram1925_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_12_gram1925_run32 := by decide +kernel

private theorem box17503_12_gram1925_run : box17503_12_gram1924_left.bind (run row17503Orientation.signs 33 0x321021a4325442a3a2934293a25392539243425032404296438140819271a251425192316480215095a893a851a850a891a454a3a94384a140a197814381a0818031) = box17503_12_gram1925_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021a4325442a3a2934293a25392539243425032404296438140819271a251425192316480215095a893a851a850a891a454a3a94384a140a197814381a0818031 box17503_12_gram1925_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a4325442a3a2934293a25392539243425032404296438140819271a251425192316480215095a893a851a850a891a4 box17503_12_gram1925_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a4325442a3a2934293a25392539243425032404296438140819271a2514251 box17503_12_gram1925_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a4325442a3a2934293a25392539243 box17503_12_gram1925_run24_eq (box17503_12_gram1925_run32_eq))))

def box17503_12_gram1925 : Tree 11 := .close 33 0x321021a4325442a3a2934293a25392539243425032404296438140819271a251425192316480215095a893a851a850a891a454a3a94384a140a197814381a0818031
private theorem box17503_12_gram1925_checked : box17503_12_gram1925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1924_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1925_run (by decide +kernel)

private def box17503_12_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1924_right.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a875a893a891a851a850a886a791a451a454a3a94387a184a140a14381a0818031))).map Grid.toRows)
private def box17503_12_gram1926_run0 : Option (Grid 11) := box17503_12_gram1926_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1926_run0_eq : (box17503_12_gram1924_right.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a875a893a891a851a850a886a791a451a454a3a94387a184a140a14381a0818031)) = box17503_12_gram1926_run0 := by decide +kernel

private def box17503_12_gram1926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1926_run0.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a875a893a891a851a850a886a791a451a4))).map Grid.toRows)
private def box17503_12_gram1926_run8 : Option (Grid 11) := box17503_12_gram1926_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1926_run8_eq : (box17503_12_gram1926_run0.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a875a893a891a851a850a886a791a451a4)) = box17503_12_gram1926_run8 := by decide +kernel

private def box17503_12_gram1926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1926_run8.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a8))).map Grid.toRows)
private def box17503_12_gram1926_run16 : Option (Grid 11) := box17503_12_gram1926_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1926_run16_eq : (box17503_12_gram1926_run8.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a8)) = box17503_12_gram1926_run16 := by decide +kernel

private def box17503_12_gram1926_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1926_run16.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130321042968295329591a4a94390524381))).map Grid.toRows)
private def box17503_12_gram1926_run24 : Option (Grid 11) := box17503_12_gram1926_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1926_run24_eq : (box17503_12_gram1926_run16.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130321042968295329591a4a94390524381)) = box17503_12_gram1926_run24 := by decide +kernel

private def box17503_12_gram1926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1926_run24.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130))).map Grid.toRows)
private def box17503_12_gram1926_run32 : Option (Grid 11) := box17503_12_gram1926_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1926_run32_eq : (box17503_12_gram1926_run24.bind (run row17503Orientation.signs 8 0xa2919271a921a28091802180a24082402130)) = box17503_12_gram1926_run32 := by decide +kernel

private def box17503_12_gram1926_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1926_run32.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_12_gram1926_run40 : Option (Grid 11) := box17503_12_gram1926_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1926_run40_eq : (box17503_12_gram1926_run32.bind (run row17503Orientation.signs 1 0xa291)) = box17503_12_gram1926_run40 := by decide +kernel

private theorem box17503_12_gram1926_run : box17503_12_gram1924_right.bind (run row17503Orientation.signs 41 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a875a893a891a851a850a886a791a451a454a3a94387a184a140a14381a0818031) = box17503_12_gram1926_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a875a893a891a851a850a886a791a451a454a3a94387a184a140a14381a0818031 box17503_12_gram1926_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a875a893a891a851a850a886a791a451a4 box17503_12_gram1926_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a8 box17503_12_gram1926_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa2919271a921a28091802180a24082402130321042968295329591a4a94390524381 box17503_12_gram1926_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa2919271a921a28091802180a24082402130 box17503_12_gram1926_run32_eq (box17503_12_gram1926_run40_eq)))))

def box17503_12_gram1926 : Tree 11 := .close 41 0xa2919271a921a28091802180a24082402130321042968295329591a4a943905243819271a251725142516480215097a895a875a893a891a851a850a886a791a451a454a3a94387a184a140a14381a0818031
private theorem box17503_12_gram1926_checked : box17503_12_gram1926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1924_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1926_run (by decide +kernel)

def box17503_12_gram1924 : Tree 11 := .split 28 0x93a8a943a37193a884a37183a94395434381903193a853a886a791a487a384a354a3a943605293814381a37150a8718387a184a1a981a081 1 8 (139477666303064) box17503_12_gram1925 box17503_12_gram1926
private theorem box17503_12_gram1924_checked : box17503_12_gram1924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1923_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1924_run box17503_12_gram1924_left_eq box17503_12_gram1924_right_eq box17503_12_gram1925_checked box17503_12_gram1926_checked

private def box17503_12_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1923_right.bind (run row17503Orientation.signs 4 0x903187a384a19381))).map Grid.toRows)
private def box17503_12_gram1927_run0 : Option (Grid 11) := box17503_12_gram1927_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1927_run0_eq : (box17503_12_gram1923_right.bind (run row17503Orientation.signs 4 0x903187a384a19381)) = box17503_12_gram1927_run0 := by decide +kernel

private theorem box17503_12_gram1927_run : box17503_12_gram1923_right.bind (run row17503Orientation.signs 4 0x903187a384a19381) = box17503_12_gram1927_run0 :=
  box17503_12_gram1927_run0_eq

private def box17503_12_gram1927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1927_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1927_left : Option (Grid 11) := box17503_12_gram1927_leftRows.map Grid.ofRows
private theorem box17503_12_gram1927_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1927_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1927_left := by decide +kernel

private def box17503_12_gram1927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1927_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1927_right : Option (Grid 11) := box17503_12_gram1927_rightRows.map Grid.ofRows
private theorem box17503_12_gram1927_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1927_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1927_right := by decide +kernel

private def box17503_12_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1927_left.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3a94343814081a251215093a851a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1928_run0 : Option (Grid 11) := box17503_12_gram1928_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1928_run0_eq : (box17503_12_gram1927_left.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3a94343814081a251215093a851a850a8a94384a1a981a38193814381a0818031)) = box17503_12_gram1928_run0 := by decide +kernel

private def box17503_12_gram1928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1928_run0.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3a94343814081a251215093a851a850a8))).map Grid.toRows)
private def box17503_12_gram1928_run8 : Option (Grid 11) := box17503_12_gram1928_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1928_run8_eq : (box17503_12_gram1928_run0.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3a94343814081a251215093a851a850a8)) = box17503_12_gram1928_run8 := by decide +kernel

private def box17503_12_gram1928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1928_run8.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3))).map Grid.toRows)
private def box17503_12_gram1928_run16 : Option (Grid 11) := box17503_12_gram1928_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1928_run16_eq : (box17503_12_gram1928_run8.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3)) = box17503_12_gram1928_run16 := by decide +kernel

private def box17503_12_gram1928_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1928_run16.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285))).map Grid.toRows)
private def box17503_12_gram1928_run24 : Option (Grid 11) := box17503_12_gram1928_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1928_run24_eq : (box17503_12_gram1928_run16.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285)) = box17503_12_gram1928_run24 := by decide +kernel

private def box17503_12_gram1928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1928_run24.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295))).map Grid.toRows)
private def box17503_12_gram1928_run32 : Option (Grid 11) := box17503_12_gram1928_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1928_run32_eq : (box17503_12_gram1928_run24.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295)) = box17503_12_gram1928_run32 := by decide +kernel

private def box17503_12_gram1928_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1928_run32.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490))).map Grid.toRows)
private def box17503_12_gram1928_run40 : Option (Grid 11) := box17503_12_gram1928_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1928_run40_eq : (box17503_12_gram1928_run32.bind (run row17503Orientation.signs 8 0x409393a290a243814081a941a0418490)) = box17503_12_gram1928_run40 := by decide +kernel

private theorem box17503_12_gram1928_run : box17503_12_gram1927_left.bind (run row17503Orientation.signs 48 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3a94343814081a251215093a851a850a8a94384a1a981a38193814381a0818031) = box17503_12_gram1928_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3a94343814081a251215093a851a850a8a94384a1a981a38193814381a0818031 box17503_12_gram1928_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3a94343814081a251215093a851a850a8 box17503_12_gram1928_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3 box17503_12_gram1928_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285 box17503_12_gram1928_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x409393a290a243814081a941a0418490a980918032404310a298429840988295 box17503_12_gram1928_run32_eq (box17503_12_gram1928_run40_eq)))))

def box17503_12_gram1928 : Tree 11 := .close 48 0x409393a290a243814081a941a0418490a980918032404310a298429840988295a2859285905282a042a095a893a8a285928591a4a94382a095a893a890a895a3a94343814081a251215093a851a850a8a94384a1a981a38193814381a0818031
private theorem box17503_12_gram1928_checked : box17503_12_gram1928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1927_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1928_run (by decide +kernel)

private def box17503_12_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1927_right.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a891a851a850a851a454a37183a94387a184a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1929_run0 : Option (Grid 11) := box17503_12_gram1929_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1929_run0_eq : (box17503_12_gram1927_right.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a891a851a850a851a454a37183a94387a184a140a1a981a38193814381a0818031)) = box17503_12_gram1929_run0 := by decide +kernel

private def box17503_12_gram1929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1929_run0.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a891a851a850a851a454a37183a94387a1))).map Grid.toRows)
private def box17503_12_gram1929_run8 : Option (Grid 11) := box17503_12_gram1929_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1929_run8_eq : (box17503_12_gram1929_run0.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a891a851a850a851a454a37183a94387a1)) = box17503_12_gram1929_run8 := by decide +kernel

private def box17503_12_gram1929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1929_run8.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a8))).map Grid.toRows)
private def box17503_12_gram1929_run16 : Option (Grid 11) := box17503_12_gram1929_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1929_run16_eq : (box17503_12_gram1929_run8.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a8)) = box17503_12_gram1929_run16 := by decide +kernel

private def box17503_12_gram1929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1929_run16.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943))).map Grid.toRows)
private def box17503_12_gram1929_run24 : Option (Grid 11) := box17503_12_gram1929_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1929_run24_eq : (box17503_12_gram1929_run16.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943)) = box17503_12_gram1929_run24 := by decide +kernel

private def box17503_12_gram1929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1929_run24.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a9))).map Grid.toRows)
private def box17503_12_gram1929_run32 : Option (Grid 11) := box17503_12_gram1929_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1929_run32_eq : (box17503_12_gram1929_run24.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a9)) = box17503_12_gram1929_run32 := by decide +kernel

private def box17503_12_gram1929_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1929_run32.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052))).map Grid.toRows)
private def box17503_12_gram1929_run40 : Option (Grid 11) := box17503_12_gram1929_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1929_run40_eq : (box17503_12_gram1929_run32.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a28592859052)) = box17503_12_gram1929_run40 := by decide +kernel

private def box17503_12_gram1929_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1929_run40.bind (run row17503Orientation.signs 7 0xa291a241a921a280918021808240))).map Grid.toRows)
private def box17503_12_gram1929_run48 : Option (Grid 11) := box17503_12_gram1929_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1929_run48_eq : (box17503_12_gram1929_run40.bind (run row17503Orientation.signs 7 0xa291a241a921a280918021808240)) = box17503_12_gram1929_run48 := by decide +kernel

private theorem box17503_12_gram1929_run : box17503_12_gram1927_right.bind (run row17503Orientation.signs 55 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a891a851a850a851a454a37183a94387a184a140a1a981a38193814381a0818031) = box17503_12_gram1929_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a891a851a850a851a454a37183a94387a184a140a1a981a38193814381a0818031 box17503_12_gram1929_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a891a851a850a851a454a37183a94387a1 box17503_12_gram1929_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a8 box17503_12_gram1929_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943 box17503_12_gram1929_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a9 box17503_12_gram1929_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa291a241a921a2809180218082404230213032a842968295a28592859052 box17503_12_gram1929_run40_eq (box17503_12_gram1929_run48_eq))))))

def box17503_12_gram1929 : Tree 11 := .close 55 0xa291a241a921a2809180218082404230213032a842968295a28592859052908192717251425182a06480215064a997a895a886a791a451a495a354a3a943605275a14381a371a2519031215093a891a851a850a851a454a37183a94387a184a140a1a981a38193814381a0818031
private theorem box17503_12_gram1929_checked : box17503_12_gram1929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1927_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1929_run (by decide +kernel)

def box17503_12_gram1927 : Tree 11 := .split 4 0x903187a384a19381 1 8 (139477666303064) box17503_12_gram1928 box17503_12_gram1929
private theorem box17503_12_gram1927_checked : box17503_12_gram1927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1923_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1927_run box17503_12_gram1927_left_eq box17503_12_gram1927_right_eq box17503_12_gram1928_checked box17503_12_gram1929_checked

def box17503_12_gram1923 : Tree 11 := .split 12 0x504354a151a454a1438184a053a851a851a484a140a1a031 8 10 (-63107408756384) box17503_12_gram1924 box17503_12_gram1927
private theorem box17503_12_gram1923_checked : box17503_12_gram1923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1922_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1923_run box17503_12_gram1923_left_eq box17503_12_gram1923_right_eq box17503_12_gram1924_checked box17503_12_gram1927_checked

private def box17503_12_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1922_right.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a082a053a891a850a891a450a487a3718387a184a140a1a981a081a371a271a031))).map Grid.toRows)
private def box17503_12_gram1930_run0 : Option (Grid 11) := box17503_12_gram1930_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1930_run0_eq : (box17503_12_gram1922_right.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a082a053a891a850a891a450a487a3718387a184a140a1a981a081a371a271a031)) = box17503_12_gram1930_run0 := by decide +kernel

private def box17503_12_gram1930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1930_run0.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a082a053a891a850a891a450a487a37183))).map Grid.toRows)
private def box17503_12_gram1930_run8 : Option (Grid 11) := box17503_12_gram1930_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1930_run8_eq : (box17503_12_gram1930_run0.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a082a053a891a850a891a450a487a37183)) = box17503_12_gram1930_run8 := by decide +kernel

private def box17503_12_gram1930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1930_run8.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a0))).map Grid.toRows)
private def box17503_12_gram1930_run16 : Option (Grid 11) := box17503_12_gram1930_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1930_run16_eq : (box17503_12_gram1930_run8.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a0)) = box17503_12_gram1930_run16 := by decide +kernel

private def box17503_12_gram1930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1930_run16.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a3))).map Grid.toRows)
private def box17503_12_gram1930_run24 : Option (Grid 11) := box17503_12_gram1930_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1930_run24_eq : (box17503_12_gram1930_run16.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a3)) = box17503_12_gram1930_run24 := by decide +kernel

private def box17503_12_gram1930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1930_run24.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a371))).map Grid.toRows)
private def box17503_12_gram1930_run32 : Option (Grid 11) := box17503_12_gram1930_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1930_run32_eq : (box17503_12_gram1930_run24.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a371)) = box17503_12_gram1930_run32 := by decide +kernel

private def box17503_12_gram1930_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1930_run32.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a9))).map Grid.toRows)
private def box17503_12_gram1930_run40 : Option (Grid 11) := box17503_12_gram1930_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1930_run40_eq : (box17503_12_gram1930_run32.bind (run row17503Orientation.signs 8 0x21a442a3a2934293a253a943a3713240213032a9)) = box17503_12_gram1930_run40 := by decide +kernel

private def box17503_12_gram1930_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1930_run40.bind (run row17503Orientation.signs 2 0x21a442a3))).map Grid.toRows)
private def box17503_12_gram1930_run48 : Option (Grid 11) := box17503_12_gram1930_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1930_run48_eq : (box17503_12_gram1930_run40.bind (run row17503Orientation.signs 2 0x21a442a3)) = box17503_12_gram1930_run48 := by decide +kernel

private theorem box17503_12_gram1930_run : box17503_12_gram1922_right.bind (run row17503Orientation.signs 50 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a082a053a891a850a891a450a487a3718387a184a140a1a981a081a371a271a031) = box17503_12_gram1930_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a082a053a891a850a891a450a487a3718387a184a140a1a981a081a371a271a031 box17503_12_gram1930_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a082a053a891a850a891a450a487a37183 box17503_12_gram1930_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a0 box17503_12_gram1930_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a3 box17503_12_gram1930_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a371 box17503_12_gram1930_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x21a442a3a2934293a253a943a3713240213032a9 box17503_12_gram1930_run40_eq (box17503_12_gram1930_run48_eq))))))

def box17503_12_gram1930 : Tree 11 := .close 50 0x21a442a3a2934293a253a943a3713240213032a993a853a84296a28592857183a943a37182a042a0648095a893a886a7a28587a395a37183a943605293814381a37184a082a053a891a850a891a450a487a3718387a184a140a1a981a081a371a271a031
private theorem box17503_12_gram1930_checked : box17503_12_gram1930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1922_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1930_run (by decide +kernel)

def box17503_12_gram1922 : Tree 11 := .split 12 0x91a4a98191a4a98191a487a3a981a37191a4718387a18031 1 10 (187378836967208) box17503_12_gram1923 box17503_12_gram1930
private theorem box17503_12_gram1922_checked : box17503_12_gram1922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1906_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1922_run box17503_12_gram1922_left_eq box17503_12_gram1922_right_eq box17503_12_gram1923_checked box17503_12_gram1930_checked

def box17503_12_gram1906 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram1907 box17503_12_gram1922
theorem box17503_12_gram1906_checked : box17503_12_gram1906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1892_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1906_run box17503_12_gram1906_left_eq box17503_12_gram1906_right_eq box17503_12_gram1907_checked box17503_12_gram1922_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
