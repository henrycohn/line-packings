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
private def box17503_3_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram878_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram918_run0 : Option (Grid 11) := box17503_3_gram918_run0Rows.map Grid.ofRows
private theorem box17503_3_gram918_run0_eq : (box17503_3_gram878_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram918_run0 := by decide +kernel

private theorem box17503_3_gram918_run : box17503_3_gram878_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram918_run0 :=
  box17503_3_gram918_run0_eq

private def box17503_3_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram918_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram918_left : Option (Grid 11) := box17503_3_gram918_leftRows.map Grid.ofRows
private theorem box17503_3_gram918_left_eq : splitChild? row17503Orientation.signs box17503_3_gram918_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram918_left := by decide +kernel

private def box17503_3_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram918_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram918_right : Option (Grid 11) := box17503_3_gram918_rightRows.map Grid.ofRows
private theorem box17503_3_gram918_right_eq : splitChild? row17503Orientation.signs box17503_3_gram918_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram918_right := by decide +kernel

private theorem box17503_3_gram919_run : box17503_3_gram918_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram918_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram918_left

private def box17503_3_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram918_left 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram919_left : Option (Grid 11) := box17503_3_gram919_leftRows.map Grid.ofRows
private theorem box17503_3_gram919_left_eq : splitChild? row17503Orientation.signs box17503_3_gram918_left 0 0 1 8 (121256414159129) false = box17503_3_gram919_left := by decide +kernel

private def box17503_3_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram918_left 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram919_right : Option (Grid 11) := box17503_3_gram919_rightRows.map Grid.ofRows
private theorem box17503_3_gram919_right_eq : splitChild? row17503Orientation.signs box17503_3_gram918_left 0 0 1 8 (121256414159129) true = box17503_3_gram919_right := by decide +kernel

private def box17503_3_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram919_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram920_run0 : Option (Grid 11) := box17503_3_gram920_run0Rows.map Grid.ofRows
private theorem box17503_3_gram920_run0_eq : (box17503_3_gram919_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram920_run0 := by decide +kernel

private theorem box17503_3_gram920_run : box17503_3_gram919_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram920_run0 :=
  box17503_3_gram920_run0_eq

private def box17503_3_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram920_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram920_left : Option (Grid 11) := box17503_3_gram920_leftRows.map Grid.ofRows
private theorem box17503_3_gram920_left_eq : splitChild? row17503Orientation.signs box17503_3_gram920_run0 0 0 1 10 (183073406781041) false = box17503_3_gram920_left := by decide +kernel

private def box17503_3_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram920_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram920_right : Option (Grid 11) := box17503_3_gram920_rightRows.map Grid.ofRows
private theorem box17503_3_gram920_right_eq : splitChild? row17503Orientation.signs box17503_3_gram920_run0 0 0 1 10 (183073406781041) true = box17503_3_gram920_right := by decide +kernel

private def box17503_3_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram920_left.bind (run row17503Orientation.signs 6 0x51a454a1a25050a851a4a081))).map Grid.toRows)
private def box17503_3_gram921_run0 : Option (Grid 11) := box17503_3_gram921_run0Rows.map Grid.ofRows
private theorem box17503_3_gram921_run0_eq : (box17503_3_gram920_left.bind (run row17503Orientation.signs 6 0x51a454a1a25050a851a4a081)) = box17503_3_gram921_run0 := by decide +kernel

private theorem box17503_3_gram921_run : box17503_3_gram920_left.bind (run row17503Orientation.signs 6 0x51a454a1a25050a851a4a081) = box17503_3_gram921_run0 :=
  box17503_3_gram921_run0_eq

private def box17503_3_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram921_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram921_left : Option (Grid 11) := box17503_3_gram921_leftRows.map Grid.ofRows
private theorem box17503_3_gram921_left_eq : splitChild? row17503Orientation.signs box17503_3_gram921_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram921_left := by decide +kernel

private def box17503_3_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram921_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram921_right : Option (Grid 11) := box17503_3_gram921_rightRows.map Grid.ofRows
private theorem box17503_3_gram921_right_eq : splitChild? row17503Orientation.signs box17503_3_gram921_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram921_right := by decide +kernel

private def box17503_3_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram921_left.bind (run row17503Orientation.signs 8 0x9285a28591a49543a981938182a0a28591a4605254a1a981438182a0a25053a851a850a891a484a1a981a381))).map Grid.toRows)
private def box17503_3_gram922_run0 : Option (Grid 11) := box17503_3_gram922_run0Rows.map Grid.ofRows
private theorem box17503_3_gram922_run0_eq : (box17503_3_gram921_left.bind (run row17503Orientation.signs 8 0x9285a28591a49543a981938182a0a28591a4605254a1a981438182a0a25053a851a850a891a484a1a981a381)) = box17503_3_gram922_run0 := by decide +kernel

private def box17503_3_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram922_run0.bind (run row17503Orientation.signs 8 0x9285a28591a49543a981938182a0a28591a4605254a1a981438182a0))).map Grid.toRows)
private def box17503_3_gram922_run8 : Option (Grid 11) := box17503_3_gram922_run8Rows.map Grid.ofRows
private theorem box17503_3_gram922_run8_eq : (box17503_3_gram922_run0.bind (run row17503Orientation.signs 8 0x9285a28591a49543a981938182a0a28591a4605254a1a981438182a0)) = box17503_3_gram922_run8 := by decide +kernel

private def box17503_3_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram922_run8.bind (run row17503Orientation.signs 6 0x9285a28591a49543a9819381))).map Grid.toRows)
private def box17503_3_gram922_run16 : Option (Grid 11) := box17503_3_gram922_run16Rows.map Grid.ofRows
private theorem box17503_3_gram922_run16_eq : (box17503_3_gram922_run8.bind (run row17503Orientation.signs 6 0x9285a28591a49543a9819381)) = box17503_3_gram922_run16 := by decide +kernel

private theorem box17503_3_gram922_run : box17503_3_gram921_left.bind (run row17503Orientation.signs 22 0x9285a28591a49543a981938182a0a28591a4605254a1a981438182a0a25053a851a850a891a484a1a981a381) = box17503_3_gram922_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9285a28591a49543a981938182a0a28591a4605254a1a981438182a0a25053a851a850a891a484a1a981a381 box17503_3_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9285a28591a49543a981938182a0a28591a4605254a1a981438182a0 box17503_3_gram922_run8_eq (box17503_3_gram922_run16_eq))

private def box17503_3_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram922_run16 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram922_left : Option (Grid 11) := box17503_3_gram922_leftRows.map Grid.ofRows
private theorem box17503_3_gram922_left_eq : splitChild? row17503Orientation.signs box17503_3_gram922_run16 0 0 1 8 (108809617486595) false = box17503_3_gram922_left := by decide +kernel

private def box17503_3_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram922_run16 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram922_right : Option (Grid 11) := box17503_3_gram922_rightRows.map Grid.ofRows
private theorem box17503_3_gram922_right_eq : splitChild? row17503Orientation.signs box17503_3_gram922_run16 0 0 1 8 (108809617486595) true = box17503_3_gram922_right := by decide +kernel

private def box17503_3_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram922_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a09180918490849083906284a1a08140818031))).map Grid.toRows)
private def box17503_3_gram923_run0 : Option (Grid 11) := box17503_3_gram923_run0Rows.map Grid.ofRows
private theorem box17503_3_gram923_run0_eq : (box17503_3_gram922_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a09180918490849083906284a1a08140818031)) = box17503_3_gram923_run0 := by decide +kernel

private def box17503_3_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram923_run0.bind (run row17503Orientation.signs 7 0x90a2905292a19081a94121a09180))).map Grid.toRows)
private def box17503_3_gram923_run8 : Option (Grid 11) := box17503_3_gram923_run8Rows.map Grid.ofRows
private theorem box17503_3_gram923_run8_eq : (box17503_3_gram923_run0.bind (run row17503Orientation.signs 7 0x90a2905292a19081a94121a09180)) = box17503_3_gram923_run8 := by decide +kernel

private theorem box17503_3_gram923_run : box17503_3_gram922_left.bind (run row17503Orientation.signs 15 0x90a2905292a19081a94121a09180918490849083906284a1a08140818031) = box17503_3_gram923_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a2905292a19081a94121a09180918490849083906284a1a08140818031 box17503_3_gram923_run0_eq (box17503_3_gram923_run8_eq)

def box17503_3_gram923 : Tree 11 := .close 15 0x90a2905292a19081a94121a09180918490849083906284a1a08140818031
private theorem box17503_3_gram923_checked : box17503_3_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram922_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram923_run (by decide +kernel)

private def box17503_3_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram922_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081213032a991a8a98591a4a9439543a381938143819031))).map Grid.toRows)
private def box17503_3_gram924_run0 : Option (Grid 11) := box17503_3_gram924_run0Rows.map Grid.ofRows
private theorem box17503_3_gram924_run0_eq : (box17503_3_gram922_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081213032a991a8a98591a4a9439543a381938143819031)) = box17503_3_gram924_run0 := by decide +kernel

private def box17503_3_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram924_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081213032a991a8))).map Grid.toRows)
private def box17503_3_gram924_run8 : Option (Grid 11) := box17503_3_gram924_run8Rows.map Grid.ofRows
private theorem box17503_3_gram924_run8_eq : (box17503_3_gram924_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081213032a991a8)) = box17503_3_gram924_run8 := by decide +kernel

private theorem box17503_3_gram924_run : box17503_3_gram922_right.bind (run row17503Orientation.signs 16 0x809490a2905292a14081213032a991a8a98591a4a9439543a381938143819031) = box17503_3_gram924_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a14081213032a991a8a98591a4a9439543a381938143819031 box17503_3_gram924_run0_eq (box17503_3_gram924_run8_eq)

def box17503_3_gram924 : Tree 11 := .close 16 0x809490a2905292a14081213032a991a8a98591a4a9439543a381938143819031
private theorem box17503_3_gram924_checked : box17503_3_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram922_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram924_run (by decide +kernel)

def box17503_3_gram922 : Tree 11 := .split 22 0x9285a28591a49543a981938182a0a28591a4605254a1a981438182a0a25053a851a850a891a484a1a981a381 1 8 (108809617486595) box17503_3_gram923 box17503_3_gram924
private theorem box17503_3_gram922_checked : box17503_3_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram921_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram922_run box17503_3_gram922_left_eq box17503_3_gram922_right_eq box17503_3_gram923_checked box17503_3_gram924_checked

private def box17503_3_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram921_right.bind (run row17503Orientation.signs 8 0x9052a2859285954354a19381438182a0431053a851a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_3_gram925_run0 : Option (Grid 11) := box17503_3_gram925_run0Rows.map Grid.ofRows
private theorem box17503_3_gram925_run0_eq : (box17503_3_gram921_right.bind (run row17503Orientation.signs 8 0x9052a2859285954354a19381438182a0431053a851a8a285918484a140a1a381a08182a0)) = box17503_3_gram925_run0 := by decide +kernel

private def box17503_3_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram925_run0.bind (run row17503Orientation.signs 8 0x9052a2859285954354a19381438182a0431053a8))).map Grid.toRows)
private def box17503_3_gram925_run8 : Option (Grid 11) := box17503_3_gram925_run8Rows.map Grid.ofRows
private theorem box17503_3_gram925_run8_eq : (box17503_3_gram925_run0.bind (run row17503Orientation.signs 8 0x9052a2859285954354a19381438182a0431053a8)) = box17503_3_gram925_run8 := by decide +kernel

private def box17503_3_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram925_run8.bind (run row17503Orientation.signs 2 0x9052a285))).map Grid.toRows)
private def box17503_3_gram925_run16 : Option (Grid 11) := box17503_3_gram925_run16Rows.map Grid.ofRows
private theorem box17503_3_gram925_run16_eq : (box17503_3_gram925_run8.bind (run row17503Orientation.signs 2 0x9052a285)) = box17503_3_gram925_run16 := by decide +kernel

private theorem box17503_3_gram925_run : box17503_3_gram921_right.bind (run row17503Orientation.signs 18 0x9052a2859285954354a19381438182a0431053a851a8a285918484a140a1a381a08182a0) = box17503_3_gram925_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9052a2859285954354a19381438182a0431053a851a8a285918484a140a1a381a08182a0 box17503_3_gram925_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9052a2859285954354a19381438182a0431053a8 box17503_3_gram925_run8_eq (box17503_3_gram925_run16_eq))

private def box17503_3_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram925_run16 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram925_left : Option (Grid 11) := box17503_3_gram925_leftRows.map Grid.ofRows
private theorem box17503_3_gram925_left_eq : splitChild? row17503Orientation.signs box17503_3_gram925_run16 0 0 1 8 (108809617486595) false = box17503_3_gram925_left := by decide +kernel

private def box17503_3_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram925_run16 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram925_right : Option (Grid 11) := box17503_3_gram925_rightRows.map Grid.ofRows
private theorem box17503_3_gram925_right_eq : splitChild? row17503Orientation.signs box17503_3_gram925_run16 0 0 1 8 (108809617486595) true = box17503_3_gram925_right := by decide +kernel

private def box17503_3_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram925_left.bind (run row17503Orientation.signs 8 0xa980a940a9209084908384a140a1a0818031))).map Grid.toRows)
private def box17503_3_gram926_run0 : Option (Grid 11) := box17503_3_gram926_run0Rows.map Grid.ofRows
private theorem box17503_3_gram926_run0_eq : (box17503_3_gram925_left.bind (run row17503Orientation.signs 8 0xa980a940a9209084908384a140a1a0818031)) = box17503_3_gram926_run0 := by decide +kernel

private def box17503_3_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram926_run0.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_3_gram926_run8 : Option (Grid 11) := box17503_3_gram926_run8Rows.map Grid.ofRows
private theorem box17503_3_gram926_run8_eq : (box17503_3_gram926_run0.bind (run row17503Orientation.signs 1 0xa980)) = box17503_3_gram926_run8 := by decide +kernel

private theorem box17503_3_gram926_run : box17503_3_gram925_left.bind (run row17503Orientation.signs 9 0xa980a940a9209084908384a140a1a0818031) = box17503_3_gram926_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa980a940a9209084908384a140a1a0818031 box17503_3_gram926_run0_eq (box17503_3_gram926_run8_eq)

def box17503_3_gram926 : Tree 11 := .close 9 0xa980a940a9209084908384a140a1a0818031
private theorem box17503_3_gram926_checked : box17503_3_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram925_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram926_run (by decide +kernel)

private def box17503_3_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram925_right.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a92091849084908384a193818031))).map Grid.toRows)
private def box17503_3_gram927_run0 : Option (Grid 11) := box17503_3_gram927_run0Rows.map Grid.ofRows
private theorem box17503_3_gram927_run0_eq : (box17503_3_gram925_right.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a92091849084908384a193818031)) = box17503_3_gram927_run0 := by decide +kernel

private def box17503_3_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram927_run0.bind (run row17503Orientation.signs 5 0x905292a19081a94121a0))).map Grid.toRows)
private def box17503_3_gram927_run8 : Option (Grid 11) := box17503_3_gram927_run8Rows.map Grid.ofRows
private theorem box17503_3_gram927_run8_eq : (box17503_3_gram927_run0.bind (run row17503Orientation.signs 5 0x905292a19081a94121a0)) = box17503_3_gram927_run8 := by decide +kernel

private theorem box17503_3_gram927_run : box17503_3_gram925_right.bind (run row17503Orientation.signs 13 0x905292a19081a94121a09180a92091849084908384a193818031) = box17503_3_gram927_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x905292a19081a94121a09180a92091849084908384a193818031 box17503_3_gram927_run0_eq (box17503_3_gram927_run8_eq)

def box17503_3_gram927 : Tree 11 := .close 13 0x905292a19081a94121a09180a92091849084908384a193818031
private theorem box17503_3_gram927_checked : box17503_3_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram925_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram927_run (by decide +kernel)

def box17503_3_gram925 : Tree 11 := .split 18 0x9052a2859285954354a19381438182a0431053a851a8a285918484a140a1a381a08182a0 1 8 (108809617486595) box17503_3_gram926 box17503_3_gram927
private theorem box17503_3_gram925_checked : box17503_3_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram921_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram925_run box17503_3_gram925_left_eq box17503_3_gram925_right_eq box17503_3_gram926_checked box17503_3_gram927_checked

def box17503_3_gram921 : Tree 11 := .split 6 0x51a454a1a25050a851a4a081 8 10 (-80163107474708) box17503_3_gram922 box17503_3_gram925
private theorem box17503_3_gram921_checked : box17503_3_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram920_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram921_run box17503_3_gram921_left_eq box17503_3_gram921_right_eq box17503_3_gram922_checked box17503_3_gram925_checked

private def box17503_3_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram920_right.bind (run row17503Orientation.signs 8 0x91a451a454a151a454a151a454a151a454a151a454a151a851a4a041a031))).map Grid.toRows)
private def box17503_3_gram928_run0 : Option (Grid 11) := box17503_3_gram928_run0Rows.map Grid.ofRows
private theorem box17503_3_gram928_run0_eq : (box17503_3_gram920_right.bind (run row17503Orientation.signs 8 0x91a451a454a151a454a151a454a151a454a151a454a151a851a4a041a031)) = box17503_3_gram928_run0 := by decide +kernel

private def box17503_3_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram928_run0.bind (run row17503Orientation.signs 7 0x91a451a454a151a454a151a454a1))).map Grid.toRows)
private def box17503_3_gram928_run8 : Option (Grid 11) := box17503_3_gram928_run8Rows.map Grid.ofRows
private theorem box17503_3_gram928_run8_eq : (box17503_3_gram928_run0.bind (run row17503Orientation.signs 7 0x91a451a454a151a454a151a454a1)) = box17503_3_gram928_run8 := by decide +kernel

private theorem box17503_3_gram928_run : box17503_3_gram920_right.bind (run row17503Orientation.signs 15 0x91a451a454a151a454a151a454a151a454a151a454a151a851a4a041a031) = box17503_3_gram928_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a451a454a151a454a151a454a151a454a151a454a151a851a4a041a031 box17503_3_gram928_run0_eq (box17503_3_gram928_run8_eq)

private def box17503_3_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram928_run8 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram928_left : Option (Grid 11) := box17503_3_gram928_leftRows.map Grid.ofRows
private theorem box17503_3_gram928_left_eq : splitChild? row17503Orientation.signs box17503_3_gram928_run8 0 0 8 10 (-80163107474708) false = box17503_3_gram928_left := by decide +kernel

private def box17503_3_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram928_run8 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram928_right : Option (Grid 11) := box17503_3_gram928_rightRows.map Grid.ofRows
private theorem box17503_3_gram928_right_eq : splitChild? row17503Orientation.signs box17503_3_gram928_run8 0 0 8 10 (-80163107474708) true = box17503_3_gram928_right := by decide +kernel

private def box17503_3_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram928_left.bind (run row17503Orientation.signs 8 0x903191a4a9436052a98193814381a37153a891a850a891a4718387a184a150a1a981a381))).map Grid.toRows)
private def box17503_3_gram929_run0 : Option (Grid 11) := box17503_3_gram929_run0Rows.map Grid.ofRows
private theorem box17503_3_gram929_run0_eq : (box17503_3_gram928_left.bind (run row17503Orientation.signs 8 0x903191a4a9436052a98193814381a37153a891a850a891a4718387a184a150a1a981a381)) = box17503_3_gram929_run0 := by decide +kernel

private def box17503_3_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram929_run0.bind (run row17503Orientation.signs 8 0x903191a4a9436052a98193814381a37153a891a8))).map Grid.toRows)
private def box17503_3_gram929_run8 : Option (Grid 11) := box17503_3_gram929_run8Rows.map Grid.ofRows
private theorem box17503_3_gram929_run8_eq : (box17503_3_gram929_run0.bind (run row17503Orientation.signs 8 0x903191a4a9436052a98193814381a37153a891a8)) = box17503_3_gram929_run8 := by decide +kernel

private def box17503_3_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram929_run8.bind (run row17503Orientation.signs 2 0x903191a4))).map Grid.toRows)
private def box17503_3_gram929_run16 : Option (Grid 11) := box17503_3_gram929_run16Rows.map Grid.ofRows
private theorem box17503_3_gram929_run16_eq : (box17503_3_gram929_run8.bind (run row17503Orientation.signs 2 0x903191a4)) = box17503_3_gram929_run16 := by decide +kernel

private theorem box17503_3_gram929_run : box17503_3_gram928_left.bind (run row17503Orientation.signs 18 0x903191a4a9436052a98193814381a37153a891a850a891a4718387a184a150a1a981a381) = box17503_3_gram929_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x903191a4a9436052a98193814381a37153a891a850a891a4718387a184a150a1a981a381 box17503_3_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x903191a4a9436052a98193814381a37153a891a8 box17503_3_gram929_run8_eq (box17503_3_gram929_run16_eq))

private def box17503_3_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram929_run16 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram929_left : Option (Grid 11) := box17503_3_gram929_leftRows.map Grid.ofRows
private theorem box17503_3_gram929_left_eq : splitChild? row17503Orientation.signs box17503_3_gram929_run16 0 0 1 8 (108809617486595) false = box17503_3_gram929_left := by decide +kernel

private def box17503_3_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram929_run16 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram929_right : Option (Grid 11) := box17503_3_gram929_rightRows.map Grid.ofRows
private theorem box17503_3_gram929_right_eq : splitChild? row17503Orientation.signs box17503_3_gram929_run16 0 0 1 8 (108809617486595) true = box17503_3_gram929_right := by decide +kernel

private def box17503_3_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram929_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0a25095a8a98595a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram930_run0 : Option (Grid 11) := box17503_3_gram930_run0Rows.map Grid.ofRows
private theorem box17503_3_gram930_run0_eq : (box17503_3_gram929_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0a25095a8a98595a3a943a38193814381a0818031)) = box17503_3_gram930_run0 := by decide +kernel

private def box17503_3_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram930_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0a25095a8))).map Grid.toRows)
private def box17503_3_gram930_run8 : Option (Grid 11) := box17503_3_gram930_run8Rows.map Grid.ofRows
private theorem box17503_3_gram930_run8_eq : (box17503_3_gram930_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0a25095a8)) = box17503_3_gram930_run8 := by decide +kernel

private def box17503_3_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram930_run8.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_3_gram930_run16 : Option (Grid 11) := box17503_3_gram930_run16Rows.map Grid.ofRows
private theorem box17503_3_gram930_run16_eq : (box17503_3_gram930_run8.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_3_gram930_run16 := by decide +kernel

private theorem box17503_3_gram930_run : box17503_3_gram929_left.bind (run row17503Orientation.signs 18 0x321032a921988295a285928591a482a0a25095a8a98595a3a943a38193814381a0818031) = box17503_3_gram930_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a921988295a285928591a482a0a25095a8a98595a3a943a38193814381a0818031 box17503_3_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921988295a285928591a482a0a25095a8 box17503_3_gram930_run8_eq (box17503_3_gram930_run16_eq))

def box17503_3_gram930 : Tree 11 := .close 18 0x321032a921988295a285928591a482a0a25095a8a98595a3a943a38193814381a0818031
private theorem box17503_3_gram930_checked : box17503_3_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram929_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram930_run (by decide +kernel)

private def box17503_3_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram929_right.bind (run row17503Orientation.signs 8 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a784a591a451a495a354a37183a94387a184a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram931_run0 : Option (Grid 11) := box17503_3_gram931_run0Rows.map Grid.ofRows
private theorem box17503_3_gram931_run0_eq : (box17503_3_gram929_right.bind (run row17503Orientation.signs 8 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a784a591a451a495a354a37183a94387a184a140a19781a38193814381a0818031)) = box17503_3_gram931_run0 := by decide +kernel

private def box17503_3_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram931_run0.bind (run row17503Orientation.signs 8 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a784a591a451a495a354a37183a94387a1))).map Grid.toRows)
private def box17503_3_gram931_run8 : Option (Grid 11) := box17503_3_gram931_run8Rows.map Grid.ofRows
private theorem box17503_3_gram931_run8_eq : (box17503_3_gram931_run0.bind (run row17503Orientation.signs 8 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a784a591a451a495a354a37183a94387a1)) = box17503_3_gram931_run8 := by decide +kernel

private def box17503_3_gram931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram931_run8.bind (run row17503Orientation.signs 8 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a7))).map Grid.toRows)
private def box17503_3_gram931_run16 : Option (Grid 11) := box17503_3_gram931_run16Rows.map Grid.ofRows
private theorem box17503_3_gram931_run16_eq : (box17503_3_gram931_run8.bind (run row17503Orientation.signs 8 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a7)) = box17503_3_gram931_run16 := by decide +kernel

private def box17503_3_gram931_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram931_run16.bind (run row17503Orientation.signs 8 0x20966094608492a3a253905284a1908192719231))).map Grid.toRows)
private def box17503_3_gram931_run24 : Option (Grid 11) := box17503_3_gram931_run24Rows.map Grid.ofRows
private theorem box17503_3_gram931_run24_eq : (box17503_3_gram931_run16.bind (run row17503Orientation.signs 8 0x20966094608492a3a253905284a1908192719231)) = box17503_3_gram931_run24 := by decide +kernel

private def box17503_3_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram931_run24.bind (run row17503Orientation.signs 2 0x20966094))).map Grid.toRows)
private def box17503_3_gram931_run32 : Option (Grid 11) := box17503_3_gram931_run32Rows.map Grid.ofRows
private theorem box17503_3_gram931_run32_eq : (box17503_3_gram931_run24.bind (run row17503Orientation.signs 2 0x20966094)) = box17503_3_gram931_run32 := by decide +kernel

private theorem box17503_3_gram931_run : box17503_3_gram929_right.bind (run row17503Orientation.signs 34 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a784a591a451a495a354a37183a94387a184a140a19781a38193814381a0818031) = box17503_3_gram931_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a784a591a451a495a354a37183a94387a184a140a19781a38193814381a0818031 box17503_3_gram931_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a784a591a451a495a354a37183a94387a1 box17503_3_gram931_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a7 box17503_3_gram931_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x20966094608492a3a253905284a1908192719231 box17503_3_gram931_run24_eq (box17503_3_gram931_run32_eq))))

def box17503_3_gram931 : Tree 11 := .close 34 0x20966094608492a3a253905284a19081927192316480a250215095a893a851a850a886a784a591a451a495a354a37183a94387a184a140a19781a38193814381a0818031
private theorem box17503_3_gram931_checked : box17503_3_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram929_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram931_run (by decide +kernel)

def box17503_3_gram929 : Tree 11 := .split 18 0x903191a4a9436052a98193814381a37153a891a850a891a4718387a184a150a1a981a381 1 8 (108809617486595) box17503_3_gram930 box17503_3_gram931
private theorem box17503_3_gram929_checked : box17503_3_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram928_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram929_run box17503_3_gram929_left_eq box17503_3_gram929_right_eq box17503_3_gram930_checked box17503_3_gram931_checked

private def box17503_3_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram928_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a9813210a28591a4a98182a0a250215053a851a850a891a484a150a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram932_run0 : Option (Grid 11) := box17503_3_gram932_run0Rows.map Grid.ofRows
private theorem box17503_3_gram932_run0_eq : (box17503_3_gram928_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a9813210a28591a4a98182a0a250215053a851a850a891a484a150a1a981a381a081)) = box17503_3_gram932_run0 := by decide +kernel

private def box17503_3_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram932_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a9813210a28591a4a98182a0a250215053a8))).map Grid.toRows)
private def box17503_3_gram932_run8 : Option (Grid 11) := box17503_3_gram932_run8Rows.map Grid.ofRows
private theorem box17503_3_gram932_run8_eq : (box17503_3_gram932_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a9813210a28591a4a98182a0a250215053a8)) = box17503_3_gram932_run8 := by decide +kernel

private def box17503_3_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram932_run8.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981))).map Grid.toRows)
private def box17503_3_gram932_run16 : Option (Grid 11) := box17503_3_gram932_run16Rows.map Grid.ofRows
private theorem box17503_3_gram932_run16_eq : (box17503_3_gram932_run8.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981)) = box17503_3_gram932_run16 := by decide +kernel

private theorem box17503_3_gram932_run : box17503_3_gram928_right.bind (run row17503Orientation.signs 20 0x91a4a98191a4a9813210a28591a4a98182a0a250215053a851a850a891a484a150a1a981a381a081) = box17503_3_gram932_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a4a98191a4a9813210a28591a4a98182a0a250215053a851a850a891a484a150a1a981a381a081 box17503_3_gram932_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4a98191a4a9813210a28591a4a98182a0a250215053a8 box17503_3_gram932_run8_eq (box17503_3_gram932_run16_eq))

private def box17503_3_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram932_run16 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram932_left : Option (Grid 11) := box17503_3_gram932_leftRows.map Grid.ofRows
private theorem box17503_3_gram932_left_eq : splitChild? row17503Orientation.signs box17503_3_gram932_run16 0 0 1 8 (108809617486595) false = box17503_3_gram932_left := by decide +kernel

private def box17503_3_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram932_run16 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram932_right : Option (Grid 11) := box17503_3_gram932_rightRows.map Grid.ofRows
private theorem box17503_3_gram932_right_eq : splitChild? row17503Orientation.signs box17503_3_gram932_run16 0 0 1 8 (108809617486595) true = box17503_3_gram932_right := by decide +kernel

private def box17503_3_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram932_left.bind (run row17503Orientation.signs 8 0x321032a993a82198a2859285a943954354a19381438182a0215051a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram933_run0 : Option (Grid 11) := box17503_3_gram933_run0Rows.map Grid.ofRows
private theorem box17503_3_gram933_run0_eq : (box17503_3_gram932_left.bind (run row17503Orientation.signs 8 0x321032a993a82198a2859285a943954354a19381438182a0215051a850a8918484a1a381a0818031)) = box17503_3_gram933_run0 := by decide +kernel

private def box17503_3_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram933_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198a2859285a943954354a19381438182a0))).map Grid.toRows)
private def box17503_3_gram933_run8 : Option (Grid 11) := box17503_3_gram933_run8Rows.map Grid.ofRows
private theorem box17503_3_gram933_run8_eq : (box17503_3_gram933_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198a2859285a943954354a19381438182a0)) = box17503_3_gram933_run8 := by decide +kernel

private def box17503_3_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram933_run8.bind (run row17503Orientation.signs 4 0x321032a993a82198))).map Grid.toRows)
private def box17503_3_gram933_run16 : Option (Grid 11) := box17503_3_gram933_run16Rows.map Grid.ofRows
private theorem box17503_3_gram933_run16_eq : (box17503_3_gram933_run8.bind (run row17503Orientation.signs 4 0x321032a993a82198)) = box17503_3_gram933_run16 := by decide +kernel

private theorem box17503_3_gram933_run : box17503_3_gram932_left.bind (run row17503Orientation.signs 20 0x321032a993a82198a2859285a943954354a19381438182a0215051a850a8918484a1a381a0818031) = box17503_3_gram933_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a993a82198a2859285a943954354a19381438182a0215051a850a8918484a1a381a0818031 box17503_3_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a993a82198a2859285a943954354a19381438182a0 box17503_3_gram933_run8_eq (box17503_3_gram933_run16_eq))

def box17503_3_gram933 : Tree 11 := .close 20 0x321032a993a82198a2859285a943954354a19381438182a0215051a850a8918484a1a381a0818031
private theorem box17503_3_gram933_checked : box17503_3_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram932_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram933_run (by decide +kernel)

private def box17503_3_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram932_right.bind (run row17503Orientation.signs 8 0x40988094905292a140819031213032a993a891a8a98591a495a3a94384a1a381938143818031))).map Grid.toRows)
private def box17503_3_gram934_run0 : Option (Grid 11) := box17503_3_gram934_run0Rows.map Grid.ofRows
private theorem box17503_3_gram934_run0_eq : (box17503_3_gram932_right.bind (run row17503Orientation.signs 8 0x40988094905292a140819031213032a993a891a8a98591a495a3a94384a1a381938143818031)) = box17503_3_gram934_run0 := by decide +kernel

private def box17503_3_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram934_run0.bind (run row17503Orientation.signs 8 0x40988094905292a140819031213032a993a891a8a985))).map Grid.toRows)
private def box17503_3_gram934_run8 : Option (Grid 11) := box17503_3_gram934_run8Rows.map Grid.ofRows
private theorem box17503_3_gram934_run8_eq : (box17503_3_gram934_run0.bind (run row17503Orientation.signs 8 0x40988094905292a140819031213032a993a891a8a985)) = box17503_3_gram934_run8 := by decide +kernel

private def box17503_3_gram934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram934_run8.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_3_gram934_run16 : Option (Grid 11) := box17503_3_gram934_run16Rows.map Grid.ofRows
private theorem box17503_3_gram934_run16_eq : (box17503_3_gram934_run8.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_3_gram934_run16 := by decide +kernel

private theorem box17503_3_gram934_run : box17503_3_gram932_right.bind (run row17503Orientation.signs 19 0x40988094905292a140819031213032a993a891a8a98591a495a3a94384a1a381938143818031) = box17503_3_gram934_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x40988094905292a140819031213032a993a891a8a98591a495a3a94384a1a381938143818031 box17503_3_gram934_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094905292a140819031213032a993a891a8a985 box17503_3_gram934_run8_eq (box17503_3_gram934_run16_eq))

def box17503_3_gram934 : Tree 11 := .close 19 0x40988094905292a140819031213032a993a891a8a98591a495a3a94384a1a381938143818031
private theorem box17503_3_gram934_checked : box17503_3_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram932_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram934_run (by decide +kernel)

def box17503_3_gram932 : Tree 11 := .split 20 0x91a4a98191a4a9813210a28591a4a98182a0a250215053a851a850a891a484a150a1a981a381a081 1 8 (108809617486595) box17503_3_gram933 box17503_3_gram934
private theorem box17503_3_gram932_checked : box17503_3_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram928_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram932_run box17503_3_gram932_left_eq box17503_3_gram932_right_eq box17503_3_gram933_checked box17503_3_gram934_checked

def box17503_3_gram928 : Tree 11 := .split 15 0x91a451a454a151a454a151a454a151a454a151a454a151a851a4a041a031 8 10 (-80163107474708) box17503_3_gram929 box17503_3_gram932
private theorem box17503_3_gram928_checked : box17503_3_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram920_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram928_run box17503_3_gram928_left_eq box17503_3_gram928_right_eq box17503_3_gram929_checked box17503_3_gram932_checked

def box17503_3_gram920 : Tree 11 := .split 1 0x8031 1 10 (183073406781041) box17503_3_gram921 box17503_3_gram928
private theorem box17503_3_gram920_checked : box17503_3_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram919_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram920_run box17503_3_gram920_left_eq box17503_3_gram920_right_eq box17503_3_gram921_checked box17503_3_gram928_checked

private def box17503_3_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram919_right.bind (run row17503Orientation.signs 2 0x91a48031))).map Grid.toRows)
private def box17503_3_gram935_run0 : Option (Grid 11) := box17503_3_gram935_run0Rows.map Grid.ofRows
private theorem box17503_3_gram935_run0_eq : (box17503_3_gram919_right.bind (run row17503Orientation.signs 2 0x91a48031)) = box17503_3_gram935_run0 := by decide +kernel

private theorem box17503_3_gram935_run : box17503_3_gram919_right.bind (run row17503Orientation.signs 2 0x91a48031) = box17503_3_gram935_run0 :=
  box17503_3_gram935_run0_eq

private def box17503_3_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram935_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram935_left : Option (Grid 11) := box17503_3_gram935_leftRows.map Grid.ofRows
private theorem box17503_3_gram935_left_eq : splitChild? row17503Orientation.signs box17503_3_gram935_run0 0 0 1 10 (183073406781041) false = box17503_3_gram935_left := by decide +kernel

private def box17503_3_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram935_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram935_right : Option (Grid 11) := box17503_3_gram935_rightRows.map Grid.ofRows
private theorem box17503_3_gram935_right_eq : splitChild? row17503Orientation.signs box17503_3_gram935_run0 0 0 1 10 (183073406781041) true = box17503_3_gram935_right := by decide +kernel

private def box17503_3_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram935_left.bind (run row17503Orientation.signs 8 0x504354a153a891a451a454a1a9814381a37151a891a451a484a140a1a981))).map Grid.toRows)
private def box17503_3_gram936_run0 : Option (Grid 11) := box17503_3_gram936_run0Rows.map Grid.ofRows
private theorem box17503_3_gram936_run0_eq : (box17503_3_gram935_left.bind (run row17503Orientation.signs 8 0x504354a153a891a451a454a1a9814381a37151a891a451a484a140a1a981)) = box17503_3_gram936_run0 := by decide +kernel

private def box17503_3_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram936_run0.bind (run row17503Orientation.signs 7 0x504354a153a891a451a454a1a981))).map Grid.toRows)
private def box17503_3_gram936_run8 : Option (Grid 11) := box17503_3_gram936_run8Rows.map Grid.ofRows
private theorem box17503_3_gram936_run8_eq : (box17503_3_gram936_run0.bind (run row17503Orientation.signs 7 0x504354a153a891a451a454a1a981)) = box17503_3_gram936_run8 := by decide +kernel

private theorem box17503_3_gram936_run : box17503_3_gram935_left.bind (run row17503Orientation.signs 15 0x504354a153a891a451a454a1a9814381a37151a891a451a484a140a1a981) = box17503_3_gram936_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x504354a153a891a451a454a1a9814381a37151a891a451a484a140a1a981 box17503_3_gram936_run0_eq (box17503_3_gram936_run8_eq)

private def box17503_3_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram936_run8 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram936_left : Option (Grid 11) := box17503_3_gram936_leftRows.map Grid.ofRows
private theorem box17503_3_gram936_left_eq : splitChild? row17503Orientation.signs box17503_3_gram936_run8 0 0 8 10 (-80163107474708) false = box17503_3_gram936_left := by decide +kernel

private def box17503_3_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram936_run8 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram936_right : Option (Grid 11) := box17503_3_gram936_rightRows.map Grid.ofRows
private theorem box17503_3_gram936_right_eq : splitChild? row17503Orientation.signs box17503_3_gram936_run8 0 0 8 10 (-80163107474708) true = box17503_3_gram936_right := by decide +kernel

private def box17503_3_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram936_left.bind (run row17503Orientation.signs 8 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram937_run0 : Option (Grid 11) := box17503_3_gram937_run0Rows.map Grid.ofRows
private theorem box17503_3_gram937_run0_eq : (box17503_3_gram936_left.bind (run row17503Orientation.signs 8 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a381a081)) = box17503_3_gram937_run0 := by decide +kernel

private def box17503_3_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram937_run0.bind (run row17503Orientation.signs 8 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a354a3a94393814381a37153a891a851a8))).map Grid.toRows)
private def box17503_3_gram937_run8 : Option (Grid 11) := box17503_3_gram937_run8Rows.map Grid.ofRows
private theorem box17503_3_gram937_run8_eq : (box17503_3_gram937_run0.bind (run row17503Orientation.signs 8 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a354a3a94393814381a37153a891a851a8)) = box17503_3_gram937_run8 := by decide +kernel

private def box17503_3_gram937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram937_run8.bind (run row17503Orientation.signs 8 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a3))).map Grid.toRows)
private def box17503_3_gram937_run16 : Option (Grid 11) := box17503_3_gram937_run16Rows.map Grid.ofRows
private theorem box17503_3_gram937_run16_eq : (box17503_3_gram937_run8.bind (run row17503Orientation.signs 8 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a3)) = box17503_3_gram937_run16 := by decide +kernel

private def box17503_3_gram937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram937_run16.bind (run row17503Orientation.signs 8 0x3190931091a490529381a941923190312150321095a891a8a98591a4))).map Grid.toRows)
private def box17503_3_gram937_run24 : Option (Grid 11) := box17503_3_gram937_run24Rows.map Grid.ofRows
private theorem box17503_3_gram937_run24_eq : (box17503_3_gram937_run16.bind (run row17503Orientation.signs 8 0x3190931091a490529381a941923190312150321095a891a8a98591a4)) = box17503_3_gram937_run24 := by decide +kernel

private def box17503_3_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram937_run24.bind (run row17503Orientation.signs 6 0x3190931091a490529381a941))).map Grid.toRows)
private def box17503_3_gram937_run32 : Option (Grid 11) := box17503_3_gram937_run32Rows.map Grid.ofRows
private theorem box17503_3_gram937_run32_eq : (box17503_3_gram937_run24.bind (run row17503Orientation.signs 6 0x3190931091a490529381a941)) = box17503_3_gram937_run32 := by decide +kernel

private theorem box17503_3_gram937_run : box17503_3_gram936_left.bind (run row17503Orientation.signs 38 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a381a081) = box17503_3_gram937_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a381a081 box17503_3_gram937_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a354a3a94393814381a37153a891a851a8 box17503_3_gram937_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a3 box17503_3_gram937_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x3190931091a490529381a941923190312150321095a891a8a98591a4 box17503_3_gram937_run24_eq (box17503_3_gram937_run32_eq))))

def box17503_3_gram937 : Tree 11 := .close 38 0x3190931091a490529381a941923190312150321095a891a8a98591a451a4a941215095a891a8a98591a495a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a381a081
private theorem box17503_3_gram937_checked : box17503_3_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram936_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram937_run (by decide +kernel)

private def box17503_3_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram936_right.bind (run row17503Orientation.signs 5 0x84a554a153a891a851a8))).map Grid.toRows)
private def box17503_3_gram938_run0 : Option (Grid 11) := box17503_3_gram938_run0Rows.map Grid.ofRows
private theorem box17503_3_gram938_run0_eq : (box17503_3_gram936_right.bind (run row17503Orientation.signs 5 0x84a554a153a891a851a8)) = box17503_3_gram938_run0 := by decide +kernel

private theorem box17503_3_gram938_run : box17503_3_gram936_right.bind (run row17503Orientation.signs 5 0x84a554a153a891a851a8) = box17503_3_gram938_run0 :=
  box17503_3_gram938_run0_eq

private def box17503_3_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram938_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram938_left : Option (Grid 11) := box17503_3_gram938_leftRows.map Grid.ofRows
private theorem box17503_3_gram938_left_eq : splitChild? row17503Orientation.signs box17503_3_gram938_run0 0 0 1 8 (133703210831663) false = box17503_3_gram938_left := by decide +kernel

private def box17503_3_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram938_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram938_right : Option (Grid 11) := box17503_3_gram938_rightRows.map Grid.ofRows
private theorem box17503_3_gram938_right_eq : splitChild? row17503Orientation.signs box17503_3_gram938_run0 0 0 1 8 (133703210831663) true = box17503_3_gram938_right := by decide +kernel

private def box17503_3_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram938_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0a250215095a893a851a850a8a98595a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram939_run0 : Option (Grid 11) := box17503_3_gram939_run0Rows.map Grid.ofRows
private theorem box17503_3_gram939_run0_eq : (box17503_3_gram938_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0a250215095a893a851a850a8a98595a3a943a38193814381a0818031)) = box17503_3_gram939_run0 := by decide +kernel

private def box17503_3_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram939_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0a250215095a893a851a850a8))).map Grid.toRows)
private def box17503_3_gram939_run8 : Option (Grid 11) := box17503_3_gram939_run8Rows.map Grid.ofRows
private theorem box17503_3_gram939_run8_eq : (box17503_3_gram939_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0a250215095a893a851a850a8)) = box17503_3_gram939_run8 := by decide +kernel

private def box17503_3_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram939_run8.bind (run row17503Orientation.signs 6 0x321032a921988295a2859285))).map Grid.toRows)
private def box17503_3_gram939_run16 : Option (Grid 11) := box17503_3_gram939_run16Rows.map Grid.ofRows
private theorem box17503_3_gram939_run16_eq : (box17503_3_gram939_run8.bind (run row17503Orientation.signs 6 0x321032a921988295a2859285)) = box17503_3_gram939_run16 := by decide +kernel

private theorem box17503_3_gram939_run : box17503_3_gram938_left.bind (run row17503Orientation.signs 22 0x321032a921988295a285928591a482a0a250215095a893a851a850a8a98595a3a943a38193814381a0818031) = box17503_3_gram939_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921988295a285928591a482a0a250215095a893a851a850a8a98595a3a943a38193814381a0818031 box17503_3_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921988295a285928591a482a0a250215095a893a851a850a8 box17503_3_gram939_run8_eq (box17503_3_gram939_run16_eq))

def box17503_3_gram939 : Tree 11 := .close 22 0x321032a921988295a285928591a482a0a250215095a893a851a850a8a98595a3a943a38193814381a0818031
private theorem box17503_3_gram939_checked : box17503_3_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram938_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram939_run (by decide +kernel)

private def box17503_3_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram938_right.bind (run row17503Orientation.signs 8 0x918091a4a9439052438192319031215095a893a891a851a850a8a98591a495a384a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram940_run0 : Option (Grid 11) := box17503_3_gram940_run0Rows.map Grid.ofRows
private theorem box17503_3_gram940_run0_eq : (box17503_3_gram938_right.bind (run row17503Orientation.signs 8 0x918091a4a9439052438192319031215095a893a891a851a850a8a98591a495a384a3a94384a1a38193814381a0818031)) = box17503_3_gram940_run0 := by decide +kernel

private def box17503_3_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram940_run0.bind (run row17503Orientation.signs 8 0x918091a4a9439052438192319031215095a893a891a851a850a8a98591a495a3))).map Grid.toRows)
private def box17503_3_gram940_run8 : Option (Grid 11) := box17503_3_gram940_run8Rows.map Grid.ofRows
private theorem box17503_3_gram940_run8_eq : (box17503_3_gram940_run0.bind (run row17503Orientation.signs 8 0x918091a4a9439052438192319031215095a893a891a851a850a8a98591a495a3)) = box17503_3_gram940_run8 := by decide +kernel

private def box17503_3_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram940_run8.bind (run row17503Orientation.signs 8 0x918091a4a94390524381923190312150))).map Grid.toRows)
private def box17503_3_gram940_run16 : Option (Grid 11) := box17503_3_gram940_run16Rows.map Grid.ofRows
private theorem box17503_3_gram940_run16_eq : (box17503_3_gram940_run8.bind (run row17503Orientation.signs 8 0x918091a4a94390524381923190312150)) = box17503_3_gram940_run16 := by decide +kernel

private theorem box17503_3_gram940_run : box17503_3_gram938_right.bind (run row17503Orientation.signs 24 0x918091a4a9439052438192319031215095a893a891a851a850a8a98591a495a384a3a94384a1a38193814381a0818031) = box17503_3_gram940_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x918091a4a9439052438192319031215095a893a891a851a850a8a98591a495a384a3a94384a1a38193814381a0818031 box17503_3_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x918091a4a9439052438192319031215095a893a891a851a850a8a98591a495a3 box17503_3_gram940_run8_eq (box17503_3_gram940_run16_eq))

def box17503_3_gram940 : Tree 11 := .close 24 0x918091a4a9439052438192319031215095a893a891a851a850a8a98591a495a384a3a94384a1a38193814381a0818031
private theorem box17503_3_gram940_checked : box17503_3_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram938_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram940_run (by decide +kernel)

def box17503_3_gram938 : Tree 11 := .split 5 0x84a554a153a891a851a8 1 8 (133703210831663) box17503_3_gram939 box17503_3_gram940
private theorem box17503_3_gram938_checked : box17503_3_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram936_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram938_run box17503_3_gram938_left_eq box17503_3_gram938_right_eq box17503_3_gram939_checked box17503_3_gram940_checked

def box17503_3_gram936 : Tree 11 := .split 15 0x504354a153a891a451a454a1a9814381a37151a891a451a484a140a1a981 8 10 (-80163107474708) box17503_3_gram937 box17503_3_gram938
private theorem box17503_3_gram936_checked : box17503_3_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram935_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram936_run box17503_3_gram936_left_eq box17503_3_gram936_right_eq box17503_3_gram937_checked box17503_3_gram938_checked

private def box17503_3_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram935_right.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_3_gram941_run0 : Option (Grid 11) := box17503_3_gram941_run0Rows.map Grid.ofRows
private theorem box17503_3_gram941_run0_eq : (box17503_3_gram935_right.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a081a371a031)) = box17503_3_gram941_run0 := by decide +kernel

private def box17503_3_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram941_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a193814381a37153a891a851a891a451a4))).map Grid.toRows)
private def box17503_3_gram941_run8 : Option (Grid 11) := box17503_3_gram941_run8Rows.map Grid.ofRows
private theorem box17503_3_gram941_run8_eq : (box17503_3_gram941_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a193814381a37153a891a851a891a451a4)) = box17503_3_gram941_run8 := by decide +kernel

private def box17503_3_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram941_run8.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a1))).map Grid.toRows)
private def box17503_3_gram941_run16 : Option (Grid 11) := box17503_3_gram941_run16Rows.map Grid.ofRows
private theorem box17503_3_gram941_run16_eq : (box17503_3_gram941_run8.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a1)) = box17503_3_gram941_run16 := by decide +kernel

private def box17503_3_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram941_run16.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8))).map Grid.toRows)
private def box17503_3_gram941_run24 : Option (Grid 11) := box17503_3_gram941_run24Rows.map Grid.ofRows
private theorem box17503_3_gram941_run24_eq : (box17503_3_gram941_run16.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8)) = box17503_3_gram941_run24 := by decide +kernel

private def box17503_3_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram941_run24.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a8))).map Grid.toRows)
private def box17503_3_gram941_run32 : Option (Grid 11) := box17503_3_gram941_run32Rows.map Grid.ofRows
private theorem box17503_3_gram941_run32_eq : (box17503_3_gram941_run24.bind (run row17503Orientation.signs 8 0x9130931091a4905293819271a94192319031215095a8)) = box17503_3_gram941_run32 := by decide +kernel

private def box17503_3_gram941_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram941_run32.bind (run row17503Orientation.signs 3 0x9130931091a4))).map Grid.toRows)
private def box17503_3_gram941_run40 : Option (Grid 11) := box17503_3_gram941_run40Rows.map Grid.ofRows
private theorem box17503_3_gram941_run40_eq : (box17503_3_gram941_run32.bind (run row17503Orientation.signs 3 0x9130931091a4)) = box17503_3_gram941_run40 := by decide +kernel

private theorem box17503_3_gram941_run : box17503_3_gram935_right.bind (run row17503Orientation.signs 43 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a081a371a031) = box17503_3_gram941_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a081a371a031 box17503_3_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a193814381a37153a891a851a891a451a4 box17503_3_gram941_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a1 box17503_3_gram941_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8 box17503_3_gram941_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9130931091a4905293819271a94192319031215095a8 box17503_3_gram941_run32_eq (box17503_3_gram941_run40_eq)))))

def box17503_3_gram941 : Tree 11 := .close 43 0x9130931091a4905293819271a94192319031215095a891a451a4a94397819381438191a850a8a98591a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a081a371a031
private theorem box17503_3_gram941_checked : box17503_3_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram935_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram941_run (by decide +kernel)

def box17503_3_gram935 : Tree 11 := .split 2 0x91a48031 1 10 (183073406781041) box17503_3_gram936 box17503_3_gram941
private theorem box17503_3_gram935_checked : box17503_3_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram919_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram935_run box17503_3_gram935_left_eq box17503_3_gram935_right_eq box17503_3_gram936_checked box17503_3_gram941_checked

def box17503_3_gram919 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram920 box17503_3_gram935
private theorem box17503_3_gram919_checked : box17503_3_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram918_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram919_run box17503_3_gram919_left_eq box17503_3_gram919_right_eq box17503_3_gram920_checked box17503_3_gram935_checked

private theorem box17503_3_gram942_run : box17503_3_gram918_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram918_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram918_right

private def box17503_3_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram918_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram942_left : Option (Grid 11) := box17503_3_gram942_leftRows.map Grid.ofRows
private theorem box17503_3_gram942_left_eq : splitChild? row17503Orientation.signs box17503_3_gram918_right 0 0 1 8 (121256414159129) false = box17503_3_gram942_left := by decide +kernel

private def box17503_3_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram918_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram942_right : Option (Grid 11) := box17503_3_gram942_rightRows.map Grid.ofRows
private theorem box17503_3_gram942_right_eq : splitChild? row17503Orientation.signs box17503_3_gram918_right 0 0 1 8 (121256414159129) true = box17503_3_gram942_right := by decide +kernel

private def box17503_3_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram942_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031))).map Grid.toRows)
private def box17503_3_gram943_run0 : Option (Grid 11) := box17503_3_gram943_run0Rows.map Grid.ofRows
private theorem box17503_3_gram943_run0_eq : (box17503_3_gram942_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031)) = box17503_3_gram943_run0 := by decide +kernel

private theorem box17503_3_gram943_run : box17503_3_gram942_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031) = box17503_3_gram943_run0 :=
  box17503_3_gram943_run0_eq

private def box17503_3_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram943_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram943_left : Option (Grid 11) := box17503_3_gram943_leftRows.map Grid.ofRows
private theorem box17503_3_gram943_left_eq : splitChild? row17503Orientation.signs box17503_3_gram943_run0 0 0 1 10 (183073406781041) false = box17503_3_gram943_left := by decide +kernel

private def box17503_3_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram943_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram943_right : Option (Grid 11) := box17503_3_gram943_rightRows.map Grid.ofRows
private theorem box17503_3_gram943_right_eq : splitChild? row17503Orientation.signs box17503_3_gram943_run0 0 0 1 10 (183073406781041) true = box17503_3_gram943_right := by decide +kernel

private def box17503_3_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram943_left.bind (run row17503Orientation.signs 8 0x4310409890a4905292859543938182a053a8a285918454a1438184a082a0a310431051a850a851a454a140a1a081))).map Grid.toRows)
private def box17503_3_gram944_run0 : Option (Grid 11) := box17503_3_gram944_run0Rows.map Grid.ofRows
private theorem box17503_3_gram944_run0_eq : (box17503_3_gram943_left.bind (run row17503Orientation.signs 8 0x4310409890a4905292859543938182a053a8a285918454a1438184a082a0a310431051a850a851a454a140a1a081)) = box17503_3_gram944_run0 := by decide +kernel

private def box17503_3_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram944_run0.bind (run row17503Orientation.signs 8 0x4310409890a4905292859543938182a053a8a285918454a1438184a082a0))).map Grid.toRows)
private def box17503_3_gram944_run8 : Option (Grid 11) := box17503_3_gram944_run8Rows.map Grid.ofRows
private theorem box17503_3_gram944_run8_eq : (box17503_3_gram944_run0.bind (run row17503Orientation.signs 8 0x4310409890a4905292859543938182a053a8a285918454a1438184a082a0)) = box17503_3_gram944_run8 := by decide +kernel

private def box17503_3_gram944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram944_run8.bind (run row17503Orientation.signs 7 0x4310409890a49052928595439381))).map Grid.toRows)
private def box17503_3_gram944_run16 : Option (Grid 11) := box17503_3_gram944_run16Rows.map Grid.ofRows
private theorem box17503_3_gram944_run16_eq : (box17503_3_gram944_run8.bind (run row17503Orientation.signs 7 0x4310409890a49052928595439381)) = box17503_3_gram944_run16 := by decide +kernel

private theorem box17503_3_gram944_run : box17503_3_gram943_left.bind (run row17503Orientation.signs 23 0x4310409890a4905292859543938182a053a8a285918454a1438184a082a0a310431051a850a851a454a140a1a081) = box17503_3_gram944_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4310409890a4905292859543938182a053a8a285918454a1438184a082a0a310431051a850a851a454a140a1a081 box17503_3_gram944_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4310409890a4905292859543938182a053a8a285918454a1438184a082a0 box17503_3_gram944_run8_eq (box17503_3_gram944_run16_eq))

def box17503_3_gram944 : Tree 11 := .close 23 0x4310409890a4905292859543938182a053a8a285918454a1438184a082a0a310431051a850a851a454a140a1a081
private theorem box17503_3_gram944_checked : box17503_3_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram943_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram944_run (by decide +kernel)

private def box17503_3_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram943_right.bind (run row17503Orientation.signs 8 0x82a0a28551a482a0a310431084a154a140a1a041))).map Grid.toRows)
private def box17503_3_gram945_run0 : Option (Grid 11) := box17503_3_gram945_run0Rows.map Grid.ofRows
private theorem box17503_3_gram945_run0_eq : (box17503_3_gram943_right.bind (run row17503Orientation.signs 8 0x82a0a28551a482a0a310431084a154a140a1a041)) = box17503_3_gram945_run0 := by decide +kernel

private def box17503_3_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram945_run0.bind (run row17503Orientation.signs 2 0x82a0a285))).map Grid.toRows)
private def box17503_3_gram945_run8 : Option (Grid 11) := box17503_3_gram945_run8Rows.map Grid.ofRows
private theorem box17503_3_gram945_run8_eq : (box17503_3_gram945_run0.bind (run row17503Orientation.signs 2 0x82a0a285)) = box17503_3_gram945_run8 := by decide +kernel

private theorem box17503_3_gram945_run : box17503_3_gram943_right.bind (run row17503Orientation.signs 10 0x82a0a28551a482a0a310431084a154a140a1a041) = box17503_3_gram945_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a0a28551a482a0a310431084a154a140a1a041 box17503_3_gram945_run0_eq (box17503_3_gram945_run8_eq)

private def box17503_3_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram945_run8 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram945_left : Option (Grid 11) := box17503_3_gram945_leftRows.map Grid.ofRows
private theorem box17503_3_gram945_left_eq : splitChild? row17503Orientation.signs box17503_3_gram945_run8 0 0 8 10 (-54435532648124) false = box17503_3_gram945_left := by decide +kernel

private def box17503_3_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram945_run8 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram945_right : Option (Grid 11) := box17503_3_gram945_rightRows.map Grid.ofRows
private theorem box17503_3_gram945_right_eq : splitChild? row17503Orientation.signs box17503_3_gram945_run8 0 0 8 10 (-54435532648124) true = box17503_3_gram945_right := by decide +kernel

private def box17503_3_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram945_left.bind (run row17503Orientation.signs 8 0x91a49062a981928591a49543605254a1a981938153a851a850a8a28591a4))).map Grid.toRows)
private def box17503_3_gram946_run0 : Option (Grid 11) := box17503_3_gram946_run0Rows.map Grid.ofRows
private theorem box17503_3_gram946_run0_eq : (box17503_3_gram945_left.bind (run row17503Orientation.signs 8 0x91a49062a981928591a49543605254a1a981938153a851a850a8a28591a4)) = box17503_3_gram946_run0 := by decide +kernel

private def box17503_3_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram946_run0.bind (run row17503Orientation.signs 7 0x91a49062a981928591a495436052))).map Grid.toRows)
private def box17503_3_gram946_run8 : Option (Grid 11) := box17503_3_gram946_run8Rows.map Grid.ofRows
private theorem box17503_3_gram946_run8_eq : (box17503_3_gram946_run0.bind (run row17503Orientation.signs 7 0x91a49062a981928591a495436052)) = box17503_3_gram946_run8 := by decide +kernel

private theorem box17503_3_gram946_run : box17503_3_gram945_left.bind (run row17503Orientation.signs 15 0x91a49062a981928591a49543605254a1a981938153a851a850a8a28591a4) = box17503_3_gram946_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a49062a981928591a49543605254a1a981938153a851a850a8a28591a4 box17503_3_gram946_run0_eq (box17503_3_gram946_run8_eq)

private def box17503_3_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram946_run8 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram946_left : Option (Grid 11) := box17503_3_gram946_leftRows.map Grid.ofRows
private theorem box17503_3_gram946_left_eq : splitChild? row17503Orientation.signs box17503_3_gram946_run8 0 0 1 8 (108809617486595) false = box17503_3_gram946_left := by decide +kernel

private def box17503_3_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram946_run8 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram946_right : Option (Grid 11) := box17503_3_gram946_rightRows.map Grid.ofRows
private theorem box17503_3_gram946_right_eq : splitChild? row17503Orientation.signs box17503_3_gram946_run8 0 0 1 8 (108809617486595) true = box17503_3_gram946_right := by decide +kernel

private def box17503_3_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram946_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_3_gram947_run0 : Option (Grid 11) := box17503_3_gram947_run0Rows.map Grid.ofRows
private theorem box17503_3_gram947_run0_eq : (box17503_3_gram946_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031)) = box17503_3_gram947_run0 := by decide +kernel

private def box17503_3_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram947_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920928591849084))).map Grid.toRows)
private def box17503_3_gram947_run8 : Option (Grid 11) := box17503_3_gram947_run8Rows.map Grid.ofRows
private theorem box17503_3_gram947_run8_eq : (box17503_3_gram947_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920928591849084)) = box17503_3_gram947_run8 := by decide +kernel

private def box17503_3_gram947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram947_run8.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_3_gram947_run16 : Option (Grid 11) := box17503_3_gram947_run16Rows.map Grid.ofRows
private theorem box17503_3_gram947_run16_eq : (box17503_3_gram947_run8.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_3_gram947_run16 := by decide +kernel

private theorem box17503_3_gram947_run : box17503_3_gram946_left.bind (run row17503Orientation.signs 18 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031) = box17503_3_gram947_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031 box17503_3_gram947_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a19081a94121a09180a920928591849084 box17503_3_gram947_run8_eq (box17503_3_gram947_run16_eq))

def box17503_3_gram947 : Tree 11 := .close 18 0x905292a19081a94121a09180a9209285918490849083954384a140a193814381a0818031
private theorem box17503_3_gram947_checked : box17503_3_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram946_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram947_run (by decide +kernel)

private def box17503_3_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram946_right.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a943954354a1a9819381438182a051a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram948_run0 : Option (Grid 11) := box17503_3_gram948_run0Rows.map Grid.ofRows
private theorem box17503_3_gram948_run0_eq : (box17503_3_gram946_right.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a943954354a1a9819381438182a051a8918484a1a381a0818031)) = box17503_3_gram948_run0 := by decide +kernel

private def box17503_3_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram948_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_3_gram948_run8 : Option (Grid 11) := box17503_3_gram948_run8Rows.map Grid.ofRows
private theorem box17503_3_gram948_run8_eq : (box17503_3_gram948_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a943954354a1a9819381)) = box17503_3_gram948_run8 := by decide +kernel

private def box17503_3_gram948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram948_run8.bind (run row17503Orientation.signs 3 0x82a992a8a298))).map Grid.toRows)
private def box17503_3_gram948_run16 : Option (Grid 11) := box17503_3_gram948_run16Rows.map Grid.ofRows
private theorem box17503_3_gram948_run16_eq : (box17503_3_gram948_run8.bind (run row17503Orientation.signs 3 0x82a992a8a298)) = box17503_3_gram948_run16 := by decide +kernel

private theorem box17503_3_gram948_run : box17503_3_gram946_right.bind (run row17503Orientation.signs 19 0x82a992a8a298a985a2859285a943954354a1a9819381438182a051a8918484a1a381a0818031) = box17503_3_gram948_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a992a8a298a985a2859285a943954354a1a9819381438182a051a8918484a1a381a0818031 box17503_3_gram948_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a992a8a298a985a2859285a943954354a1a9819381 box17503_3_gram948_run8_eq (box17503_3_gram948_run16_eq))

def box17503_3_gram948 : Tree 11 := .close 19 0x82a992a8a298a985a2859285a943954354a1a9819381438182a051a8918484a1a381a0818031
private theorem box17503_3_gram948_checked : box17503_3_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram946_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram948_run (by decide +kernel)

def box17503_3_gram946 : Tree 11 := .split 15 0x91a49062a981928591a49543605254a1a981938153a851a850a8a28591a4 1 8 (108809617486595) box17503_3_gram947 box17503_3_gram948
private theorem box17503_3_gram946_checked : box17503_3_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram945_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram946_run box17503_3_gram946_left_eq box17503_3_gram946_right_eq box17503_3_gram947_checked box17503_3_gram948_checked

private def box17503_3_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram945_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a0431053a851a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_3_gram949_run0 : Option (Grid 11) := box17503_3_gram949_run0Rows.map Grid.ofRows
private theorem box17503_3_gram949_run0_eq : (box17503_3_gram945_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a0431053a851a850a8918484a140a1a081)) = box17503_3_gram949_run0 := by decide +kernel

private def box17503_3_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram949_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a0))).map Grid.toRows)
private def box17503_3_gram949_run8 : Option (Grid 11) := box17503_3_gram949_run8Rows.map Grid.ofRows
private theorem box17503_3_gram949_run8_eq : (box17503_3_gram949_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a0)) = box17503_3_gram949_run8 := by decide +kernel

private theorem box17503_3_gram949_run : box17503_3_gram945_right.bind (run row17503Orientation.signs 16 0x809490529285954354a19381438182a0431053a851a850a8918484a140a1a081) = box17503_3_gram949_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a19381438182a0431053a851a850a8918484a140a1a081 box17503_3_gram949_run0_eq (box17503_3_gram949_run8_eq)

def box17503_3_gram949 : Tree 11 := .close 16 0x809490529285954354a19381438182a0431053a851a850a8918484a140a1a081
private theorem box17503_3_gram949_checked : box17503_3_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram945_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram949_run (by decide +kernel)

def box17503_3_gram945 : Tree 11 := .split 10 0x82a0a28551a482a0a310431084a154a140a1a041 8 10 (-54435532648124) box17503_3_gram946 box17503_3_gram949
private theorem box17503_3_gram945_checked : box17503_3_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram943_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram945_run box17503_3_gram945_left_eq box17503_3_gram945_right_eq box17503_3_gram946_checked box17503_3_gram949_checked

def box17503_3_gram943 : Tree 11 := .split 6 0x51a454a151a451a8a0818031 1 10 (183073406781041) box17503_3_gram944 box17503_3_gram945
private theorem box17503_3_gram943_checked : box17503_3_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram942_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram943_run box17503_3_gram943_left_eq box17503_3_gram943_right_eq box17503_3_gram944_checked box17503_3_gram945_checked

private def box17503_3_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram942_right.bind (run row17503Orientation.signs 5 0x51a454a151a451a88031))).map Grid.toRows)
private def box17503_3_gram950_run0 : Option (Grid 11) := box17503_3_gram950_run0Rows.map Grid.ofRows
private theorem box17503_3_gram950_run0_eq : (box17503_3_gram942_right.bind (run row17503Orientation.signs 5 0x51a454a151a451a88031)) = box17503_3_gram950_run0 := by decide +kernel

private theorem box17503_3_gram950_run : box17503_3_gram942_right.bind (run row17503Orientation.signs 5 0x51a454a151a451a88031) = box17503_3_gram950_run0 :=
  box17503_3_gram950_run0_eq

private def box17503_3_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram950_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram950_left : Option (Grid 11) := box17503_3_gram950_leftRows.map Grid.ofRows
private theorem box17503_3_gram950_left_eq : splitChild? row17503Orientation.signs box17503_3_gram950_run0 0 0 1 10 (183073406781041) false = box17503_3_gram950_left := by decide +kernel

private def box17503_3_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram950_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram950_right : Option (Grid 11) := box17503_3_gram950_rightRows.map Grid.ofRows
private theorem box17503_3_gram950_right_eq : splitChild? row17503Orientation.signs box17503_3_gram950_run0 0 0 1 10 (183073406781041) true = box17503_3_gram950_right := by decide +kernel

private def box17503_3_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram950_left.bind (run row17503Orientation.signs 6 0x50a184a051a851a454a1a081))).map Grid.toRows)
private def box17503_3_gram951_run0 : Option (Grid 11) := box17503_3_gram951_run0Rows.map Grid.ofRows
private theorem box17503_3_gram951_run0_eq : (box17503_3_gram950_left.bind (run row17503Orientation.signs 6 0x50a184a051a851a454a1a081)) = box17503_3_gram951_run0 := by decide +kernel

private theorem box17503_3_gram951_run : box17503_3_gram950_left.bind (run row17503Orientation.signs 6 0x50a184a051a851a454a1a081) = box17503_3_gram951_run0 :=
  box17503_3_gram951_run0_eq

private def box17503_3_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram951_run0 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram951_left : Option (Grid 11) := box17503_3_gram951_leftRows.map Grid.ofRows
private theorem box17503_3_gram951_left_eq : splitChild? row17503Orientation.signs box17503_3_gram951_run0 0 0 8 10 (-54435532648124) false = box17503_3_gram951_left := by decide +kernel

private def box17503_3_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram951_run0 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram951_right : Option (Grid 11) := box17503_3_gram951_rightRows.map Grid.ofRows
private theorem box17503_3_gram951_right_eq : splitChild? row17503Orientation.signs box17503_3_gram951_run0 0 0 8 10 (-54435532648124) true = box17503_3_gram951_right := by decide +kernel

private def box17503_3_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram951_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28591a482a0a251215051a850a884a1))).map Grid.toRows)
private def box17503_3_gram952_run0 : Option (Grid 11) := box17503_3_gram952_run0Rows.map Grid.ofRows
private theorem box17503_3_gram952_run0_eq : (box17503_3_gram951_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28591a482a0a251215051a850a884a1)) = box17503_3_gram952_run0 := by decide +kernel

private def box17503_3_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram952_run0.bind (run row17503Orientation.signs 4 0xa28591a4a98182a0))).map Grid.toRows)
private def box17503_3_gram952_run8 : Option (Grid 11) := box17503_3_gram952_run8Rows.map Grid.ofRows
private theorem box17503_3_gram952_run8_eq : (box17503_3_gram952_run0.bind (run row17503Orientation.signs 4 0xa28591a4a98182a0)) = box17503_3_gram952_run8 := by decide +kernel

private theorem box17503_3_gram952_run : box17503_3_gram951_left.bind (run row17503Orientation.signs 12 0xa28591a4a98182a0a28591a482a0a251215051a850a884a1) = box17503_3_gram952_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28591a4a98182a0a28591a482a0a251215051a850a884a1 box17503_3_gram952_run0_eq (box17503_3_gram952_run8_eq)

private def box17503_3_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram952_run8 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram952_left : Option (Grid 11) := box17503_3_gram952_leftRows.map Grid.ofRows
private theorem box17503_3_gram952_left_eq : splitChild? row17503Orientation.signs box17503_3_gram952_run8 0 0 1 8 (133703210831663) false = box17503_3_gram952_left := by decide +kernel

private def box17503_3_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram952_run8 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram952_right : Option (Grid 11) := box17503_3_gram952_rightRows.map Grid.ofRows
private theorem box17503_3_gram952_right_eq : splitChild? row17503Orientation.signs box17503_3_gram952_run8 0 0 1 8 (133703210831663) true = box17503_3_gram952_right := by decide +kernel

private def box17503_3_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram952_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a19381438182a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram953_run0 : Option (Grid 11) := box17503_3_gram953_run0Rows.map Grid.ofRows
private theorem box17503_3_gram953_run0_eq : (box17503_3_gram952_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a19381438182a053a851a8918484a1a381a0818031)) = box17503_3_gram953_run0 := by decide +kernel

private def box17503_3_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram953_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a193814381))).map Grid.toRows)
private def box17503_3_gram953_run8 : Option (Grid 11) := box17503_3_gram953_run8Rows.map Grid.ofRows
private theorem box17503_3_gram953_run8_eq : (box17503_3_gram953_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a193814381)) = box17503_3_gram953_run8 := by decide +kernel

private def box17503_3_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram953_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a8a298))).map Grid.toRows)
private def box17503_3_gram953_run16 : Option (Grid 11) := box17503_3_gram953_run16Rows.map Grid.ofRows
private theorem box17503_3_gram953_run16_eq : (box17503_3_gram953_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a8a298)) = box17503_3_gram953_run16 := by decide +kernel

private theorem box17503_3_gram953_run : box17503_3_gram952_left.bind (run row17503Orientation.signs 21 0x321032a921a993a8a298a985a2859285a943954354a19381438182a053a851a8918484a1a381a0818031) = box17503_3_gram953_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a8a298a985a2859285a943954354a19381438182a053a851a8918484a1a381a0818031 box17503_3_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a8a298a985a2859285a943954354a193814381 box17503_3_gram953_run8_eq (box17503_3_gram953_run16_eq))

def box17503_3_gram953 : Tree 11 := .close 21 0x321032a921a993a8a298a985a2859285a943954354a19381438182a053a851a8918484a1a381a0818031
private theorem box17503_3_gram953_checked : box17503_3_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram952_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram953_run (by decide +kernel)

private def box17503_3_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram952_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a285928591a4a943954354a1438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram954_run0 : Option (Grid 11) := box17503_3_gram954_run0Rows.map Grid.ofRows
private theorem box17503_3_gram954_run0_eq : (box17503_3_gram952_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a285928591a4a943954354a1438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031)) = box17503_3_gram954_run0 := by decide +kernel

private def box17503_3_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram954_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a285928591a4a943954354a1438182a0215093a853a891a851a8))).map Grid.toRows)
private def box17503_3_gram954_run8 : Option (Grid 11) := box17503_3_gram954_run8Rows.map Grid.ofRows
private theorem box17503_3_gram954_run8_eq : (box17503_3_gram954_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a285928591a4a943954354a1438182a0215093a853a891a851a8)) = box17503_3_gram954_run8 := by decide +kernel

private def box17503_3_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram954_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a285928591a4a9439543))).map Grid.toRows)
private def box17503_3_gram954_run16 : Option (Grid 11) := box17503_3_gram954_run16Rows.map Grid.ofRows
private theorem box17503_3_gram954_run16_eq : (box17503_3_gram954_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a285928591a4a9439543)) = box17503_3_gram954_run16 := by decide +kernel

private def box17503_3_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram954_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_3_gram954_run24 : Option (Grid 11) := box17503_3_gram954_run24Rows.map Grid.ofRows
private theorem box17503_3_gram954_run24_eq : (box17503_3_gram954_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_3_gram954_run24 := by decide +kernel

private theorem box17503_3_gram954_run : box17503_3_gram952_right.bind (run row17503Orientation.signs 27 0x321032a921a993a8a298a985a285928591a4a943954354a1438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031) = box17503_3_gram954_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8a298a985a285928591a4a943954354a1438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031 box17503_3_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a298a985a285928591a4a943954354a1438182a0215093a853a891a851a8 box17503_3_gram954_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a298a985a285928591a4a9439543 box17503_3_gram954_run16_eq (box17503_3_gram954_run24_eq)))

def box17503_3_gram954 : Tree 11 := .close 27 0x321032a921a993a8a298a985a285928591a4a943954354a1438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031
private theorem box17503_3_gram954_checked : box17503_3_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram952_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram954_run (by decide +kernel)

def box17503_3_gram952 : Tree 11 := .split 12 0xa28591a4a98182a0a28591a482a0a251215051a850a884a1 1 8 (133703210831663) box17503_3_gram953 box17503_3_gram954
private theorem box17503_3_gram952_checked : box17503_3_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram951_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram952_run box17503_3_gram952_left_eq box17503_3_gram952_right_eq box17503_3_gram953_checked box17503_3_gram954_checked

private def box17503_3_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram951_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_3_gram955_run0 : Option (Grid 11) := box17503_3_gram955_run0Rows.map Grid.ofRows
private theorem box17503_3_gram955_run0_eq : (box17503_3_gram951_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8)) = box17503_3_gram955_run0 := by decide +kernel

private theorem box17503_3_gram955_run : box17503_3_gram951_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8) = box17503_3_gram955_run0 :=
  box17503_3_gram955_run0_eq

private def box17503_3_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram955_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram955_left : Option (Grid 11) := box17503_3_gram955_leftRows.map Grid.ofRows
private theorem box17503_3_gram955_left_eq : splitChild? row17503Orientation.signs box17503_3_gram955_run0 0 0 1 8 (133703210831663) false = box17503_3_gram955_left := by decide +kernel

private def box17503_3_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram955_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram955_right : Option (Grid 11) := box17503_3_gram955_rightRows.map Grid.ofRows
private theorem box17503_3_gram955_right_eq : splitChild? row17503Orientation.signs box17503_3_gram955_run0 0 0 1 8 (133703210831663) true = box17503_3_gram955_right := by decide +kernel

private def box17503_3_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram955_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram956_run0 : Option (Grid 11) := box17503_3_gram956_run0Rows.map Grid.ofRows
private theorem box17503_3_gram956_run0_eq : (box17503_3_gram955_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031)) = box17503_3_gram956_run0 := by decide +kernel

private def box17503_3_gram956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram956_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_3_gram956_run8 : Option (Grid 11) := box17503_3_gram956_run8Rows.map Grid.ofRows
private theorem box17503_3_gram956_run8_eq : (box17503_3_gram956_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381)) = box17503_3_gram956_run8 := by decide +kernel

private def box17503_3_gram956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram956_run8.bind (run row17503Orientation.signs 2 0x82a992a8))).map Grid.toRows)
private def box17503_3_gram956_run16 : Option (Grid 11) := box17503_3_gram956_run16Rows.map Grid.ofRows
private theorem box17503_3_gram956_run16_eq : (box17503_3_gram956_run8.bind (run row17503Orientation.signs 2 0x82a992a8)) = box17503_3_gram956_run16 := by decide +kernel

private theorem box17503_3_gram956_run : box17503_3_gram955_left.bind (run row17503Orientation.signs 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031) = box17503_3_gram956_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031 box17503_3_gram956_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82a992a8a298a2859285a943954354a1a9819381 box17503_3_gram956_run8_eq (box17503_3_gram956_run16_eq))

def box17503_3_gram956 : Tree 11 := .close 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031
private theorem box17503_3_gram956_checked : box17503_3_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram955_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram956_run (by decide +kernel)

private def box17503_3_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram955_right.bind (run row17503Orientation.signs 8 0x913292319321324042302130432032a993a84298a285928591a4a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram957_run0 : Option (Grid 11) := box17503_3_gram957_run0Rows.map Grid.ofRows
private theorem box17503_3_gram957_run0_eq : (box17503_3_gram955_right.bind (run row17503Orientation.signs 8 0x913292319321324042302130432032a993a84298a285928591a4a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a0818031)) = box17503_3_gram957_run0 := by decide +kernel

private def box17503_3_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram957_run0.bind (run row17503Orientation.signs 8 0x913292319321324042302130432032a993a84298a285928591a4a943954354a1a98193814381408182a042a0))).map Grid.toRows)
private def box17503_3_gram957_run8 : Option (Grid 11) := box17503_3_gram957_run8Rows.map Grid.ofRows
private theorem box17503_3_gram957_run8_eq : (box17503_3_gram957_run0.bind (run row17503Orientation.signs 8 0x913292319321324042302130432032a993a84298a285928591a4a943954354a1a98193814381408182a042a0)) = box17503_3_gram957_run8 := by decide +kernel

private def box17503_3_gram957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram957_run8.bind (run row17503Orientation.signs 8 0x913292319321324042302130432032a993a84298a285928591a4a943))).map Grid.toRows)
private def box17503_3_gram957_run16 : Option (Grid 11) := box17503_3_gram957_run16Rows.map Grid.ofRows
private theorem box17503_3_gram957_run16_eq : (box17503_3_gram957_run8.bind (run row17503Orientation.signs 8 0x913292319321324042302130432032a993a84298a285928591a4a943)) = box17503_3_gram957_run16 := by decide +kernel

private def box17503_3_gram957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram957_run16.bind (run row17503Orientation.signs 6 0x913292319321324042302130))).map Grid.toRows)
private def box17503_3_gram957_run24 : Option (Grid 11) := box17503_3_gram957_run24Rows.map Grid.ofRows
private theorem box17503_3_gram957_run24_eq : (box17503_3_gram957_run16.bind (run row17503Orientation.signs 6 0x913292319321324042302130)) = box17503_3_gram957_run24 := by decide +kernel

private theorem box17503_3_gram957_run : box17503_3_gram955_right.bind (run row17503Orientation.signs 30 0x913292319321324042302130432032a993a84298a285928591a4a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a0818031) = box17503_3_gram957_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x913292319321324042302130432032a993a84298a285928591a4a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a0818031 box17503_3_gram957_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x913292319321324042302130432032a993a84298a285928591a4a943954354a1a98193814381408182a042a0 box17503_3_gram957_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x913292319321324042302130432032a993a84298a285928591a4a943 box17503_3_gram957_run16_eq (box17503_3_gram957_run24_eq)))

def box17503_3_gram957 : Tree 11 := .close 30 0x913292319321324042302130432032a993a84298a285928591a4a943954354a1a98193814381408182a042a053a891a851a8918484a1a381a0818031
private theorem box17503_3_gram957_checked : box17503_3_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram955_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram957_run (by decide +kernel)

def box17503_3_gram955 : Tree 11 := .split 6 0xa28582a0a28582a0a25151a8 1 8 (133703210831663) box17503_3_gram956 box17503_3_gram957
private theorem box17503_3_gram955_checked : box17503_3_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram951_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram955_run box17503_3_gram955_left_eq box17503_3_gram955_right_eq box17503_3_gram956_checked box17503_3_gram957_checked

def box17503_3_gram951 : Tree 11 := .split 6 0x50a184a051a851a454a1a081 8 10 (-54435532648124) box17503_3_gram952 box17503_3_gram955
private theorem box17503_3_gram951_checked : box17503_3_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram950_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram951_run box17503_3_gram951_left_eq box17503_3_gram951_right_eq box17503_3_gram952_checked box17503_3_gram955_checked

private def box17503_3_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram950_right.bind (run row17503Orientation.signs 8 0x51a454a151a891a451a454a1a041a031))).map Grid.toRows)
private def box17503_3_gram958_run0 : Option (Grid 11) := box17503_3_gram958_run0Rows.map Grid.ofRows
private theorem box17503_3_gram958_run0_eq : (box17503_3_gram950_right.bind (run row17503Orientation.signs 8 0x51a454a151a891a451a454a1a041a031)) = box17503_3_gram958_run0 := by decide +kernel

private theorem box17503_3_gram958_run : box17503_3_gram950_right.bind (run row17503Orientation.signs 8 0x51a454a151a891a451a454a1a041a031) = box17503_3_gram958_run0 :=
  box17503_3_gram958_run0_eq

private def box17503_3_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram958_run0 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram958_left : Option (Grid 11) := box17503_3_gram958_leftRows.map Grid.ofRows
private theorem box17503_3_gram958_left_eq : splitChild? row17503Orientation.signs box17503_3_gram958_run0 0 0 8 10 (-54435532648124) false = box17503_3_gram958_left := by decide +kernel

private def box17503_3_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram958_run0 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram958_right : Option (Grid 11) := box17503_3_gram958_rightRows.map Grid.ofRows
private theorem box17503_3_gram958_right_eq : splitChild? row17503Orientation.signs box17503_3_gram958_run0 0 0 8 10 (-54435532648124) true = box17503_3_gram958_right := by decide +kernel

private def box17503_3_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram958_left.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a94393814381a371a941503153a891a851a884a591a4718387a184a154a150a1a981a381))).map Grid.toRows)
private def box17503_3_gram959_run0 : Option (Grid 11) := box17503_3_gram959_run0Rows.map Grid.ofRows
private theorem box17503_3_gram959_run0_eq : (box17503_3_gram958_left.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a94393814381a371a941503153a891a851a884a591a4718387a184a154a150a1a981a381)) = box17503_3_gram959_run0 := by decide +kernel

private def box17503_3_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram959_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a94393814381a371a941503153a891a851a884a5))).map Grid.toRows)
private def box17503_3_gram959_run8 : Option (Grid 11) := box17503_3_gram959_run8Rows.map Grid.ofRows
private theorem box17503_3_gram959_run8_eq : (box17503_3_gram959_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a94393814381a371a941503153a891a851a884a5)) = box17503_3_gram959_run8 := by decide +kernel

private def box17503_3_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram959_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a9439381))).map Grid.toRows)
private def box17503_3_gram959_run16 : Option (Grid 11) := box17503_3_gram959_run16Rows.map Grid.ofRows
private theorem box17503_3_gram959_run16_eq : (box17503_3_gram959_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a9439381)) = box17503_3_gram959_run16 := by decide +kernel

private def box17503_3_gram959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram959_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3))).map Grid.toRows)
private def box17503_3_gram959_run24 : Option (Grid 11) := box17503_3_gram959_run24Rows.map Grid.ofRows
private theorem box17503_3_gram959_run24_eq : (box17503_3_gram959_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3)) = box17503_3_gram959_run24 := by decide +kernel

private def box17503_3_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram959_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031))).map Grid.toRows)
private def box17503_3_gram959_run32 : Option (Grid 11) := box17503_3_gram959_run32Rows.map Grid.ofRows
private theorem box17503_3_gram959_run32_eq : (box17503_3_gram959_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a98192319031)) = box17503_3_gram959_run32 := by decide +kernel

private theorem box17503_3_gram959_run : box17503_3_gram958_left.bind (run row17503Orientation.signs 40 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a94393814381a371a941503153a891a851a884a591a4718387a184a154a150a1a981a381) = box17503_3_gram959_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a94393814381a371a941503153a891a851a884a591a4718387a184a154a150a1a981a381 box17503_3_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a94393814381a371a941503153a891a851a884a5 box17503_3_gram959_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a9439381 box17503_3_gram959_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3 box17503_3_gram959_run24_eq (box17503_3_gram959_run32_eq))))

def box17503_3_gram959 : Tree 11 := .close 40 0x9130931093a891a49052a98192319031321095a891a4a94393a891a8a98595a3a943215093a850a851a454a3a94393814381a371a941503153a891a851a884a591a4718387a184a154a150a1a981a381
private theorem box17503_3_gram959_checked : box17503_3_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram958_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram959_run (by decide +kernel)

private def box17503_3_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram958_right.bind (run row17503Orientation.signs 4 0x91a450a1a98184a0))).map Grid.toRows)
private def box17503_3_gram960_run0 : Option (Grid 11) := box17503_3_gram960_run0Rows.map Grid.ofRows
private theorem box17503_3_gram960_run0_eq : (box17503_3_gram958_right.bind (run row17503Orientation.signs 4 0x91a450a1a98184a0)) = box17503_3_gram960_run0 := by decide +kernel

private theorem box17503_3_gram960_run : box17503_3_gram958_right.bind (run row17503Orientation.signs 4 0x91a450a1a98184a0) = box17503_3_gram960_run0 :=
  box17503_3_gram960_run0_eq

private def box17503_3_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram960_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram960_left : Option (Grid 11) := box17503_3_gram960_leftRows.map Grid.ofRows
private theorem box17503_3_gram960_left_eq : splitChild? row17503Orientation.signs box17503_3_gram960_run0 0 0 1 8 (133703210831663) false = box17503_3_gram960_left := by decide +kernel

private def box17503_3_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram960_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram960_right : Option (Grid 11) := box17503_3_gram960_rightRows.map Grid.ofRows
private theorem box17503_3_gram960_right_eq : splitChild? row17503Orientation.signs box17503_3_gram960_run0 0 0 1 8 (133703210831663) true = box17503_3_gram960_right := by decide +kernel

private def box17503_3_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram960_left.bind (run row17503Orientation.signs 8 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943954354a1a9819381438182a0a250215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram961_run0 : Option (Grid 11) := box17503_3_gram961_run0Rows.map Grid.ofRows
private theorem box17503_3_gram961_run0_eq : (box17503_3_gram960_left.bind (run row17503Orientation.signs 8 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943954354a1a9819381438182a0a250215053a851a850a8918484a1a381a0818031)) = box17503_3_gram961_run0 := by decide +kernel

private def box17503_3_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram961_run0.bind (run row17503Orientation.signs 8 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943954354a1a9819381438182a0a2502150))).map Grid.toRows)
private def box17503_3_gram961_run8 : Option (Grid 11) := box17503_3_gram961_run8Rows.map Grid.ofRows
private theorem box17503_3_gram961_run8_eq : (box17503_3_gram961_run0.bind (run row17503Orientation.signs 8 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943954354a1a9819381438182a0a2502150)) = box17503_3_gram961_run8 := by decide +kernel

private def box17503_3_gram961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram961_run8.bind (run row17503Orientation.signs 8 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943))).map Grid.toRows)
private def box17503_3_gram961_run16 : Option (Grid 11) := box17503_3_gram961_run16Rows.map Grid.ofRows
private theorem box17503_3_gram961_run16_eq : (box17503_3_gram961_run8.bind (run row17503Orientation.signs 8 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943)) = box17503_3_gram961_run16 := by decide +kernel

private def box17503_3_gram961_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram961_run16.bind (run row17503Orientation.signs 8 0x9532928132418231532182a021303210))).map Grid.toRows)
private def box17503_3_gram961_run24 : Option (Grid 11) := box17503_3_gram961_run24Rows.map Grid.ofRows
private theorem box17503_3_gram961_run24_eq : (box17503_3_gram961_run16.bind (run row17503Orientation.signs 8 0x9532928132418231532182a021303210)) = box17503_3_gram961_run24 := by decide +kernel

private theorem box17503_3_gram961_run : box17503_3_gram960_left.bind (run row17503Orientation.signs 32 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943954354a1a9819381438182a0a250215053a851a850a8918484a1a381a0818031) = box17503_3_gram961_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943954354a1a9819381438182a0a250215053a851a850a8918484a1a381a0818031 box17503_3_gram961_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943954354a1a9819381438182a0a2502150 box17503_3_gram961_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943 box17503_3_gram961_run16_eq (box17503_3_gram961_run24_eq)))

def box17503_3_gram961 : Tree 11 := .close 32 0x9532928132418231532182a02130321032a995a893a8a2984298a2859285a943954354a1a9819381438182a0a250215053a851a850a8918484a1a381a0818031
private theorem box17503_3_gram961_checked : box17503_3_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram960_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram961_run (by decide +kernel)

private def box17503_3_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram960_right.bind (run row17503Orientation.signs 8 0x312032a9219882a5a285928591a495a3a293a943438182a0a25093a853a891a850a8a94384a150a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram962_run0 : Option (Grid 11) := box17503_3_gram962_run0Rows.map Grid.ofRows
private theorem box17503_3_gram962_run0_eq : (box17503_3_gram960_right.bind (run row17503Orientation.signs 8 0x312032a9219882a5a285928591a495a3a293a943438182a0a25093a853a891a850a8a94384a150a1a981a38193814381a0818031)) = box17503_3_gram962_run0 := by decide +kernel

private def box17503_3_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram962_run0.bind (run row17503Orientation.signs 8 0x312032a9219882a5a285928591a495a3a293a943438182a0a25093a853a891a850a8a943))).map Grid.toRows)
private def box17503_3_gram962_run8 : Option (Grid 11) := box17503_3_gram962_run8Rows.map Grid.ofRows
private theorem box17503_3_gram962_run8_eq : (box17503_3_gram962_run0.bind (run row17503Orientation.signs 8 0x312032a9219882a5a285928591a495a3a293a943438182a0a25093a853a891a850a8a943)) = box17503_3_gram962_run8 := by decide +kernel

private def box17503_3_gram962_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram962_run8.bind (run row17503Orientation.signs 8 0x312032a9219882a5a285928591a495a3a293a943))).map Grid.toRows)
private def box17503_3_gram962_run16 : Option (Grid 11) := box17503_3_gram962_run16Rows.map Grid.ofRows
private theorem box17503_3_gram962_run16_eq : (box17503_3_gram962_run8.bind (run row17503Orientation.signs 8 0x312032a9219882a5a285928591a495a3a293a943)) = box17503_3_gram962_run16 := by decide +kernel

private def box17503_3_gram962_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram962_run16.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_3_gram962_run24 : Option (Grid 11) := box17503_3_gram962_run24Rows.map Grid.ofRows
private theorem box17503_3_gram962_run24_eq : (box17503_3_gram962_run16.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_3_gram962_run24 := by decide +kernel

private theorem box17503_3_gram962_run : box17503_3_gram960_right.bind (run row17503Orientation.signs 26 0x312032a9219882a5a285928591a495a3a293a943438182a0a25093a853a891a850a8a94384a150a1a981a38193814381a0818031) = box17503_3_gram962_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a9219882a5a285928591a495a3a293a943438182a0a25093a853a891a850a8a94384a150a1a981a38193814381a0818031 box17503_3_gram962_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a9219882a5a285928591a495a3a293a943438182a0a25093a853a891a850a8a943 box17503_3_gram962_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a9219882a5a285928591a495a3a293a943 box17503_3_gram962_run16_eq (box17503_3_gram962_run24_eq)))

def box17503_3_gram962 : Tree 11 := .close 26 0x312032a9219882a5a285928591a495a3a293a943438182a0a25093a853a891a850a8a94384a150a1a981a38193814381a0818031
private theorem box17503_3_gram962_checked : box17503_3_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram960_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram962_run (by decide +kernel)

def box17503_3_gram960 : Tree 11 := .split 4 0x91a450a1a98184a0 1 8 (133703210831663) box17503_3_gram961 box17503_3_gram962
private theorem box17503_3_gram960_checked : box17503_3_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram958_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram960_run box17503_3_gram960_left_eq box17503_3_gram960_right_eq box17503_3_gram961_checked box17503_3_gram962_checked

def box17503_3_gram958 : Tree 11 := .split 8 0x51a454a151a891a451a454a1a041a031 8 10 (-54435532648124) box17503_3_gram959 box17503_3_gram960
private theorem box17503_3_gram958_checked : box17503_3_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram950_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram958_run box17503_3_gram958_left_eq box17503_3_gram958_right_eq box17503_3_gram959_checked box17503_3_gram960_checked

def box17503_3_gram950 : Tree 11 := .split 5 0x51a454a151a451a88031 1 10 (183073406781041) box17503_3_gram951 box17503_3_gram958
private theorem box17503_3_gram950_checked : box17503_3_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram942_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram950_run box17503_3_gram950_left_eq box17503_3_gram950_right_eq box17503_3_gram951_checked box17503_3_gram958_checked

def box17503_3_gram942 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram943 box17503_3_gram950
private theorem box17503_3_gram942_checked : box17503_3_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram918_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram942_run box17503_3_gram942_left_eq box17503_3_gram942_right_eq box17503_3_gram943_checked box17503_3_gram950_checked

def box17503_3_gram918 : Tree 11 := .split 1 0xa041 8 10 (-67299320061416) box17503_3_gram919 box17503_3_gram942
theorem box17503_3_gram918_checked : box17503_3_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram878_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram918_run box17503_3_gram918_left_eq box17503_3_gram918_right_eq box17503_3_gram919_checked box17503_3_gram942_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
