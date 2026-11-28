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
private theorem box17503_13_gram2025_run : box17503_13_gram1987_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1987_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1987_right

private def box17503_13_gram2025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1987_right 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram2025_left : Option (Grid 11) := box17503_13_gram2025_leftRows.map Grid.ofRows
private theorem box17503_13_gram2025_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1987_right 0 0 1 8 (128102879811978) false = box17503_13_gram2025_left := by decide +kernel

private def box17503_13_gram2025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1987_right 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram2025_right : Option (Grid 11) := box17503_13_gram2025_rightRows.map Grid.ofRows
private theorem box17503_13_gram2025_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1987_right 0 0 1 8 (128102879811978) true = box17503_13_gram2025_right := by decide +kernel

private def box17503_13_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2025_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_13_gram2026_run0 : Option (Grid 11) := box17503_13_gram2026_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2026_run0_eq : (box17503_13_gram2025_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_13_gram2026_run0 := by decide +kernel

private theorem box17503_13_gram2026_run : box17503_13_gram2025_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_13_gram2026_run0 :=
  box17503_13_gram2026_run0_eq

private def box17503_13_gram2026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2026_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2026_left : Option (Grid 11) := box17503_13_gram2026_leftRows.map Grid.ofRows
private theorem box17503_13_gram2026_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2026_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2026_left := by decide +kernel

private def box17503_13_gram2026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2026_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2026_right : Option (Grid 11) := box17503_13_gram2026_rightRows.map Grid.ofRows
private theorem box17503_13_gram2026_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2026_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2026_right := by decide +kernel

private def box17503_13_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2026_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081))).map Grid.toRows)
private def box17503_13_gram2027_run0 : Option (Grid 11) := box17503_13_gram2027_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2027_run0_eq : (box17503_13_gram2026_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081)) = box17503_13_gram2027_run0 := by decide +kernel

private def box17503_13_gram2027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2027_run0.bind (run row17503Orientation.signs 6 0x82a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram2027_run8 : Option (Grid 11) := box17503_13_gram2027_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2027_run8_eq : (box17503_13_gram2027_run0.bind (run row17503Orientation.signs 6 0x82a0a28582a0a28582a0a285)) = box17503_13_gram2027_run8 := by decide +kernel

private theorem box17503_13_gram2027_run : box17503_13_gram2026_left.bind (run row17503Orientation.signs 14 0x82a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081) = box17503_13_gram2027_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081 box17503_13_gram2027_run0_eq (box17503_13_gram2027_run8_eq)

private def box17503_13_gram2027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2027_run8 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2027_left : Option (Grid 11) := box17503_13_gram2027_leftRows.map Grid.ofRows
private theorem box17503_13_gram2027_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2027_run8 0 0 8 10 (-64079977208828) false = box17503_13_gram2027_left := by decide +kernel

private def box17503_13_gram2027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2027_run8 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2027_right : Option (Grid 11) := box17503_13_gram2027_rightRows.map Grid.ofRows
private theorem box17503_13_gram2027_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2027_run8 0 0 8 10 (-64079977208828) true = box17503_13_gram2027_right := by decide +kernel

private def box17503_13_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2027_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a94195809180a9209184905292a1a981908184a021a0958050a8a28591849084408184a0))).map Grid.toRows)
private def box17503_13_gram2028_run0 : Option (Grid 11) := box17503_13_gram2028_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2028_run0_eq : (box17503_13_gram2027_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a94195809180a9209184905292a1a981908184a021a0958050a8a28591849084408184a0)) = box17503_13_gram2028_run0 := by decide +kernel

private def box17503_13_gram2028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2028_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94195809180a9209184905292a1a981908184a0))).map Grid.toRows)
private def box17503_13_gram2028_run8 : Option (Grid 11) := box17503_13_gram2028_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2028_run8_eq : (box17503_13_gram2028_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94195809180a9209184905292a1a981908184a0)) = box17503_13_gram2028_run8 := by decide +kernel

private def box17503_13_gram2028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2028_run8.bind (run row17503Orientation.signs 6 0xa092905292a19081a9419580))).map Grid.toRows)
private def box17503_13_gram2028_run16 : Option (Grid 11) := box17503_13_gram2028_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2028_run16_eq : (box17503_13_gram2028_run8.bind (run row17503Orientation.signs 6 0xa092905292a19081a9419580)) = box17503_13_gram2028_run16 := by decide +kernel

private theorem box17503_13_gram2028_run : box17503_13_gram2027_left.bind (run row17503Orientation.signs 22 0xa092905292a19081a94195809180a9209184905292a1a981908184a021a0958050a8a28591849084408184a0) = box17503_13_gram2028_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa092905292a19081a94195809180a9209184905292a1a981908184a021a0958050a8a28591849084408184a0 box17503_13_gram2028_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa092905292a19081a94195809180a9209184905292a1a981908184a0 box17503_13_gram2028_run8_eq (box17503_13_gram2028_run16_eq))

def box17503_13_gram2028 : Tree 11 := .close 22 0xa092905292a19081a94195809180a9209184905292a1a981908184a021a0958050a8a28591849084408184a0
private theorem box17503_13_gram2028_checked : box17503_13_gram2028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2027_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2028_run (by decide +kernel)

private def box17503_13_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2027_right.bind (run row17503Orientation.signs 8 0x8094905292a1a9809580a9209582905292a1908184a082a021a0a980958050a8a28591849084a08184a082a0))).map Grid.toRows)
private def box17503_13_gram2029_run0 : Option (Grid 11) := box17503_13_gram2029_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2029_run0_eq : (box17503_13_gram2027_right.bind (run row17503Orientation.signs 8 0x8094905292a1a9809580a9209582905292a1908184a082a021a0a980958050a8a28591849084a08184a082a0)) = box17503_13_gram2029_run0 := by decide +kernel

private def box17503_13_gram2029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2029_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9809580a9209582905292a1908184a082a021a0a980))).map Grid.toRows)
private def box17503_13_gram2029_run8 : Option (Grid 11) := box17503_13_gram2029_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2029_run8_eq : (box17503_13_gram2029_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9809580a9209582905292a1908184a082a021a0a980)) = box17503_13_gram2029_run8 := by decide +kernel

private def box17503_13_gram2029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2029_run8.bind (run row17503Orientation.signs 6 0x8094905292a1a9809580a920))).map Grid.toRows)
private def box17503_13_gram2029_run16 : Option (Grid 11) := box17503_13_gram2029_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2029_run16_eq : (box17503_13_gram2029_run8.bind (run row17503Orientation.signs 6 0x8094905292a1a9809580a920)) = box17503_13_gram2029_run16 := by decide +kernel

private theorem box17503_13_gram2029_run : box17503_13_gram2027_right.bind (run row17503Orientation.signs 22 0x8094905292a1a9809580a9209582905292a1908184a082a021a0a980958050a8a28591849084a08184a082a0) = box17503_13_gram2029_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292a1a9809580a9209582905292a1908184a082a021a0a980958050a8a28591849084a08184a082a0 box17503_13_gram2029_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a9809580a9209582905292a1908184a082a021a0a980 box17503_13_gram2029_run8_eq (box17503_13_gram2029_run16_eq))

def box17503_13_gram2029 : Tree 11 := .close 22 0x8094905292a1a9809580a9209582905292a1908184a082a021a0a980958050a8a28591849084a08184a082a0
private theorem box17503_13_gram2029_checked : box17503_13_gram2029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2027_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2029_run (by decide +kernel)

def box17503_13_gram2027 : Tree 11 := .split 14 0x82a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081 8 10 (-64079977208828) box17503_13_gram2028 box17503_13_gram2029
private theorem box17503_13_gram2027_checked : box17503_13_gram2027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2026_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2027_run box17503_13_gram2027_left_eq box17503_13_gram2027_right_eq box17503_13_gram2028_checked box17503_13_gram2029_checked

private def box17503_13_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2026_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_13_gram2030_run0 : Option (Grid 11) := box17503_13_gram2030_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2030_run0_eq : (box17503_13_gram2026_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_13_gram2030_run0 := by decide +kernel

private theorem box17503_13_gram2030_run : box17503_13_gram2026_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_13_gram2030_run0 :=
  box17503_13_gram2030_run0_eq

private def box17503_13_gram2030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2030_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2030_left : Option (Grid 11) := box17503_13_gram2030_leftRows.map Grid.ofRows
private theorem box17503_13_gram2030_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2030_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram2030_left := by decide +kernel

private def box17503_13_gram2030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2030_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2030_right : Option (Grid 11) := box17503_13_gram2030_rightRows.map Grid.ofRows
private theorem box17503_13_gram2030_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2030_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram2030_right := by decide +kernel

private def box17503_13_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2030_left.bind (run row17503Orientation.signs 7 0xa28582a0a28591a482a0a25151a8))).map Grid.toRows)
private def box17503_13_gram2031_run0 : Option (Grid 11) := box17503_13_gram2031_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2031_run0_eq : (box17503_13_gram2030_left.bind (run row17503Orientation.signs 7 0xa28582a0a28591a482a0a25151a8)) = box17503_13_gram2031_run0 := by decide +kernel

private theorem box17503_13_gram2031_run : box17503_13_gram2030_left.bind (run row17503Orientation.signs 7 0xa28582a0a28591a482a0a25151a8) = box17503_13_gram2031_run0 :=
  box17503_13_gram2031_run0_eq

private def box17503_13_gram2031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2031_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2031_left : Option (Grid 11) := box17503_13_gram2031_leftRows.map Grid.ofRows
private theorem box17503_13_gram2031_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2031_run0 0 0 1 8 (116080718971593) false = box17503_13_gram2031_left := by decide +kernel

private def box17503_13_gram2031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2031_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2031_right : Option (Grid 11) := box17503_13_gram2031_rightRows.map Grid.ofRows
private theorem box17503_13_gram2031_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2031_run0 0 0 1 8 (116080718971593) true = box17503_13_gram2031_right := by decide +kernel

private def box17503_13_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2031_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a140a19381a0818031))).map Grid.toRows)
private def box17503_13_gram2032_run0 : Option (Grid 11) := box17503_13_gram2032_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2032_run0_eq : (box17503_13_gram2031_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a140a19381a0818031)) = box17503_13_gram2032_run0 := by decide +kernel

private def box17503_13_gram2032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2032_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a8))).map Grid.toRows)
private def box17503_13_gram2032_run8 : Option (Grid 11) := box17503_13_gram2032_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2032_run8_eq : (box17503_13_gram2032_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a8)) = box17503_13_gram2032_run8 := by decide +kernel

private def box17503_13_gram2032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2032_run8.bind (run row17503Orientation.signs 5 0xa940a920a285905292a1))).map Grid.toRows)
private def box17503_13_gram2032_run16 : Option (Grid 11) := box17503_13_gram2032_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2032_run16_eq : (box17503_13_gram2032_run8.bind (run row17503Orientation.signs 5 0xa940a920a285905292a1)) = box17503_13_gram2032_run16 := by decide +kernel

private theorem box17503_13_gram2032_run : box17503_13_gram2031_left.bind (run row17503Orientation.signs 21 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a140a19381a0818031) = box17503_13_gram2032_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a140a19381a0818031 box17503_13_gram2032_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a920a285905292a1a9819081408184a082a021a0958050a8 box17503_13_gram2032_run8_eq (box17503_13_gram2032_run16_eq))

def box17503_13_gram2032 : Tree 11 := .close 21 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a140a19381a0818031
private theorem box17503_13_gram2032_checked : box17503_13_gram2032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2031_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2032_run (by decide +kernel)

private def box17503_13_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2031_right.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a3818031))).map Grid.toRows)
private def box17503_13_gram2033_run0 : Option (Grid 11) := box17503_13_gram2033_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2033_run0_eq : (box17503_13_gram2031_right.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a3818031)) = box17503_13_gram2033_run0 := by decide +kernel

private def box17503_13_gram2033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2033_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381))).map Grid.toRows)
private def box17503_13_gram2033_run8 : Option (Grid 11) := box17503_13_gram2033_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2033_run8_eq : (box17503_13_gram2033_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381)) = box17503_13_gram2033_run8 := by decide +kernel

private def box17503_13_gram2033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2033_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a8))).map Grid.toRows)
private def box17503_13_gram2033_run16 : Option (Grid 11) := box17503_13_gram2033_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2033_run16_eq : (box17503_13_gram2033_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a8)) = box17503_13_gram2033_run16 := by decide +kernel

private theorem box17503_13_gram2033_run : box17503_13_gram2031_right.bind (run row17503Orientation.signs 20 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a3818031) = box17503_13_gram2033_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a3818031 box17503_13_gram2033_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a8a2859285a943954354a1a98193814381 box17503_13_gram2033_run8_eq (box17503_13_gram2033_run16_eq))

def box17503_13_gram2033 : Tree 11 := .close 20 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a3818031
private theorem box17503_13_gram2033_checked : box17503_13_gram2033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2031_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2033_run (by decide +kernel)

def box17503_13_gram2031 : Tree 11 := .split 7 0xa28582a0a28591a482a0a25151a8 1 8 (116080718971593) box17503_13_gram2032 box17503_13_gram2033
private theorem box17503_13_gram2031_checked : box17503_13_gram2031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2030_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2031_run box17503_13_gram2031_left_eq box17503_13_gram2031_right_eq box17503_13_gram2032_checked box17503_13_gram2033_checked

private def box17503_13_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2030_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a9809580a285908182a0a28591849084904184a082a0a25050a8918484a140a1a081))).map Grid.toRows)
private def box17503_13_gram2034_run0 : Option (Grid 11) := box17503_13_gram2034_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2034_run0_eq : (box17503_13_gram2030_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a9809580a285908182a0a28591849084904184a082a0a25050a8918484a140a1a081)) = box17503_13_gram2034_run0 := by decide +kernel

private def box17503_13_gram2034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2034_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a9809580a285908182a0a285918490849041))).map Grid.toRows)
private def box17503_13_gram2034_run8 : Option (Grid 11) := box17503_13_gram2034_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2034_run8_eq : (box17503_13_gram2034_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a9809580a285908182a0a285918490849041)) = box17503_13_gram2034_run8 := by decide +kernel

private def box17503_13_gram2034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2034_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a980))).map Grid.toRows)
private def box17503_13_gram2034_run16 : Option (Grid 11) := box17503_13_gram2034_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2034_run16_eq : (box17503_13_gram2034_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a980)) = box17503_13_gram2034_run16 := by decide +kernel

private def box17503_13_gram2034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2034_run16.bind (run row17503Orientation.signs 6 0x90a2a092905292a1a9819081))).map Grid.toRows)
private def box17503_13_gram2034_run24 : Option (Grid 11) := box17503_13_gram2034_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2034_run24_eq : (box17503_13_gram2034_run16.bind (run row17503Orientation.signs 6 0x90a2a092905292a1a9819081)) = box17503_13_gram2034_run24 := by decide +kernel

private theorem box17503_13_gram2034_run : box17503_13_gram2030_right.bind (run row17503Orientation.signs 30 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a9809580a285908182a0a28591849084904184a082a0a25050a8918484a140a1a081) = box17503_13_gram2034_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a9809580a285908182a0a28591849084904184a082a0a25050a8918484a140a1a081 box17503_13_gram2034_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a9809580a285908182a0a285918490849041 box17503_13_gram2034_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a980 box17503_13_gram2034_run16_eq (box17503_13_gram2034_run24_eq)))

def box17503_13_gram2034 : Tree 11 := .close 30 0x90a2a092905292a1a981908191a4a920905221a0a285928582a0a9809580a285908182a0a28591849084904184a082a0a25050a8918484a140a1a081
private theorem box17503_13_gram2034_checked : box17503_13_gram2034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2030_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2034_run (by decide +kernel)

def box17503_13_gram2030 : Tree 11 := .split 2 0x51a4a041 8 10 (-64079977208828) box17503_13_gram2031 box17503_13_gram2034
private theorem box17503_13_gram2030_checked : box17503_13_gram2030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2026_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2030_run box17503_13_gram2030_left_eq box17503_13_gram2030_right_eq box17503_13_gram2031_checked box17503_13_gram2034_checked

def box17503_13_gram2026 : Tree 11 := .split 2 0xa0818031 1 10 (163102426405524) box17503_13_gram2027 box17503_13_gram2030
private theorem box17503_13_gram2026_checked : box17503_13_gram2026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2025_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2026_run box17503_13_gram2026_left_eq box17503_13_gram2026_right_eq box17503_13_gram2027_checked box17503_13_gram2030_checked

private def box17503_13_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2025_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram2035_run0 : Option (Grid 11) := box17503_13_gram2035_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2035_run0_eq : (box17503_13_gram2025_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram2035_run0 := by decide +kernel

private theorem box17503_13_gram2035_run : box17503_13_gram2025_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram2035_run0 :=
  box17503_13_gram2035_run0_eq

private def box17503_13_gram2035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2035_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2035_left : Option (Grid 11) := box17503_13_gram2035_leftRows.map Grid.ofRows
private theorem box17503_13_gram2035_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2035_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2035_left := by decide +kernel

private def box17503_13_gram2035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2035_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2035_right : Option (Grid 11) := box17503_13_gram2035_rightRows.map Grid.ofRows
private theorem box17503_13_gram2035_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2035_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2035_right := by decide +kernel

private def box17503_13_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2035_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_13_gram2036_run0 : Option (Grid 11) := box17503_13_gram2036_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2036_run0_eq : (box17503_13_gram2035_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_13_gram2036_run0 := by decide +kernel

private theorem box17503_13_gram2036_run : box17503_13_gram2035_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_13_gram2036_run0 :=
  box17503_13_gram2036_run0_eq

private def box17503_13_gram2036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2036_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2036_left : Option (Grid 11) := box17503_13_gram2036_leftRows.map Grid.ofRows
private theorem box17503_13_gram2036_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2036_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram2036_left := by decide +kernel

private def box17503_13_gram2036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2036_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2036_right : Option (Grid 11) := box17503_13_gram2036_rightRows.map Grid.ofRows
private theorem box17503_13_gram2036_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2036_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram2036_right := by decide +kernel

private def box17503_13_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2036_left.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a25191a851a8))).map Grid.toRows)
private def box17503_13_gram2037_run0 : Option (Grid 11) := box17503_13_gram2037_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2037_run0_eq : (box17503_13_gram2036_left.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a25191a851a8)) = box17503_13_gram2037_run0 := by decide +kernel

private theorem box17503_13_gram2037_run : box17503_13_gram2036_left.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a25191a851a8) = box17503_13_gram2037_run0 :=
  box17503_13_gram2037_run0_eq

private def box17503_13_gram2037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2037_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2037_left : Option (Grid 11) := box17503_13_gram2037_leftRows.map Grid.ofRows
private theorem box17503_13_gram2037_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2037_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2037_left := by decide +kernel

private def box17503_13_gram2037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2037_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2037_right : Option (Grid 11) := box17503_13_gram2037_rightRows.map Grid.ofRows
private theorem box17503_13_gram2037_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2037_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2037_right := by decide +kernel

private def box17503_13_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2037_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a1a381a08140818031))).map Grid.toRows)
private def box17503_13_gram2038_run0 : Option (Grid 11) := box17503_13_gram2038_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2038_run0_eq : (box17503_13_gram2037_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a1a381a08140818031)) = box17503_13_gram2038_run0 := by decide +kernel

private def box17503_13_gram2038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2038_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_13_gram2038_run8 : Option (Grid 11) := box17503_13_gram2038_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2038_run8_eq : (box17503_13_gram2038_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a8)) = box17503_13_gram2038_run8 := by decide +kernel

private def box17503_13_gram2038_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2038_run8.bind (run row17503Orientation.signs 7 0x8410409890529285954382a093a8))).map Grid.toRows)
private def box17503_13_gram2038_run16 : Option (Grid 11) := box17503_13_gram2038_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2038_run16_eq : (box17503_13_gram2038_run8.bind (run row17503Orientation.signs 7 0x8410409890529285954382a093a8)) = box17503_13_gram2038_run16 := by decide +kernel

private theorem box17503_13_gram2038_run : box17503_13_gram2037_left.bind (run row17503Orientation.signs 23 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a1a381a08140818031) = box17503_13_gram2038_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a1a381a08140818031 box17503_13_gram2038_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a8 box17503_13_gram2038_run8_eq (box17503_13_gram2038_run16_eq))

def box17503_13_gram2038 : Tree 11 := .close 23 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a1a381a08140818031
private theorem box17503_13_gram2038_checked : box17503_13_gram2038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2037_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2038_run (by decide +kernel)

private def box17503_13_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2037_right.bind (run row17503Orientation.signs 8 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943954354a19381438182a053a891a850a891a4908484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram2039_run0 : Option (Grid 11) := box17503_13_gram2039_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2039_run0_eq : (box17503_13_gram2037_right.bind (run row17503Orientation.signs 8 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943954354a19381438182a053a891a850a891a4908484a140a1a981a381a0818031)) = box17503_13_gram2039_run0 := by decide +kernel

private def box17503_13_gram2039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2039_run0.bind (run row17503Orientation.signs 8 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943954354a19381438182a053a891a850a8))).map Grid.toRows)
private def box17503_13_gram2039_run8 : Option (Grid 11) := box17503_13_gram2039_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2039_run8_eq : (box17503_13_gram2039_run0.bind (run row17503Orientation.signs 8 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943954354a19381438182a053a891a850a8)) = box17503_13_gram2039_run8 := by decide +kernel

private def box17503_13_gram2039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2039_run8.bind (run row17503Orientation.signs 8 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943))).map Grid.toRows)
private def box17503_13_gram2039_run16 : Option (Grid 11) := box17503_13_gram2039_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2039_run16_eq : (box17503_13_gram2039_run8.bind (run row17503Orientation.signs 8 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943)) = box17503_13_gram2039_run16 := by decide +kernel

private def box17503_13_gram2039_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2039_run16.bind (run row17503Orientation.signs 8 0x9084409390a2938143814081a941a041849091804098a285))).map Grid.toRows)
private def box17503_13_gram2039_run24 : Option (Grid 11) := box17503_13_gram2039_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2039_run24_eq : (box17503_13_gram2039_run16.bind (run row17503Orientation.signs 8 0x9084409390a2938143814081a941a041849091804098a285)) = box17503_13_gram2039_run24 := by decide +kernel

private def box17503_13_gram2039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2039_run24.bind (run row17503Orientation.signs 4 0x9084409390a29381))).map Grid.toRows)
private def box17503_13_gram2039_run32 : Option (Grid 11) := box17503_13_gram2039_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2039_run32_eq : (box17503_13_gram2039_run24.bind (run row17503Orientation.signs 4 0x9084409390a29381)) = box17503_13_gram2039_run32 := by decide +kernel

private theorem box17503_13_gram2039_run : box17503_13_gram2037_right.bind (run row17503Orientation.signs 36 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943954354a19381438182a053a891a850a891a4908484a140a1a981a381a0818031) = box17503_13_gram2039_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943954354a19381438182a053a891a850a891a4908484a140a1a981a381a0818031 box17503_13_gram2039_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943954354a19381438182a053a891a850a8 box17503_13_gram2039_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943 box17503_13_gram2039_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9084409390a2938143814081a941a041849091804098a285 box17503_13_gram2039_run24_eq (box17503_13_gram2039_run32_eq))))

def box17503_13_gram2039 : Tree 11 := .close 36 0x9084409390a2938143814081a941a041849091804098a28591a490529285908182a095a8a285a943954354a19381438182a053a891a850a891a4908484a140a1a981a381a0818031
private theorem box17503_13_gram2039_checked : box17503_13_gram2039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2037_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2039_run (by decide +kernel)

def box17503_13_gram2037 : Tree 11 := .split 8 0x903191a4a981938191a4a25191a851a8 1 8 (140125040652363) box17503_13_gram2038 box17503_13_gram2039
private theorem box17503_13_gram2037_checked : box17503_13_gram2037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2036_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2037_run box17503_13_gram2037_left_eq box17503_13_gram2037_right_eq box17503_13_gram2038_checked box17503_13_gram2039_checked

private def box17503_13_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2036_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a251904151a840a1a081))).map Grid.toRows)
private def box17503_13_gram2040_run0 : Option (Grid 11) := box17503_13_gram2040_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2040_run0_eq : (box17503_13_gram2036_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a251904151a840a1a081)) = box17503_13_gram2040_run0 := by decide +kernel

private def box17503_13_gram2040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2040_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_13_gram2040_run8 : Option (Grid 11) := box17503_13_gram2040_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2040_run8_eq : (box17503_13_gram2040_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_13_gram2040_run8 := by decide +kernel

private theorem box17503_13_gram2040_run : box17503_13_gram2036_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a28582a0a251904151a840a1a081) = box17503_13_gram2040_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a251904151a840a1a081 box17503_13_gram2040_run0_eq (box17503_13_gram2040_run8_eq)

private def box17503_13_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2040_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2040_left : Option (Grid 11) := box17503_13_gram2040_leftRows.map Grid.ofRows
private theorem box17503_13_gram2040_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2040_run8 0 0 1 8 (140125040652363) false = box17503_13_gram2040_left := by decide +kernel

private def box17503_13_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2040_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2040_right : Option (Grid 11) := box17503_13_gram2040_rightRows.map Grid.ofRows
private theorem box17503_13_gram2040_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2040_run8 0 0 1 8 (140125040652363) true = box17503_13_gram2040_right := by decide +kernel

private def box17503_13_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2040_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2041_run0 : Option (Grid 11) := box17503_13_gram2041_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2041_run0_eq : (box17503_13_gram2040_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_13_gram2041_run0 := by decide +kernel

private def box17503_13_gram2041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2041_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_13_gram2041_run8 : Option (Grid 11) := box17503_13_gram2041_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2041_run8_eq : (box17503_13_gram2041_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_13_gram2041_run8 := by decide +kernel

private def box17503_13_gram2041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2041_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram2041_run16 : Option (Grid 11) := box17503_13_gram2041_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2041_run16_eq : (box17503_13_gram2041_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram2041_run16 := by decide +kernel

private theorem box17503_13_gram2041_run : box17503_13_gram2040_left.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_13_gram2041_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_13_gram2041_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_13_gram2041_run8_eq (box17503_13_gram2041_run16_eq))

def box17503_13_gram2041 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram2041_checked : box17503_13_gram2041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2040_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2041_run (by decide +kernel)

private def box17503_13_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2040_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2042_run0 : Option (Grid 11) := box17503_13_gram2042_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2042_run0_eq : (box17503_13_gram2040_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031)) = box17503_13_gram2042_run0 := by decide +kernel

private def box17503_13_gram2042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2042_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_13_gram2042_run8 : Option (Grid 11) := box17503_13_gram2042_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2042_run8_eq : (box17503_13_gram2042_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a0)) = box17503_13_gram2042_run8 := by decide +kernel

private def box17503_13_gram2042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2042_run8.bind (run row17503Orientation.signs 6 0x43104098905292a8a2859285))).map Grid.toRows)
private def box17503_13_gram2042_run16 : Option (Grid 11) := box17503_13_gram2042_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2042_run16_eq : (box17503_13_gram2042_run8.bind (run row17503Orientation.signs 6 0x43104098905292a8a2859285)) = box17503_13_gram2042_run16 := by decide +kernel

private theorem box17503_13_gram2042_run : box17503_13_gram2040_right.bind (run row17503Orientation.signs 22 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031) = box17503_13_gram2042_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031 box17503_13_gram2042_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098905292a8a2859285a943954354a1a98193814381408182a0 box17503_13_gram2042_run8_eq (box17503_13_gram2042_run16_eq))

def box17503_13_gram2042 : Tree 11 := .close 22 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031
private theorem box17503_13_gram2042_checked : box17503_13_gram2042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2040_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2042_run (by decide +kernel)

def box17503_13_gram2040 : Tree 11 := .split 11 0xa28582a0a28582a0a28582a0a251904151a840a1a081 1 8 (140125040652363) box17503_13_gram2041 box17503_13_gram2042
private theorem box17503_13_gram2040_checked : box17503_13_gram2040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2036_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2040_run box17503_13_gram2040_left_eq box17503_13_gram2040_right_eq box17503_13_gram2041_checked box17503_13_gram2042_checked

def box17503_13_gram2036 : Tree 11 := .split 1 0x51a4 8 10 (-64079977208828) box17503_13_gram2037 box17503_13_gram2040
private theorem box17503_13_gram2036_checked : box17503_13_gram2036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2035_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2036_run box17503_13_gram2036_left_eq box17503_13_gram2036_right_eq box17503_13_gram2037_checked box17503_13_gram2040_checked

private def box17503_13_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2035_right.bind (run row17503Orientation.signs 8 0x91a4a98191a451a484a040a1a081a031))).map Grid.toRows)
private def box17503_13_gram2043_run0 : Option (Grid 11) := box17503_13_gram2043_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2043_run0_eq : (box17503_13_gram2035_right.bind (run row17503Orientation.signs 8 0x91a4a98191a451a484a040a1a081a031)) = box17503_13_gram2043_run0 := by decide +kernel

private theorem box17503_13_gram2043_run : box17503_13_gram2035_right.bind (run row17503Orientation.signs 8 0x91a4a98191a451a484a040a1a081a031) = box17503_13_gram2043_run0 :=
  box17503_13_gram2043_run0_eq

private def box17503_13_gram2043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2043_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2043_left : Option (Grid 11) := box17503_13_gram2043_leftRows.map Grid.ofRows
private theorem box17503_13_gram2043_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2043_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram2043_left := by decide +kernel

private def box17503_13_gram2043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2043_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2043_right : Option (Grid 11) := box17503_13_gram2043_rightRows.map Grid.ofRows
private theorem box17503_13_gram2043_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2043_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram2043_right := by decide +kernel

private def box17503_13_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2043_left.bind (run row17503Orientation.signs 7 0x50a191a851a891a484a1a981a081))).map Grid.toRows)
private def box17503_13_gram2044_run0 : Option (Grid 11) := box17503_13_gram2044_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2044_run0_eq : (box17503_13_gram2043_left.bind (run row17503Orientation.signs 7 0x50a191a851a891a484a1a981a081)) = box17503_13_gram2044_run0 := by decide +kernel

private theorem box17503_13_gram2044_run : box17503_13_gram2043_left.bind (run row17503Orientation.signs 7 0x50a191a851a891a484a1a981a081) = box17503_13_gram2044_run0 :=
  box17503_13_gram2044_run0_eq

private def box17503_13_gram2044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2044_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2044_left : Option (Grid 11) := box17503_13_gram2044_leftRows.map Grid.ofRows
private theorem box17503_13_gram2044_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2044_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2044_left := by decide +kernel

private def box17503_13_gram2044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2044_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2044_right : Option (Grid 11) := box17503_13_gram2044_rightRows.map Grid.ofRows
private theorem box17503_13_gram2044_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2044_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2044_right := by decide +kernel

private def box17503_13_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2044_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a28582a0a943954354a143814081a25193a853a851a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2045_run0 : Option (Grid 11) := box17503_13_gram2045_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2045_run0_eq : (box17503_13_gram2044_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a28582a0a943954354a143814081a25193a853a851a850a8a94384a1a38193814381a0818031)) = box17503_13_gram2045_run0 := by decide +kernel

private def box17503_13_gram2045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2045_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a28582a0a943954354a143814081a25193a853a851a8))).map Grid.toRows)
private def box17503_13_gram2045_run8 : Option (Grid 11) := box17503_13_gram2045_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2045_run8_eq : (box17503_13_gram2045_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a28582a0a943954354a143814081a25193a853a851a8)) = box17503_13_gram2045_run8 := by decide +kernel

private def box17503_13_gram2045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2045_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a28582a0a943))).map Grid.toRows)
private def box17503_13_gram2045_run16 : Option (Grid 11) := box17503_13_gram2045_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2045_run16_eq : (box17503_13_gram2045_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a28582a0a943)) = box17503_13_gram2045_run16 := by decide +kernel

private def box17503_13_gram2045_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2045_run16.bind (run row17503Orientation.signs 4 0x809490a29052a285))).map Grid.toRows)
private def box17503_13_gram2045_run24 : Option (Grid 11) := box17503_13_gram2045_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2045_run24_eq : (box17503_13_gram2045_run16.bind (run row17503Orientation.signs 4 0x809490a29052a285)) = box17503_13_gram2045_run24 := by decide +kernel

private theorem box17503_13_gram2045_run : box17503_13_gram2044_left.bind (run row17503Orientation.signs 28 0x809490a29052a2859285a94382a095a893a8a28582a0a943954354a143814081a25193a853a851a850a8a94384a1a38193814381a0818031) = box17503_13_gram2045_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a29052a2859285a94382a095a893a8a28582a0a943954354a143814081a25193a853a851a850a8a94384a1a38193814381a0818031 box17503_13_gram2045_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a29052a2859285a94382a095a893a8a28582a0a943954354a143814081a25193a853a851a8 box17503_13_gram2045_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a29052a2859285a94382a095a893a8a28582a0a943 box17503_13_gram2045_run16_eq (box17503_13_gram2045_run24_eq)))

def box17503_13_gram2045 : Tree 11 := .close 28 0x809490a29052a2859285a94382a095a893a8a28582a0a943954354a143814081a25193a853a851a850a8a94384a1a38193814381a0818031
private theorem box17503_13_gram2045_checked : box17503_13_gram2045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2044_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2045_run (by decide +kernel)

private def box17503_13_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2044_right.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031215093a853a891a851a850a887a37183a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2046_run0 : Option (Grid 11) := box17503_13_gram2046_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2046_run0_eq : (box17503_13_gram2044_right.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031215093a853a891a851a850a887a37183a94387a184a1a38193814381a0818031)) = box17503_13_gram2046_run0 := by decide +kernel

private def box17503_13_gram2046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2046_run0.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031215093a853a891a851a850a887a37183))).map Grid.toRows)
private def box17503_13_gram2046_run8 : Option (Grid 11) := box17503_13_gram2046_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2046_run8_eq : (box17503_13_gram2046_run0.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031215093a853a891a851a850a887a37183)) = box17503_13_gram2046_run8 := by decide +kernel

private def box17503_13_gram2046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2046_run8.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031))).map Grid.toRows)
private def box17503_13_gram2046_run16 : Option (Grid 11) := box17503_13_gram2046_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2046_run16_eq : (box17503_13_gram2046_run8.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031)) = box17503_13_gram2046_run16 := by decide +kernel

private def box17503_13_gram2046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2046_run16.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a943))).map Grid.toRows)
private def box17503_13_gram2046_run24 : Option (Grid 11) := box17503_13_gram2046_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2046_run24_eq : (box17503_13_gram2046_run16.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a943)) = box17503_13_gram2046_run24 := by decide +kernel

private def box17503_13_gram2046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2046_run24.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a943))).map Grid.toRows)
private def box17503_13_gram2046_run32 : Option (Grid 11) := box17503_13_gram2046_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2046_run32_eq : (box17503_13_gram2046_run24.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a943)) = box17503_13_gram2046_run32 := by decide +kernel

private def box17503_13_gram2046_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2046_run32.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a8429692859052))).map Grid.toRows)
private def box17503_13_gram2046_run40 : Option (Grid 11) := box17503_13_gram2046_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2046_run40_eq : (box17503_13_gram2046_run32.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a8429692859052)) = box17503_13_gram2046_run40 := by decide +kernel

private def box17503_13_gram2046_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2046_run40.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253))).map Grid.toRows)
private def box17503_13_gram2046_run48 : Option (Grid 11) := box17503_13_gram2046_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2046_run48_eq : (box17503_13_gram2046_run40.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a482a3a293a253)) = box17503_13_gram2046_run48 := by decide +kernel

private def box17503_13_gram2046_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2046_run48.bind (run row17503Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box17503_13_gram2046_run56 : Option (Grid 11) := box17503_13_gram2046_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2046_run56_eq : (box17503_13_gram2046_run48.bind (run row17503Orientation.signs 2 0x312032a8)) = box17503_13_gram2046_run56 := by decide +kernel

private theorem box17503_13_gram2046_run : box17503_13_gram2044_right.bind (run row17503Orientation.signs 58 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031215093a853a891a851a850a887a37183a94387a184a1a38193814381a0818031) = box17503_13_gram2046_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031215093a853a891a851a850a887a37183a94387a184a1a38193814381a0818031 box17503_13_gram2046_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031215093a853a891a851a850a887a37183 box17503_13_gram2046_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031 box17503_13_gram2046_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a943 box17503_13_gram2046_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a943 box17503_13_gram2046_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a8429692859052 box17503_13_gram2046_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a8219882a5a285928591a482a3a293a253 box17503_13_gram2046_run48_eq (box17503_13_gram2046_run56_eq)))))))

def box17503_13_gram2046 : Tree 11 := .close 58 0x312032a8219882a5a285928591a482a3a293a253a9439180324093a853a842969285905282a0648064a986a7a285928587a3a9439081a371425182a095a893a87183a9439543605254a143814081a371a2519031215093a853a891a851a850a887a37183a94387a184a1a38193814381a0818031
private theorem box17503_13_gram2046_checked : box17503_13_gram2046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2044_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2046_run (by decide +kernel)

def box17503_13_gram2044 : Tree 11 := .split 7 0x50a191a851a891a484a1a981a081 1 8 (140125040652363) box17503_13_gram2045 box17503_13_gram2046
private theorem box17503_13_gram2044_checked : box17503_13_gram2044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2043_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2044_run box17503_13_gram2044_left_eq box17503_13_gram2044_right_eq box17503_13_gram2045_checked box17503_13_gram2046_checked

private def box17503_13_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2043_right.bind (run row17503Orientation.signs 3 0xa25151a884a1))).map Grid.toRows)
private def box17503_13_gram2047_run0 : Option (Grid 11) := box17503_13_gram2047_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2047_run0_eq : (box17503_13_gram2043_right.bind (run row17503Orientation.signs 3 0xa25151a884a1)) = box17503_13_gram2047_run0 := by decide +kernel

private theorem box17503_13_gram2047_run : box17503_13_gram2043_right.bind (run row17503Orientation.signs 3 0xa25151a884a1) = box17503_13_gram2047_run0 :=
  box17503_13_gram2047_run0_eq

private def box17503_13_gram2047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2047_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2047_left : Option (Grid 11) := box17503_13_gram2047_leftRows.map Grid.ofRows
private theorem box17503_13_gram2047_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2047_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2047_left := by decide +kernel

private def box17503_13_gram2047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2047_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2047_right : Option (Grid 11) := box17503_13_gram2047_rightRows.map Grid.ofRows
private theorem box17503_13_gram2047_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2047_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2047_right := by decide +kernel

private def box17503_13_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2047_left.bind (run row17503Orientation.signs 8 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a94354a1a9814381908182a053a850a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram2048_run0 : Option (Grid 11) := box17503_13_gram2048_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2048_run0_eq : (box17503_13_gram2047_left.bind (run row17503Orientation.signs 8 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a94354a1a9814381908182a053a850a891849084908384a140a1a3819381a0818031)) = box17503_13_gram2048_run0 := by decide +kernel

private def box17503_13_gram2048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2048_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a94354a1a9814381908182a053a850a89184))).map Grid.toRows)
private def box17503_13_gram2048_run8 : Option (Grid 11) := box17503_13_gram2048_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2048_run8_eq : (box17503_13_gram2048_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a94354a1a9814381908182a053a850a89184)) = box17503_13_gram2048_run8 := by decide +kernel

private def box17503_13_gram2048_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2048_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a943))).map Grid.toRows)
private def box17503_13_gram2048_run16 : Option (Grid 11) := box17503_13_gram2048_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2048_run16_eq : (box17503_13_gram2048_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a943)) = box17503_13_gram2048_run16 := by decide +kernel

private def box17503_13_gram2048_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2048_run16.bind (run row17503Orientation.signs 8 0x90a29081a941a04191804098a285905282a092a8))).map Grid.toRows)
private def box17503_13_gram2048_run24 : Option (Grid 11) := box17503_13_gram2048_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2048_run24_eq : (box17503_13_gram2048_run16.bind (run row17503Orientation.signs 8 0x90a29081a941a04191804098a285905282a092a8)) = box17503_13_gram2048_run24 := by decide +kernel

private def box17503_13_gram2048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2048_run24.bind (run row17503Orientation.signs 2 0x90a29081))).map Grid.toRows)
private def box17503_13_gram2048_run32 : Option (Grid 11) := box17503_13_gram2048_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2048_run32_eq : (box17503_13_gram2048_run24.bind (run row17503Orientation.signs 2 0x90a29081)) = box17503_13_gram2048_run32 := by decide +kernel

private theorem box17503_13_gram2048_run : box17503_13_gram2047_left.bind (run row17503Orientation.signs 34 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a94354a1a9814381908182a053a850a891849084908384a140a1a3819381a0818031) = box17503_13_gram2048_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a94354a1a9814381908182a053a850a891849084908384a140a1a3819381a0818031 box17503_13_gram2048_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a94354a1a9814381908182a053a850a89184 box17503_13_gram2048_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a943 box17503_13_gram2048_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90a29081a941a04191804098a285905282a092a8 box17503_13_gram2048_run24_eq (box17503_13_gram2048_run32_eq))))

def box17503_13_gram2048 : Tree 11 := .close 34 0x90a29081a941a04191804098a285905282a092a8a2859285a943954382a093a8a285a94354a1a9814381908182a053a850a891849084908384a140a1a3819381a0818031
private theorem box17503_13_gram2048_checked : box17503_13_gram2048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2047_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2048_run (by decide +kernel)

private def box17503_13_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2047_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a943954354a143814081903182a093a853a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2049_run0 : Option (Grid 11) := box17503_13_gram2049_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2049_run0_eq : (box17503_13_gram2047_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a943954354a143814081903182a093a853a850a8a94384a1a981a38193814381a0818031)) = box17503_13_gram2049_run0 := by decide +kernel

private def box17503_13_gram2049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2049_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a943954354a143814081903182a093a853a850a8))).map Grid.toRows)
private def box17503_13_gram2049_run8 : Option (Grid 11) := box17503_13_gram2049_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2049_run8_eq : (box17503_13_gram2049_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a943954354a143814081903182a093a853a850a8)) = box17503_13_gram2049_run8 := by decide +kernel

private def box17503_13_gram2049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2049_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a9439543))).map Grid.toRows)
private def box17503_13_gram2049_run16 : Option (Grid 11) := box17503_13_gram2049_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2049_run16_eq : (box17503_13_gram2049_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a9439543)) = box17503_13_gram2049_run16 := by decide +kernel

private def box17503_13_gram2049_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2049_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a285))).map Grid.toRows)
private def box17503_13_gram2049_run24 : Option (Grid 11) := box17503_13_gram2049_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2049_run24_eq : (box17503_13_gram2049_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a285)) = box17503_13_gram2049_run24 := by decide +kernel

private def box17503_13_gram2049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2049_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a94343818490))).map Grid.toRows)
private def box17503_13_gram2049_run32 : Option (Grid 11) := box17503_13_gram2049_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2049_run32_eq : (box17503_13_gram2049_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298829592859184a94343818490)) = box17503_13_gram2049_run32 := by decide +kernel

private def box17503_13_gram2049_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2049_run32.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_13_gram2049_run40 : Option (Grid 11) := box17503_13_gram2049_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2049_run40_eq : (box17503_13_gram2049_run32.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_13_gram2049_run40 := by decide +kernel

private theorem box17503_13_gram2049_run : box17503_13_gram2047_right.bind (run row17503Orientation.signs 43 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a943954354a143814081903182a093a853a850a8a94384a1a981a38193814381a0818031) = box17503_13_gram2049_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a943954354a143814081903182a093a853a850a8a94384a1a981a38193814381a0818031 box17503_13_gram2049_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a943954354a143814081903182a093a853a850a8 box17503_13_gram2049_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a9439543 box17503_13_gram2049_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a285 box17503_13_gram2049_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a993a8a298829592859184a94343818490 box17503_13_gram2049_run32_eq (box17503_13_gram2049_run40_eq)))))

def box17503_13_gram2049 : Tree 11 := .close 43 0x312032a921a993a8a298829592859184a9434381849095a8a285a943905282a095a893a8a2859285a94382a095a893a8a285a943954354a143814081903182a093a853a850a8a94384a1a981a38193814381a0818031
private theorem box17503_13_gram2049_checked : box17503_13_gram2049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2047_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2049_run (by decide +kernel)

def box17503_13_gram2047 : Tree 11 := .split 3 0xa25151a884a1 1 8 (140125040652363) box17503_13_gram2048 box17503_13_gram2049
private theorem box17503_13_gram2047_checked : box17503_13_gram2047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2043_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2047_run box17503_13_gram2047_left_eq box17503_13_gram2047_right_eq box17503_13_gram2048_checked box17503_13_gram2049_checked

def box17503_13_gram2043 : Tree 11 := .split 8 0x91a4a98191a451a484a040a1a081a031 8 10 (-64079977208828) box17503_13_gram2044 box17503_13_gram2047
private theorem box17503_13_gram2043_checked : box17503_13_gram2043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2035_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2043_run box17503_13_gram2043_left_eq box17503_13_gram2043_right_eq box17503_13_gram2044_checked box17503_13_gram2047_checked

def box17503_13_gram2035 : Tree 11 := .split 1 0x8031 1 10 (163102426405524) box17503_13_gram2036 box17503_13_gram2043
private theorem box17503_13_gram2035_checked : box17503_13_gram2035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2025_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2035_run box17503_13_gram2035_left_eq box17503_13_gram2035_right_eq box17503_13_gram2036_checked box17503_13_gram2043_checked

def box17503_13_gram2025 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram2026 box17503_13_gram2035
theorem box17503_13_gram2025_checked : box17503_13_gram2025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1987_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2025_run box17503_13_gram2025_left_eq box17503_13_gram2025_right_eq box17503_13_gram2026_checked box17503_13_gram2035_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
