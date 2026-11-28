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
private theorem box17503_13_gram2064_run : box17503_13_gram2050_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2050_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2050_right

private def box17503_13_gram2064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2050_right 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram2064_left : Option (Grid 11) := box17503_13_gram2064_leftRows.map Grid.ofRows
private theorem box17503_13_gram2064_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2050_right 0 0 1 8 (128102879811978) false = box17503_13_gram2064_left := by decide +kernel

private def box17503_13_gram2064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2050_right 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram2064_right : Option (Grid 11) := box17503_13_gram2064_rightRows.map Grid.ofRows
private theorem box17503_13_gram2064_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2050_right 0 0 1 8 (128102879811978) true = box17503_13_gram2064_right := by decide +kernel

private def box17503_13_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2064_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram2065_run0 : Option (Grid 11) := box17503_13_gram2065_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2065_run0_eq : (box17503_13_gram2064_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram2065_run0 := by decide +kernel

private theorem box17503_13_gram2065_run : box17503_13_gram2064_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram2065_run0 :=
  box17503_13_gram2065_run0_eq

private def box17503_13_gram2065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2065_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2065_left : Option (Grid 11) := box17503_13_gram2065_leftRows.map Grid.ofRows
private theorem box17503_13_gram2065_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2065_run0 0 0 1 10 (187858038704699) false = box17503_13_gram2065_left := by decide +kernel

private def box17503_13_gram2065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2065_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2065_right : Option (Grid 11) := box17503_13_gram2065_rightRows.map Grid.ofRows
private theorem box17503_13_gram2065_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2065_run0 0 0 1 10 (187858038704699) true = box17503_13_gram2065_right := by decide +kernel

private def box17503_13_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2065_left.bind (run row17503Orientation.signs 5 0x91a451a454a151a4a081))).map Grid.toRows)
private def box17503_13_gram2066_run0 : Option (Grid 11) := box17503_13_gram2066_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2066_run0_eq : (box17503_13_gram2065_left.bind (run row17503Orientation.signs 5 0x91a451a454a151a4a081)) = box17503_13_gram2066_run0 := by decide +kernel

private theorem box17503_13_gram2066_run : box17503_13_gram2065_left.bind (run row17503Orientation.signs 5 0x91a451a454a151a4a081) = box17503_13_gram2066_run0 :=
  box17503_13_gram2066_run0_eq

private def box17503_13_gram2066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2066_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2066_left : Option (Grid 11) := box17503_13_gram2066_leftRows.map Grid.ofRows
private theorem box17503_13_gram2066_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2066_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram2066_left := by decide +kernel

private def box17503_13_gram2066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2066_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2066_right : Option (Grid 11) := box17503_13_gram2066_rightRows.map Grid.ofRows
private theorem box17503_13_gram2066_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2066_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram2066_right := by decide +kernel

private def box17503_13_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2066_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a06052a25151a850a884a1))).map Grid.toRows)
private def box17503_13_gram2067_run0 : Option (Grid 11) := box17503_13_gram2067_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2067_run0_eq : (box17503_13_gram2066_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a06052a25151a850a884a1)) = box17503_13_gram2067_run0 := by decide +kernel

private def box17503_13_gram2067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2067_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram2067_run8 : Option (Grid 11) := box17503_13_gram2067_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2067_run8_eq : (box17503_13_gram2067_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram2067_run8 := by decide +kernel

private theorem box17503_13_gram2067_run : box17503_13_gram2066_left.bind (run row17503Orientation.signs 9 0xa28582a0a28582a06052a25151a850a884a1) = box17503_13_gram2067_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a06052a25151a850a884a1 box17503_13_gram2067_run0_eq (box17503_13_gram2067_run8_eq)

private def box17503_13_gram2067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2067_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2067_left : Option (Grid 11) := box17503_13_gram2067_leftRows.map Grid.ofRows
private theorem box17503_13_gram2067_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2067_run8 0 0 1 8 (116080718971593) false = box17503_13_gram2067_left := by decide +kernel

private def box17503_13_gram2067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2067_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2067_right : Option (Grid 11) := box17503_13_gram2067_rightRows.map Grid.ofRows
private theorem box17503_13_gram2067_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2067_run8 0 0 1 8 (116080718971593) true = box17503_13_gram2067_right := by decide +kernel

private def box17503_13_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2067_left.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2068_run0 : Option (Grid 11) := box17503_13_gram2068_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2068_run0_eq : (box17503_13_gram2067_left.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a8918484a1a381a0818031)) = box17503_13_gram2068_run0 := by decide +kernel

private def box17503_13_gram2068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2068_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381))).map Grid.toRows)
private def box17503_13_gram2068_run8 : Option (Grid 11) := box17503_13_gram2068_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2068_run8_eq : (box17503_13_gram2068_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381)) = box17503_13_gram2068_run8 := by decide +kernel

private def box17503_13_gram2068_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2068_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a8))).map Grid.toRows)
private def box17503_13_gram2068_run16 : Option (Grid 11) := box17503_13_gram2068_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2068_run16_eq : (box17503_13_gram2068_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a8)) = box17503_13_gram2068_run16 := by decide +kernel

private theorem box17503_13_gram2068_run : box17503_13_gram2067_left.bind (run row17503Orientation.signs 20 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a8918484a1a381a0818031) = box17503_13_gram2068_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a8918484a1a381a0818031 box17503_13_gram2068_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a8a2859285a943954354a1a98193814381 box17503_13_gram2068_run8_eq (box17503_13_gram2068_run16_eq))

def box17503_13_gram2068 : Tree 11 := .close 20 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a8918484a1a381a0818031
private theorem box17503_13_gram2068_checked : box17503_13_gram2068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2067_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2068_run (by decide +kernel)

private def box17503_13_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2067_right.bind (run row17503Orientation.signs 8 0x809490a290524052a042504292a84296a2859285a943954354a193814381408182a042a0648053a891a851a850a886a791a487a184a1a981a381a08140818031))).map Grid.toRows)
private def box17503_13_gram2069_run0 : Option (Grid 11) := box17503_13_gram2069_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2069_run0_eq : (box17503_13_gram2067_right.bind (run row17503Orientation.signs 8 0x809490a290524052a042504292a84296a2859285a943954354a193814381408182a042a0648053a891a851a850a886a791a487a184a1a981a381a08140818031)) = box17503_13_gram2069_run0 := by decide +kernel

private def box17503_13_gram2069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2069_run0.bind (run row17503Orientation.signs 8 0x809490a290524052a042504292a84296a2859285a943954354a193814381408182a042a0648053a891a851a850a886a7))).map Grid.toRows)
private def box17503_13_gram2069_run8 : Option (Grid 11) := box17503_13_gram2069_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2069_run8_eq : (box17503_13_gram2069_run0.bind (run row17503Orientation.signs 8 0x809490a290524052a042504292a84296a2859285a943954354a193814381408182a042a0648053a891a851a850a886a7)) = box17503_13_gram2069_run8 := by decide +kernel

private def box17503_13_gram2069_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2069_run8.bind (run row17503Orientation.signs 8 0x809490a290524052a042504292a84296a2859285a943954354a1938143814081))).map Grid.toRows)
private def box17503_13_gram2069_run16 : Option (Grid 11) := box17503_13_gram2069_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2069_run16_eq : (box17503_13_gram2069_run8.bind (run row17503Orientation.signs 8 0x809490a290524052a042504292a84296a2859285a943954354a1938143814081)) = box17503_13_gram2069_run16 := by decide +kernel

private def box17503_13_gram2069_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2069_run16.bind (run row17503Orientation.signs 8 0x809490a290524052a042504292a84296))).map Grid.toRows)
private def box17503_13_gram2069_run24 : Option (Grid 11) := box17503_13_gram2069_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2069_run24_eq : (box17503_13_gram2069_run16.bind (run row17503Orientation.signs 8 0x809490a290524052a042504292a84296)) = box17503_13_gram2069_run24 := by decide +kernel

private theorem box17503_13_gram2069_run : box17503_13_gram2067_right.bind (run row17503Orientation.signs 32 0x809490a290524052a042504292a84296a2859285a943954354a193814381408182a042a0648053a891a851a850a886a791a487a184a1a981a381a08140818031) = box17503_13_gram2069_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a290524052a042504292a84296a2859285a943954354a193814381408182a042a0648053a891a851a850a886a791a487a184a1a981a381a08140818031 box17503_13_gram2069_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a290524052a042504292a84296a2859285a943954354a193814381408182a042a0648053a891a851a850a886a7 box17503_13_gram2069_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a290524052a042504292a84296a2859285a943954354a1938143814081 box17503_13_gram2069_run16_eq (box17503_13_gram2069_run24_eq)))

def box17503_13_gram2069 : Tree 11 := .close 32 0x809490a290524052a042504292a84296a2859285a943954354a193814381408182a042a0648053a891a851a850a886a791a487a184a1a981a381a08140818031
private theorem box17503_13_gram2069_checked : box17503_13_gram2069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2067_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2069_run (by decide +kernel)

def box17503_13_gram2067 : Tree 11 := .split 9 0xa28582a0a28582a06052a25151a850a884a1 1 8 (116080718971593) box17503_13_gram2068 box17503_13_gram2069
private theorem box17503_13_gram2067_checked : box17503_13_gram2067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2066_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2067_run box17503_13_gram2067_left_eq box17503_13_gram2067_right_eq box17503_13_gram2068_checked box17503_13_gram2069_checked

private def box17503_13_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2066_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a091a4a981a081))).map Grid.toRows)
private def box17503_13_gram2070_run0 : Option (Grid 11) := box17503_13_gram2070_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2070_run0_eq : (box17503_13_gram2066_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a091a4a981a081)) = box17503_13_gram2070_run0 := by decide +kernel

private theorem box17503_13_gram2070_run : box17503_13_gram2066_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a091a4a981a081) = box17503_13_gram2070_run0 :=
  box17503_13_gram2070_run0_eq

private def box17503_13_gram2070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2070_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2070_left : Option (Grid 11) := box17503_13_gram2070_leftRows.map Grid.ofRows
private theorem box17503_13_gram2070_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2070_run0 0 0 1 8 (116080718971593) false = box17503_13_gram2070_left := by decide +kernel

private def box17503_13_gram2070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2070_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2070_right : Option (Grid 11) := box17503_13_gram2070_rightRows.map Grid.ofRows
private theorem box17503_13_gram2070_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2070_run0 0 0 1 8 (116080718971593) true = box17503_13_gram2070_right := by decide +kernel

private def box17503_13_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2070_left.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a981438184a082a053a851a850a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram2071_run0 : Option (Grid 11) := box17503_13_gram2071_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2071_run0_eq : (box17503_13_gram2070_left.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a981438184a082a053a851a850a891849084908384a140a1a3819381a0818031)) = box17503_13_gram2071_run0 := by decide +kernel

private def box17503_13_gram2071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2071_run0.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a981438184a082a053a851a850a89184))).map Grid.toRows)
private def box17503_13_gram2071_run8 : Option (Grid 11) := box17503_13_gram2071_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2071_run8_eq : (box17503_13_gram2071_run0.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a981438184a082a053a851a850a89184)) = box17503_13_gram2071_run8 := by decide +kernel

private def box17503_13_gram2071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2071_run8.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1))).map Grid.toRows)
private def box17503_13_gram2071_run16 : Option (Grid 11) := box17503_13_gram2071_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2071_run16_eq : (box17503_13_gram2071_run8.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1)) = box17503_13_gram2071_run16 := by decide +kernel

private def box17503_13_gram2071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2071_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram2071_run24 : Option (Grid 11) := box17503_13_gram2071_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2071_run24_eq : (box17503_13_gram2071_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram2071_run24 := by decide +kernel

private theorem box17503_13_gram2071_run : box17503_13_gram2070_left.bind (run row17503Orientation.signs 25 0x9052908192a8a28592859184a943954354a1a981438184a082a053a851a850a891849084908384a140a1a3819381a0818031) = box17503_13_gram2071_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9052908192a8a28592859184a943954354a1a981438184a082a053a851a850a891849084908384a140a1a3819381a0818031 box17503_13_gram2071_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9052908192a8a28592859184a943954354a1a981438184a082a053a851a850a89184 box17503_13_gram2071_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9052908192a8a28592859184a943954354a1 box17503_13_gram2071_run16_eq (box17503_13_gram2071_run24_eq)))

def box17503_13_gram2071 : Tree 11 := .close 25 0x9052908192a8a28592859184a943954354a1a981438184a082a053a851a850a891849084908384a140a1a3819381a0818031
private theorem box17503_13_gram2071_checked : box17503_13_gram2071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2070_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2071_run (by decide +kernel)

private def box17503_13_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2070_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a3818031))).map Grid.toRows)
private def box17503_13_gram2072_run0 : Option (Grid 11) := box17503_13_gram2072_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2072_run0_eq : (box17503_13_gram2070_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a3818031)) = box17503_13_gram2072_run0 := by decide +kernel

private def box17503_13_gram2072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2072_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_13_gram2072_run8 : Option (Grid 11) := box17503_13_gram2072_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2072_run8_eq : (box17503_13_gram2072_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_13_gram2072_run8 := by decide +kernel

private def box17503_13_gram2072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2072_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_13_gram2072_run16 : Option (Grid 11) := box17503_13_gram2072_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2072_run16_eq : (box17503_13_gram2072_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_13_gram2072_run16 := by decide +kernel

private theorem box17503_13_gram2072_run : box17503_13_gram2070_right.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a3818031) = box17503_13_gram2072_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a3818031 box17503_13_gram2072_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_13_gram2072_run8_eq (box17503_13_gram2072_run16_eq))

def box17503_13_gram2072 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a3818031
private theorem box17503_13_gram2072_checked : box17503_13_gram2072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2070_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2072_run (by decide +kernel)

def box17503_13_gram2070 : Tree 11 := .split 7 0xa28582a0a28582a091a4a981a081 1 8 (116080718971593) box17503_13_gram2071 box17503_13_gram2072
private theorem box17503_13_gram2070_checked : box17503_13_gram2070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2066_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2070_run box17503_13_gram2070_left_eq box17503_13_gram2070_right_eq box17503_13_gram2071_checked box17503_13_gram2072_checked

def box17503_13_gram2066 : Tree 11 := .split 5 0x91a451a454a151a4a081 8 10 (-64079977208828) box17503_13_gram2067 box17503_13_gram2070
private theorem box17503_13_gram2066_checked : box17503_13_gram2066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2065_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2066_run box17503_13_gram2066_left_eq box17503_13_gram2066_right_eq box17503_13_gram2067_checked box17503_13_gram2070_checked

private def box17503_13_gram2073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2065_right.bind (run row17503Orientation.signs 8 0x321021a0a28591a4a98182a0a28591a487a36052a98182a0a31050a891a450a487a140a1a981a271a041a031))).map Grid.toRows)
private def box17503_13_gram2073_run0 : Option (Grid 11) := box17503_13_gram2073_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2073_run0_eq : (box17503_13_gram2065_right.bind (run row17503Orientation.signs 8 0x321021a0a28591a4a98182a0a28591a487a36052a98182a0a31050a891a450a487a140a1a981a271a041a031)) = box17503_13_gram2073_run0 := by decide +kernel

private def box17503_13_gram2073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2073_run0.bind (run row17503Orientation.signs 8 0x321021a0a28591a4a98182a0a28591a487a36052a98182a0a31050a8))).map Grid.toRows)
private def box17503_13_gram2073_run8 : Option (Grid 11) := box17503_13_gram2073_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2073_run8_eq : (box17503_13_gram2073_run0.bind (run row17503Orientation.signs 8 0x321021a0a28591a4a98182a0a28591a487a36052a98182a0a31050a8)) = box17503_13_gram2073_run8 := by decide +kernel

private def box17503_13_gram2073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2073_run8.bind (run row17503Orientation.signs 6 0x321021a0a28591a4a98182a0))).map Grid.toRows)
private def box17503_13_gram2073_run16 : Option (Grid 11) := box17503_13_gram2073_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2073_run16_eq : (box17503_13_gram2073_run8.bind (run row17503Orientation.signs 6 0x321021a0a28591a4a98182a0)) = box17503_13_gram2073_run16 := by decide +kernel

private theorem box17503_13_gram2073_run : box17503_13_gram2065_right.bind (run row17503Orientation.signs 22 0x321021a0a28591a4a98182a0a28591a487a36052a98182a0a31050a891a450a487a140a1a981a271a041a031) = box17503_13_gram2073_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321021a0a28591a4a98182a0a28591a487a36052a98182a0a31050a891a450a487a140a1a981a271a041a031 box17503_13_gram2073_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a0a28591a4a98182a0a28591a487a36052a98182a0a31050a8 box17503_13_gram2073_run8_eq (box17503_13_gram2073_run16_eq))

private def box17503_13_gram2073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2073_run16 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2073_left : Option (Grid 11) := box17503_13_gram2073_leftRows.map Grid.ofRows
private theorem box17503_13_gram2073_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2073_run16 0 0 8 10 (-64079977208828) false = box17503_13_gram2073_left := by decide +kernel

private def box17503_13_gram2073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2073_run16 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2073_right : Option (Grid 11) := box17503_13_gram2073_rightRows.map Grid.ofRows
private theorem box17503_13_gram2073_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2073_run16 0 0 8 10 (-64079977208828) true = box17503_13_gram2073_right := by decide +kernel

private def box17503_13_gram2074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2073_left.bind (run row17503Orientation.signs 8 0xa0424296a28592a382a364803240429692a3a9436052a98193814381a37142a0648091a850a886a7a28591a4718387a184a1a981))).map Grid.toRows)
private def box17503_13_gram2074_run0 : Option (Grid 11) := box17503_13_gram2074_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2074_run0_eq : (box17503_13_gram2073_left.bind (run row17503Orientation.signs 8 0xa0424296a28592a382a364803240429692a3a9436052a98193814381a37142a0648091a850a886a7a28591a4718387a184a1a981)) = box17503_13_gram2074_run0 := by decide +kernel

private def box17503_13_gram2074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2074_run0.bind (run row17503Orientation.signs 8 0xa0424296a28592a382a364803240429692a3a9436052a98193814381a37142a0648091a8))).map Grid.toRows)
private def box17503_13_gram2074_run8 : Option (Grid 11) := box17503_13_gram2074_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2074_run8_eq : (box17503_13_gram2074_run0.bind (run row17503Orientation.signs 8 0xa0424296a28592a382a364803240429692a3a9436052a98193814381a37142a0648091a8)) = box17503_13_gram2074_run8 := by decide +kernel

private def box17503_13_gram2074_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2074_run8.bind (run row17503Orientation.signs 8 0xa0424296a28592a382a364803240429692a3a943))).map Grid.toRows)
private def box17503_13_gram2074_run16 : Option (Grid 11) := box17503_13_gram2074_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2074_run16_eq : (box17503_13_gram2074_run8.bind (run row17503Orientation.signs 8 0xa0424296a28592a382a364803240429692a3a943)) = box17503_13_gram2074_run16 := by decide +kernel

private def box17503_13_gram2074_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2074_run16.bind (run row17503Orientation.signs 2 0xa0424296))).map Grid.toRows)
private def box17503_13_gram2074_run24 : Option (Grid 11) := box17503_13_gram2074_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2074_run24_eq : (box17503_13_gram2074_run16.bind (run row17503Orientation.signs 2 0xa0424296)) = box17503_13_gram2074_run24 := by decide +kernel

private theorem box17503_13_gram2074_run : box17503_13_gram2073_left.bind (run row17503Orientation.signs 26 0xa0424296a28592a382a364803240429692a3a9436052a98193814381a37142a0648091a850a886a7a28591a4718387a184a1a981) = box17503_13_gram2074_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa0424296a28592a382a364803240429692a3a9436052a98193814381a37142a0648091a850a886a7a28591a4718387a184a1a981 box17503_13_gram2074_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa0424296a28592a382a364803240429692a3a9436052a98193814381a37142a0648091a8 box17503_13_gram2074_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa0424296a28592a382a364803240429692a3a943 box17503_13_gram2074_run16_eq (box17503_13_gram2074_run24_eq)))

def box17503_13_gram2074 : Tree 11 := .close 26 0xa0424296a28592a382a364803240429692a3a9436052a98193814381a37142a0648091a850a886a7a28591a4718387a184a1a981
private theorem box17503_13_gram2074_checked : box17503_13_gram2074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2073_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2074_run (by decide +kernel)

private def box17503_13_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2073_right.bind (run row17503Orientation.signs 3 0x605250a884a1))).map Grid.toRows)
private def box17503_13_gram2075_run0 : Option (Grid 11) := box17503_13_gram2075_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2075_run0_eq : (box17503_13_gram2073_right.bind (run row17503Orientation.signs 3 0x605250a884a1)) = box17503_13_gram2075_run0 := by decide +kernel

private theorem box17503_13_gram2075_run : box17503_13_gram2073_right.bind (run row17503Orientation.signs 3 0x605250a884a1) = box17503_13_gram2075_run0 :=
  box17503_13_gram2075_run0_eq

private def box17503_13_gram2075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2075_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2075_left : Option (Grid 11) := box17503_13_gram2075_leftRows.map Grid.ofRows
private theorem box17503_13_gram2075_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2075_run0 0 0 1 8 (116080718971593) false = box17503_13_gram2075_left := by decide +kernel

private def box17503_13_gram2075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2075_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2075_right : Option (Grid 11) := box17503_13_gram2075_rightRows.map Grid.ofRows
private theorem box17503_13_gram2075_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2075_run0 0 0 1 8 (116080718971593) true = box17503_13_gram2075_right := by decide +kernel

private def box17503_13_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2075_left.bind (run row17503Orientation.signs 8 0x403242a14081843132402130432032a993a84296a28592a3a9439381438182a042a032a06480431086a7918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2076_run0 : Option (Grid 11) := box17503_13_gram2076_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2076_run0_eq : (box17503_13_gram2075_left.bind (run row17503Orientation.signs 8 0x403242a14081843132402130432032a993a84296a28592a3a9439381438182a042a032a06480431086a7918484a140a1a381a0818031)) = box17503_13_gram2076_run0 := by decide +kernel

private def box17503_13_gram2076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2076_run0.bind (run row17503Orientation.signs 8 0x403242a14081843132402130432032a993a84296a28592a3a9439381438182a042a032a06480))).map Grid.toRows)
private def box17503_13_gram2076_run8 : Option (Grid 11) := box17503_13_gram2076_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2076_run8_eq : (box17503_13_gram2076_run0.bind (run row17503Orientation.signs 8 0x403242a14081843132402130432032a993a84296a28592a3a9439381438182a042a032a06480)) = box17503_13_gram2076_run8 := by decide +kernel

private def box17503_13_gram2076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2076_run8.bind (run row17503Orientation.signs 8 0x403242a14081843132402130432032a993a84296a285))).map Grid.toRows)
private def box17503_13_gram2076_run16 : Option (Grid 11) := box17503_13_gram2076_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2076_run16_eq : (box17503_13_gram2076_run8.bind (run row17503Orientation.signs 8 0x403242a14081843132402130432032a993a84296a285)) = box17503_13_gram2076_run16 := by decide +kernel

private def box17503_13_gram2076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2076_run16.bind (run row17503Orientation.signs 3 0x403242a14081))).map Grid.toRows)
private def box17503_13_gram2076_run24 : Option (Grid 11) := box17503_13_gram2076_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2076_run24_eq : (box17503_13_gram2076_run16.bind (run row17503Orientation.signs 3 0x403242a14081)) = box17503_13_gram2076_run24 := by decide +kernel

private theorem box17503_13_gram2076_run : box17503_13_gram2075_left.bind (run row17503Orientation.signs 27 0x403242a14081843132402130432032a993a84296a28592a3a9439381438182a042a032a06480431086a7918484a140a1a381a0818031) = box17503_13_gram2076_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x403242a14081843132402130432032a993a84296a28592a3a9439381438182a042a032a06480431086a7918484a140a1a381a0818031 box17503_13_gram2076_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x403242a14081843132402130432032a993a84296a28592a3a9439381438182a042a032a06480 box17503_13_gram2076_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x403242a14081843132402130432032a993a84296a285 box17503_13_gram2076_run16_eq (box17503_13_gram2076_run24_eq)))

def box17503_13_gram2076 : Tree 11 := .close 27 0x403242a14081843132402130432032a993a84296a28592a3a9439381438182a042a032a06480431086a7918484a140a1a381a0818031
private theorem box17503_13_gram2076_checked : box17503_13_gram2076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2075_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2076_run (by decide +kernel)

private def box17503_13_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2075_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a9434381408182a0648093a886a7a94387a184a1a981a381938143818031))).map Grid.toRows)
private def box17503_13_gram2077_run0 : Option (Grid 11) := box17503_13_gram2077_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2077_run0_eq : (box17503_13_gram2075_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a9434381408182a0648093a886a7a94387a184a1a981a381938143818031)) = box17503_13_gram2077_run0 := by decide +kernel

private def box17503_13_gram2077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2077_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a9434381408182a0648093a886a7))).map Grid.toRows)
private def box17503_13_gram2077_run8 : Option (Grid 11) := box17503_13_gram2077_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2077_run8_eq : (box17503_13_gram2077_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a9434381408182a0648093a886a7)) = box17503_13_gram2077_run8 := by decide +kernel

private def box17503_13_gram2077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2077_run8.bind (run row17503Orientation.signs 5 0x432032a993a84296a285))).map Grid.toRows)
private def box17503_13_gram2077_run16 : Option (Grid 11) := box17503_13_gram2077_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2077_run16_eq : (box17503_13_gram2077_run8.bind (run row17503Orientation.signs 5 0x432032a993a84296a285)) = box17503_13_gram2077_run16 := by decide +kernel

private theorem box17503_13_gram2077_run : box17503_13_gram2075_right.bind (run row17503Orientation.signs 21 0x432032a993a84296a28592a3a9434381408182a0648093a886a7a94387a184a1a981a381938143818031) = box17503_13_gram2077_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x432032a993a84296a28592a3a9434381408182a0648093a886a7a94387a184a1a981a381938143818031 box17503_13_gram2077_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x432032a993a84296a28592a3a9434381408182a0648093a886a7 box17503_13_gram2077_run8_eq (box17503_13_gram2077_run16_eq))

def box17503_13_gram2077 : Tree 11 := .close 21 0x432032a993a84296a28592a3a9434381408182a0648093a886a7a94387a184a1a981a381938143818031
private theorem box17503_13_gram2077_checked : box17503_13_gram2077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2075_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2077_run (by decide +kernel)

def box17503_13_gram2075 : Tree 11 := .split 3 0x605250a884a1 1 8 (116080718971593) box17503_13_gram2076 box17503_13_gram2077
private theorem box17503_13_gram2075_checked : box17503_13_gram2075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2073_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2075_run box17503_13_gram2075_left_eq box17503_13_gram2075_right_eq box17503_13_gram2076_checked box17503_13_gram2077_checked

def box17503_13_gram2073 : Tree 11 := .split 22 0x321021a0a28591a4a98182a0a28591a487a36052a98182a0a31050a891a450a487a140a1a981a271a041a031 8 10 (-64079977208828) box17503_13_gram2074 box17503_13_gram2075
private theorem box17503_13_gram2073_checked : box17503_13_gram2073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2065_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2073_run box17503_13_gram2073_left_eq box17503_13_gram2073_right_eq box17503_13_gram2074_checked box17503_13_gram2075_checked

def box17503_13_gram2065 : Tree 11 := .split 1 0x8031 1 10 (187858038704699) box17503_13_gram2066 box17503_13_gram2073
private theorem box17503_13_gram2065_checked : box17503_13_gram2065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2064_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2065_run box17503_13_gram2065_left_eq box17503_13_gram2065_right_eq box17503_13_gram2066_checked box17503_13_gram2073_checked

private def box17503_13_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2064_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98153a891a487a354a1a981a37191a851a891a451a4718387a143818031))).map Grid.toRows)
private def box17503_13_gram2078_run0 : Option (Grid 11) := box17503_13_gram2078_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2078_run0_eq : (box17503_13_gram2064_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98153a891a487a354a1a981a37191a851a891a451a4718387a143818031)) = box17503_13_gram2078_run0 := by decide +kernel

private def box17503_13_gram2078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2078_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98153a891a487a354a1a981a371))).map Grid.toRows)
private def box17503_13_gram2078_run8 : Option (Grid 11) := box17503_13_gram2078_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2078_run8_eq : (box17503_13_gram2078_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98153a891a487a354a1a981a371)) = box17503_13_gram2078_run8 := by decide +kernel

private def box17503_13_gram2078_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2078_run8.bind (run row17503Orientation.signs 2 0x91a4a981))).map Grid.toRows)
private def box17503_13_gram2078_run16 : Option (Grid 11) := box17503_13_gram2078_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2078_run16_eq : (box17503_13_gram2078_run8.bind (run row17503Orientation.signs 2 0x91a4a981)) = box17503_13_gram2078_run16 := by decide +kernel

private theorem box17503_13_gram2078_run : box17503_13_gram2064_right.bind (run row17503Orientation.signs 18 0x91a4a98191a4a98153a891a487a354a1a981a37191a851a891a451a4718387a143818031) = box17503_13_gram2078_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91a4a98191a4a98153a891a487a354a1a981a37191a851a891a451a4718387a143818031 box17503_13_gram2078_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91a4a98191a4a98153a891a487a354a1a981a371 box17503_13_gram2078_run8_eq (box17503_13_gram2078_run16_eq))

private def box17503_13_gram2078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2078_run16 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2078_left : Option (Grid 11) := box17503_13_gram2078_leftRows.map Grid.ofRows
private theorem box17503_13_gram2078_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2078_run16 0 0 1 10 (187858038704699) false = box17503_13_gram2078_left := by decide +kernel

private def box17503_13_gram2078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2078_run16 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2078_right : Option (Grid 11) := box17503_13_gram2078_rightRows.map Grid.ofRows
private theorem box17503_13_gram2078_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2078_run16 0 0 1 10 (187858038704699) true = box17503_13_gram2078_right := by decide +kernel

private def box17503_13_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2078_left.bind (run row17503Orientation.signs 8 0xa981938191a4504354a1a981438184a053a851a891a484a140a1a981a371a031))).map Grid.toRows)
private def box17503_13_gram2079_run0 : Option (Grid 11) := box17503_13_gram2079_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2079_run0_eq : (box17503_13_gram2078_left.bind (run row17503Orientation.signs 8 0xa981938191a4504354a1a981438184a053a851a891a484a140a1a981a371a031)) = box17503_13_gram2079_run0 := by decide +kernel

private def box17503_13_gram2079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2079_run0.bind (run row17503Orientation.signs 8 0xa981938191a4504354a1a981438184a0))).map Grid.toRows)
private def box17503_13_gram2079_run8 : Option (Grid 11) := box17503_13_gram2079_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2079_run8_eq : (box17503_13_gram2079_run0.bind (run row17503Orientation.signs 8 0xa981938191a4504354a1a981438184a0)) = box17503_13_gram2079_run8 := by decide +kernel

private theorem box17503_13_gram2079_run : box17503_13_gram2078_left.bind (run row17503Orientation.signs 16 0xa981938191a4504354a1a981438184a053a851a891a484a140a1a981a371a031) = box17503_13_gram2079_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa981938191a4504354a1a981438184a053a851a891a484a140a1a981a371a031 box17503_13_gram2079_run0_eq (box17503_13_gram2079_run8_eq)

private def box17503_13_gram2079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2079_run8 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2079_left : Option (Grid 11) := box17503_13_gram2079_leftRows.map Grid.ofRows
private theorem box17503_13_gram2079_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2079_run8 0 0 8 10 (-64079977208828) false = box17503_13_gram2079_left := by decide +kernel

private def box17503_13_gram2079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2079_run8 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2079_right : Option (Grid 11) := box17503_13_gram2079_rightRows.map Grid.ofRows
private theorem box17503_13_gram2079_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2079_run8 0 0 8 10 (-64079977208828) true = box17503_13_gram2079_right := by decide +kernel

private def box17503_13_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2079_left.bind (run row17503Orientation.signs 8 0x84a36194648075a893a853a886a791a487a395a3a943605293814381a37191a850a891a47183a94387a184a140a1a0819031))).map Grid.toRows)
private def box17503_13_gram2080_run0 : Option (Grid 11) := box17503_13_gram2080_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2080_run0_eq : (box17503_13_gram2079_left.bind (run row17503Orientation.signs 8 0x84a36194648075a893a853a886a791a487a395a3a943605293814381a37191a850a891a47183a94387a184a140a1a0819031)) = box17503_13_gram2080_run0 := by decide +kernel

private def box17503_13_gram2080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2080_run0.bind (run row17503Orientation.signs 8 0x84a36194648075a893a853a886a791a487a395a3a943605293814381a37191a850a8))).map Grid.toRows)
private def box17503_13_gram2080_run8 : Option (Grid 11) := box17503_13_gram2080_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2080_run8_eq : (box17503_13_gram2080_run0.bind (run row17503Orientation.signs 8 0x84a36194648075a893a853a886a791a487a395a3a943605293814381a37191a850a8)) = box17503_13_gram2080_run8 := by decide +kernel

private def box17503_13_gram2080_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2080_run8.bind (run row17503Orientation.signs 8 0x84a36194648075a893a853a886a791a487a3))).map Grid.toRows)
private def box17503_13_gram2080_run16 : Option (Grid 11) := box17503_13_gram2080_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2080_run16_eq : (box17503_13_gram2080_run8.bind (run row17503Orientation.signs 8 0x84a36194648075a893a853a886a791a487a3)) = box17503_13_gram2080_run16 := by decide +kernel

private def box17503_13_gram2080_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2080_run16.bind (run row17503Orientation.signs 1 0x84a3))).map Grid.toRows)
private def box17503_13_gram2080_run24 : Option (Grid 11) := box17503_13_gram2080_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2080_run24_eq : (box17503_13_gram2080_run16.bind (run row17503Orientation.signs 1 0x84a3)) = box17503_13_gram2080_run24 := by decide +kernel

private theorem box17503_13_gram2080_run : box17503_13_gram2079_left.bind (run row17503Orientation.signs 25 0x84a36194648075a893a853a886a791a487a395a3a943605293814381a37191a850a891a47183a94387a184a140a1a0819031) = box17503_13_gram2080_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x84a36194648075a893a853a886a791a487a395a3a943605293814381a37191a850a891a47183a94387a184a140a1a0819031 box17503_13_gram2080_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x84a36194648075a893a853a886a791a487a395a3a943605293814381a37191a850a8 box17503_13_gram2080_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x84a36194648075a893a853a886a791a487a3 box17503_13_gram2080_run16_eq (box17503_13_gram2080_run24_eq)))

private def box17503_13_gram2080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2080_run24 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2080_left : Option (Grid 11) := box17503_13_gram2080_leftRows.map Grid.ofRows
private theorem box17503_13_gram2080_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2080_run24 0 0 1 8 (140125040652363) false = box17503_13_gram2080_left := by decide +kernel

private def box17503_13_gram2080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2080_run24 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2080_right : Option (Grid 11) := box17503_13_gram2080_rightRows.map Grid.ofRows
private theorem box17503_13_gram2080_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2080_run24 0 0 1 8 (140125040652363) true = box17503_13_gram2080_right := by decide +kernel

private def box17503_13_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2080_left.bind (run row17503Orientation.signs 8 0x90525042908140819231849091802150324095a8429691a451a454a3a943906260524381908140819271725142516480215093a851a850a891a451a4608454a3a94384a140a197814381a081867180316120))).map Grid.toRows)
private def box17503_13_gram2081_run0 : Option (Grid 11) := box17503_13_gram2081_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2081_run0_eq : (box17503_13_gram2080_left.bind (run row17503Orientation.signs 8 0x90525042908140819231849091802150324095a8429691a451a454a3a943906260524381908140819271725142516480215093a851a850a891a451a4608454a3a94384a140a197814381a081867180316120)) = box17503_13_gram2081_run0 := by decide +kernel

private def box17503_13_gram2081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2081_run0.bind (run row17503Orientation.signs 8 0x90525042908140819231849091802150324095a8429691a451a454a3a943906260524381908140819271725142516480215093a851a850a891a451a4608454a3a943))).map Grid.toRows)
private def box17503_13_gram2081_run8 : Option (Grid 11) := box17503_13_gram2081_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2081_run8_eq : (box17503_13_gram2081_run0.bind (run row17503Orientation.signs 8 0x90525042908140819231849091802150324095a8429691a451a454a3a943906260524381908140819271725142516480215093a851a850a891a451a4608454a3a943)) = box17503_13_gram2081_run8 := by decide +kernel

private def box17503_13_gram2081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2081_run8.bind (run row17503Orientation.signs 8 0x90525042908140819231849091802150324095a8429691a451a454a3a9439062605243819081408192717251425164802150))).map Grid.toRows)
private def box17503_13_gram2081_run16 : Option (Grid 11) := box17503_13_gram2081_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2081_run16_eq : (box17503_13_gram2081_run8.bind (run row17503Orientation.signs 8 0x90525042908140819231849091802150324095a8429691a451a454a3a9439062605243819081408192717251425164802150)) = box17503_13_gram2081_run16 := by decide +kernel

private def box17503_13_gram2081_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2081_run16.bind (run row17503Orientation.signs 8 0x90525042908140819231849091802150324095a8429691a451a454a3a94390626052))).map Grid.toRows)
private def box17503_13_gram2081_run24 : Option (Grid 11) := box17503_13_gram2081_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2081_run24_eq : (box17503_13_gram2081_run16.bind (run row17503Orientation.signs 8 0x90525042908140819231849091802150324095a8429691a451a454a3a94390626052)) = box17503_13_gram2081_run24 := by decide +kernel

private def box17503_13_gram2081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2081_run24.bind (run row17503Orientation.signs 8 0x905250429081408192318490918021503240))).map Grid.toRows)
private def box17503_13_gram2081_run32 : Option (Grid 11) := box17503_13_gram2081_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2081_run32_eq : (box17503_13_gram2081_run24.bind (run row17503Orientation.signs 8 0x905250429081408192318490918021503240)) = box17503_13_gram2081_run32 := by decide +kernel

private def box17503_13_gram2081_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2081_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram2081_run40 : Option (Grid 11) := box17503_13_gram2081_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2081_run40_eq : (box17503_13_gram2081_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram2081_run40 := by decide +kernel

private theorem box17503_13_gram2081_run : box17503_13_gram2080_left.bind (run row17503Orientation.signs 41 0x90525042908140819231849091802150324095a8429691a451a454a3a943906260524381908140819271725142516480215093a851a850a891a451a4608454a3a94384a140a197814381a081867180316120) = box17503_13_gram2081_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x90525042908140819231849091802150324095a8429691a451a454a3a943906260524381908140819271725142516480215093a851a850a891a451a4608454a3a94384a140a197814381a081867180316120 box17503_13_gram2081_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x90525042908140819231849091802150324095a8429691a451a454a3a943906260524381908140819271725142516480215093a851a850a891a451a4608454a3a943 box17503_13_gram2081_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x90525042908140819231849091802150324095a8429691a451a454a3a9439062605243819081408192717251425164802150 box17503_13_gram2081_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x90525042908140819231849091802150324095a8429691a451a454a3a94390626052 box17503_13_gram2081_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905250429081408192318490918021503240 box17503_13_gram2081_run32_eq (box17503_13_gram2081_run40_eq)))))

def box17503_13_gram2081 : Tree 11 := .close 41 0x90525042908140819231849091802150324095a8429691a451a454a3a943906260524381908140819271725142516480215093a851a850a891a451a4608454a3a94384a140a197814381a081867180316120
private theorem box17503_13_gram2081_checked : box17503_13_gram2081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2080_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2081_run (by decide +kernel)

private def box17503_13_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2080_right.bind (run row17503Orientation.signs 8 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a851a850a886a791a451a4608484a37183a94387a184a140a14381a08186718031))).map Grid.toRows)
private def box17503_13_gram2082_run0 : Option (Grid 11) := box17503_13_gram2082_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2082_run0_eq : (box17503_13_gram2080_right.bind (run row17503Orientation.signs 8 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a851a850a886a791a451a4608484a37183a94387a184a140a14381a08186718031)) = box17503_13_gram2082_run0 := by decide +kernel

private def box17503_13_gram2082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2082_run0.bind (run row17503Orientation.signs 8 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a851a850a886a791a451a4608484a37183))).map Grid.toRows)
private def box17503_13_gram2082_run8 : Option (Grid 11) := box17503_13_gram2082_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2082_run8_eq : (box17503_13_gram2082_run0.bind (run row17503Orientation.signs 8 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a851a850a886a791a451a4608484a37183)) = box17503_13_gram2082_run8 := by decide +kernel

private def box17503_13_gram2082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2082_run8.bind (run row17503Orientation.signs 8 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a8))).map Grid.toRows)
private def box17503_13_gram2082_run16 : Option (Grid 11) := box17503_13_gram2082_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2082_run16_eq : (box17503_13_gram2082_run8.bind (run row17503Orientation.signs 8 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a8)) = box17503_13_gram2082_run16 := by decide +kernel

private def box17503_13_gram2082_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2082_run16.bind (run row17503Orientation.signs 8 0x542050a8a09842964096609454a3a94390626052438190816571a371))).map Grid.toRows)
private def box17503_13_gram2082_run24 : Option (Grid 11) := box17503_13_gram2082_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2082_run24_eq : (box17503_13_gram2082_run16.bind (run row17503Orientation.signs 8 0x542050a8a09842964096609454a3a94390626052438190816571a371)) = box17503_13_gram2082_run24 := by decide +kernel

private def box17503_13_gram2082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2082_run24.bind (run row17503Orientation.signs 6 0x542050a8a098429640966094))).map Grid.toRows)
private def box17503_13_gram2082_run32 : Option (Grid 11) := box17503_13_gram2082_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2082_run32_eq : (box17503_13_gram2082_run24.bind (run row17503Orientation.signs 6 0x542050a8a098429640966094)) = box17503_13_gram2082_run32 := by decide +kernel

private theorem box17503_13_gram2082_run : box17503_13_gram2080_right.bind (run row17503Orientation.signs 38 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a851a850a886a791a451a4608484a37183a94387a184a140a14381a08186718031) = box17503_13_gram2082_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a851a850a886a791a451a4608484a37183a94387a184a140a14381a08186718031 box17503_13_gram2082_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a851a850a886a791a451a4608484a37183 box17503_13_gram2082_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a8 box17503_13_gram2082_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x542050a8a09842964096609454a3a94390626052438190816571a371 box17503_13_gram2082_run24_eq (box17503_13_gram2082_run32_eq))))

def box17503_13_gram2082 : Tree 11 := .close 38 0x542050a8a09842964096609454a3a94390626052438190816571a371927172516480215097a875a893a891a851a850a886a791a451a4608484a37183a94387a184a140a14381a08186718031
private theorem box17503_13_gram2082_checked : box17503_13_gram2082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2080_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2082_run (by decide +kernel)

def box17503_13_gram2080 : Tree 11 := .split 25 0x84a36194648075a893a853a886a791a487a395a3a943605293814381a37191a850a891a47183a94387a184a140a1a0819031 1 8 (140125040652363) box17503_13_gram2081 box17503_13_gram2082
private theorem box17503_13_gram2080_checked : box17503_13_gram2080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2079_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2080_run box17503_13_gram2080_left_eq box17503_13_gram2080_right_eq box17503_13_gram2081_checked box17503_13_gram2082_checked

private def box17503_13_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2079_right.bind (run row17503Orientation.signs 5 0x93a853a887a3a9439031))).map Grid.toRows)
private def box17503_13_gram2083_run0 : Option (Grid 11) := box17503_13_gram2083_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2083_run0_eq : (box17503_13_gram2079_right.bind (run row17503Orientation.signs 5 0x93a853a887a3a9439031)) = box17503_13_gram2083_run0 := by decide +kernel

private theorem box17503_13_gram2083_run : box17503_13_gram2079_right.bind (run row17503Orientation.signs 5 0x93a853a887a3a9439031) = box17503_13_gram2083_run0 :=
  box17503_13_gram2083_run0_eq

private def box17503_13_gram2083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2083_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2083_left : Option (Grid 11) := box17503_13_gram2083_leftRows.map Grid.ofRows
private theorem box17503_13_gram2083_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2083_run0 0 0 1 8 (140125040652363) false = box17503_13_gram2083_left := by decide +kernel

private def box17503_13_gram2083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2083_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2083_right : Option (Grid 11) := box17503_13_gram2083_rightRows.map Grid.ofRows
private theorem box17503_13_gram2083_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2083_run0 0 0 1 8 (140125040652363) true = box17503_13_gram2083_right := by decide +kernel

private def box17503_13_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2083_left.bind (run row17503Orientation.signs 8 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a095a891a4a9434381a251215093a851a890a850a895a3a94384a14381a0818031))).map Grid.toRows)
private def box17503_13_gram2084_run0 : Option (Grid 11) := box17503_13_gram2084_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2084_run0_eq : (box17503_13_gram2083_left.bind (run row17503Orientation.signs 8 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a095a891a4a9434381a251215093a851a890a850a895a3a94384a14381a0818031)) = box17503_13_gram2084_run0 := by decide +kernel

private def box17503_13_gram2084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2084_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a095a891a4a9434381a251215093a851a8))).map Grid.toRows)
private def box17503_13_gram2084_run8 : Option (Grid 11) := box17503_13_gram2084_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2084_run8_eq : (box17503_13_gram2084_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a095a891a4a9434381a251215093a851a8)) = box17503_13_gram2084_run8 := by decide +kernel

private def box17503_13_gram2084_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2084_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a0))).map Grid.toRows)
private def box17503_13_gram2084_run16 : Option (Grid 11) := box17503_13_gram2084_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2084_run16_eq : (box17503_13_gram2084_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a0)) = box17503_13_gram2084_run16 := by decide +kernel

private def box17503_13_gram2084_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2084_run16.bind (run row17503Orientation.signs 8 0x809490a2a092905290814081a9419180))).map Grid.toRows)
private def box17503_13_gram2084_run24 : Option (Grid 11) := box17503_13_gram2084_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2084_run24_eq : (box17503_13_gram2084_run16.bind (run row17503Orientation.signs 8 0x809490a2a092905290814081a9419180)) = box17503_13_gram2084_run24 := by decide +kernel

private theorem box17503_13_gram2084_run : box17503_13_gram2083_left.bind (run row17503Orientation.signs 32 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a095a891a4a9434381a251215093a851a890a850a895a3a94384a14381a0818031) = box17503_13_gram2084_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a095a891a4a9434381a251215093a851a890a850a895a3a94384a14381a0818031 box17503_13_gram2084_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a095a891a4a9434381a251215093a851a8 box17503_13_gram2084_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a0 box17503_13_gram2084_run16_eq (box17503_13_gram2084_run24_eq)))

def box17503_13_gram2084 : Tree 11 := .close 32 0x809490a2a092905290814081a9419180a28592859052908182a0a285928582a095a891a4a9434381a251215093a851a890a850a895a3a94384a14381a0818031
private theorem box17503_13_gram2084_checked : box17503_13_gram2084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2083_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2084_run (by decide +kernel)

private def box17503_13_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2083_right.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a943605297814381a371215093a851a850a87183a94387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram2085_run0 : Option (Grid 11) := box17503_13_gram2085_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2085_run0_eq : (box17503_13_gram2083_right.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a943605297814381a371215093a851a850a87183a94387a184a140a1a3814381a0818031)) = box17503_13_gram2085_run0 := by decide +kernel

private def box17503_13_gram2085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2085_run0.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a943605297814381a371215093a851a850a87183))).map Grid.toRows)
private def box17503_13_gram2085_run8 : Option (Grid 11) := box17503_13_gram2085_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2085_run8_eq : (box17503_13_gram2085_run0.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a943605297814381a371215093a851a850a87183)) = box17503_13_gram2085_run8 := by decide +kernel

private def box17503_13_gram2085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2085_run8.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a9436052))).map Grid.toRows)
private def box17503_13_gram2085_run16 : Option (Grid 11) := box17503_13_gram2085_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2085_run16_eq : (box17503_13_gram2085_run8.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a9436052)) = box17503_13_gram2085_run16 := by decide +kernel

private def box17503_13_gram2085_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2085_run16.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a8))).map Grid.toRows)
private def box17503_13_gram2085_run24 : Option (Grid 11) := box17503_13_gram2085_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2085_run24_eq : (box17503_13_gram2085_run16.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a8)) = box17503_13_gram2085_run24 := by decide +kernel

private def box17503_13_gram2085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2085_run24.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3))).map Grid.toRows)
private def box17503_13_gram2085_run32 : Option (Grid 11) := box17503_13_gram2085_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2085_run32_eq : (box17503_13_gram2085_run24.bind (run row17503Orientation.signs 8 0x84212180824042302130842042968295329592a3)) = box17503_13_gram2085_run32 := by decide +kernel

private def box17503_13_gram2085_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2085_run32.bind (run row17503Orientation.signs 2 0x84212180))).map Grid.toRows)
private def box17503_13_gram2085_run40 : Option (Grid 11) := box17503_13_gram2085_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2085_run40_eq : (box17503_13_gram2085_run32.bind (run row17503Orientation.signs 2 0x84212180)) = box17503_13_gram2085_run40 := by decide +kernel

private theorem box17503_13_gram2085_run : box17503_13_gram2083_right.bind (run row17503Orientation.signs 42 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a943605297814381a371215093a851a850a87183a94387a184a140a1a3814381a0818031) = box17503_13_gram2085_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a943605297814381a371215093a851a850a87183a94387a184a140a1a3814381a0818031 box17503_13_gram2085_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a943605297814381a371215093a851a850a87183 box17503_13_gram2085_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a9436052 box17503_13_gram2085_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a8 box17503_13_gram2085_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x84212180824042302130842042968295329592a3 box17503_13_gram2085_run32_eq (box17503_13_gram2085_run40_eq)))))

def box17503_13_gram2085 : Tree 11 := .close 42 0x84212180824042302130842042968295329592a3a251425164802150321095a893a853a886a7a69751a487a395a354a3a943605297814381a371215093a851a850a87183a94387a184a140a1a3814381a0818031
private theorem box17503_13_gram2085_checked : box17503_13_gram2085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2083_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2085_run (by decide +kernel)

def box17503_13_gram2083 : Tree 11 := .split 5 0x93a853a887a3a9439031 1 8 (140125040652363) box17503_13_gram2084 box17503_13_gram2085
private theorem box17503_13_gram2083_checked : box17503_13_gram2083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2079_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2083_run box17503_13_gram2083_left_eq box17503_13_gram2083_right_eq box17503_13_gram2084_checked box17503_13_gram2085_checked

def box17503_13_gram2079 : Tree 11 := .split 16 0xa981938191a4504354a1a981438184a053a851a891a484a140a1a981a371a031 8 10 (-64079977208828) box17503_13_gram2080 box17503_13_gram2083
private theorem box17503_13_gram2079_checked : box17503_13_gram2079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2078_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2079_run box17503_13_gram2079_left_eq box17503_13_gram2079_right_eq box17503_13_gram2080_checked box17503_13_gram2083_checked

private def box17503_13_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2078_right.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a791a451a487a384a354a37183a94387a184a140a1a9819381a081a371a271a031))).map Grid.toRows)
private def box17503_13_gram2086_run0 : Option (Grid 11) := box17503_13_gram2086_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2086_run0_eq : (box17503_13_gram2078_right.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a791a451a487a384a354a37183a94387a184a140a1a9819381a081a371a271a031)) = box17503_13_gram2086_run0 := by decide +kernel

private def box17503_13_gram2086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2086_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a791a451a487a384a354a37183a94387a1))).map Grid.toRows)
private def box17503_13_gram2086_run8 : Option (Grid 11) := box17503_13_gram2086_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2086_run8_eq : (box17503_13_gram2086_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a791a451a487a384a354a37183a94387a1)) = box17503_13_gram2086_run8 := by decide +kernel

private def box17503_13_gram2086_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2086_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a7))).map Grid.toRows)
private def box17503_13_gram2086_run16 : Option (Grid 11) := box17503_13_gram2086_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2086_run16_eq : (box17503_13_gram2086_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a7)) = box17503_13_gram2086_run16 := by decide +kernel

private def box17503_13_gram2086_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2086_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371))).map Grid.toRows)
private def box17503_13_gram2086_run24 : Option (Grid 11) := box17503_13_gram2086_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2086_run24_eq : (box17503_13_gram2086_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371)) = box17503_13_gram2086_run24 := by decide +kernel

private def box17503_13_gram2086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2086_run24.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a8))).map Grid.toRows)
private def box17503_13_gram2086_run32 : Option (Grid 11) := box17503_13_gram2086_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2086_run32_eq : (box17503_13_gram2086_run24.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a8)) = box17503_13_gram2086_run32 := by decide +kernel

private def box17503_13_gram2086_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2086_run32.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a253))).map Grid.toRows)
private def box17503_13_gram2086_run40 : Option (Grid 11) := box17503_13_gram2086_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2086_run40_eq : (box17503_13_gram2086_run32.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a342a3a2934293a253)) = box17503_13_gram2086_run40 := by decide +kernel

private def box17503_13_gram2086_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2086_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram2086_run48 : Option (Grid 11) := box17503_13_gram2086_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2086_run48_eq : (box17503_13_gram2086_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram2086_run48 := by decide +kernel

private theorem box17503_13_gram2086_run : box17503_13_gram2078_right.bind (run row17503Orientation.signs 49 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a791a451a487a384a354a37183a94387a184a140a1a9819381a081a371a271a031) = box17503_13_gram2086_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a791a451a487a384a354a37183a94387a184a140a1a9819381a081a371a271a031 box17503_13_gram2086_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a791a451a487a384a354a37183a94387a1 box17503_13_gram2086_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a7 box17503_13_gram2086_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371 box17503_13_gram2086_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a8 box17503_13_gram2086_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a9a28521a482a342a3a2934293a253 box17503_13_gram2086_run40_eq (box17503_13_gram2086_run48_eq))))))

def box17503_13_gram2086 : Tree 11 := .close 49 0x321032a9a28521a482a342a3a2934293a2539253a943924342a0324095a893a853a84296a285928595a3a94393814381a371425184a082a0648053a891a851a886a791a451a487a384a354a37183a94387a184a140a1a9819381a081a371a271a031
private theorem box17503_13_gram2086_checked : box17503_13_gram2086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2078_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2086_run (by decide +kernel)

def box17503_13_gram2078 : Tree 11 := .split 18 0x91a4a98191a4a98153a891a487a354a1a981a37191a851a891a451a4718387a143818031 1 10 (187858038704699) box17503_13_gram2079 box17503_13_gram2086
private theorem box17503_13_gram2078_checked : box17503_13_gram2078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2064_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2078_run box17503_13_gram2078_left_eq box17503_13_gram2078_right_eq box17503_13_gram2079_checked box17503_13_gram2086_checked

def box17503_13_gram2064 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram2065 box17503_13_gram2078
theorem box17503_13_gram2064_checked : box17503_13_gram2064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2050_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2064_run box17503_13_gram2064_left_eq box17503_13_gram2064_right_eq box17503_13_gram2065_checked box17503_13_gram2078_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
