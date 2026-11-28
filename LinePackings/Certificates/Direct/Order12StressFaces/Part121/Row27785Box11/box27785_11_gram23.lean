module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

/-! # Gram checks for row 27785 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram22_left.bind (run row27785Orientation.signs 2 0xb384b083))).map Grid.toRows)
private def box27785_11_gram23_run0 : Option (Grid 12) := box27785_11_gram23_run0Rows.map Grid.ofRows
private theorem box27785_11_gram23_run0_eq : (box27785_11_gram22_left.bind (run row27785Orientation.signs 2 0xb384b083)) = box27785_11_gram23_run0 := by decide +kernel

private theorem box27785_11_gram23_run : box27785_11_gram22_left.bind (run row27785Orientation.signs 2 0xb384b083) = box27785_11_gram23_run0 :=
  box27785_11_gram23_run0_eq

private def box27785_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram23_run0 0 0 3 4 (106326709706992) false).map Grid.toRows)
private def box27785_11_gram23_left : Option (Grid 12) := box27785_11_gram23_leftRows.map Grid.ofRows
private theorem box27785_11_gram23_left_eq : splitChild? row27785Orientation.signs box27785_11_gram23_run0 0 0 3 4 (106326709706992) false = box27785_11_gram23_left := by decide +kernel

private def box27785_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram23_run0 0 0 3 4 (106326709706992) true).map Grid.toRows)
private def box27785_11_gram23_right : Option (Grid 12) := box27785_11_gram23_rightRows.map Grid.ofRows
private theorem box27785_11_gram23_right_eq : splitChild? row27785Orientation.signs box27785_11_gram23_run0 0 0 3 4 (106326709706992) true = box27785_11_gram23_right := by decide +kernel

private def box27785_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram23_left.bind (run row27785Orientation.signs 5 0xa1939143b04354314031))).map Grid.toRows)
private def box27785_11_gram24_run0 : Option (Grid 12) := box27785_11_gram24_run0Rows.map Grid.ofRows
private theorem box27785_11_gram24_run0_eq : (box27785_11_gram23_left.bind (run row27785Orientation.signs 5 0xa1939143b04354314031)) = box27785_11_gram24_run0 := by decide +kernel

private theorem box27785_11_gram24_run : box27785_11_gram23_left.bind (run row27785Orientation.signs 5 0xa1939143b04354314031) = box27785_11_gram24_run0 :=
  box27785_11_gram24_run0_eq

private def box27785_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram24_run0 0 0 4 8 (-98284318718630) false).map Grid.toRows)
private def box27785_11_gram24_left : Option (Grid 12) := box27785_11_gram24_leftRows.map Grid.ofRows
private theorem box27785_11_gram24_left_eq : splitChild? row27785Orientation.signs box27785_11_gram24_run0 0 0 4 8 (-98284318718630) false = box27785_11_gram24_left := by decide +kernel

private def box27785_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram24_run0 0 0 4 8 (-98284318718630) true).map Grid.toRows)
private def box27785_11_gram24_right : Option (Grid 12) := box27785_11_gram24_rightRows.map Grid.ofRows
private theorem box27785_11_gram24_right_eq : splitChild? row27785Orientation.signs box27785_11_gram24_run0 0 0 4 8 (-98284318718630) true = box27785_11_gram24_right := by decide +kernel

private def box27785_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram24_left.bind (run row27785Orientation.signs 23 0xa3b861b7b7a864b7607270a4ba74a043b490a3b8b7a8ba84ba74b083a041b490a784b384b184a184b08480436481))).map Grid.toRows)
private def box27785_11_gram25_run0 : Option (Grid 12) := box27785_11_gram25_run0Rows.map Grid.ofRows
private theorem box27785_11_gram25_run0_eq : (box27785_11_gram24_left.bind (run row27785Orientation.signs 23 0xa3b861b7b7a864b7607270a4ba74a043b490a3b8b7a8ba84ba74b083a041b490a784b384b184a184b08480436481)) = box27785_11_gram25_run0 := by decide +kernel

private theorem box27785_11_gram25_run : box27785_11_gram24_left.bind (run row27785Orientation.signs 23 0xa3b861b7b7a864b7607270a4ba74a043b490a3b8b7a8ba84ba74b083a041b490a784b384b184a184b08480436481) = box27785_11_gram25_run0 :=
  box27785_11_gram25_run0_eq

private def box27785_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram25_run0 0 0 3 4 (96784157099689) false).map Grid.toRows)
private def box27785_11_gram25_left : Option (Grid 12) := box27785_11_gram25_leftRows.map Grid.ofRows
private theorem box27785_11_gram25_left_eq : splitChild? row27785Orientation.signs box27785_11_gram25_run0 0 0 3 4 (96784157099689) false = box27785_11_gram25_left := by decide +kernel

private def box27785_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram25_run0 0 0 3 4 (96784157099689) true).map Grid.toRows)
private def box27785_11_gram25_right : Option (Grid 12) := box27785_11_gram25_rightRows.map Grid.ofRows
private theorem box27785_11_gram25_right_eq : splitChild? row27785Orientation.signs box27785_11_gram25_run0 0 0 3 4 (96784157099689) true = box27785_11_gram25_right := by decide +kernel

private def box27785_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram25_left.bind (run row27785Orientation.signs 15 0x706276b16175762060b475a471a470a454a3b1939143b043a04354314031))).map Grid.toRows)
private def box27785_11_gram26_run0 : Option (Grid 12) := box27785_11_gram26_run0Rows.map Grid.ofRows
private theorem box27785_11_gram26_run0_eq : (box27785_11_gram25_left.bind (run row27785Orientation.signs 15 0x706276b16175762060b475a471a470a454a3b1939143b043a04354314031)) = box27785_11_gram26_run0 := by decide +kernel

private theorem box27785_11_gram26_run : box27785_11_gram25_left.bind (run row27785Orientation.signs 15 0x706276b16175762060b475a471a470a454a3b1939143b043a04354314031) = box27785_11_gram26_run0 :=
  box27785_11_gram26_run0_eq

def box27785_11_gram26 : Tree 12 := .close 15 0x706276b16175762060b475a471a470a454a3b1939143b043a04354314031
private theorem box27785_11_gram26_checked : box27785_11_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram26_run (by decide +kernel)

private def box27785_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram25_right.bind (run row27785Orientation.signs 32 0x7652753276b132a0a3b8b7a852b66175ba7475a352a3b193a273b5415341b490b27032707620a3b8b7a873b460b475a471a470a4b3847384b084ba7454a3b193b483a1439143b043a043904380434031))).map Grid.toRows)
private def box27785_11_gram27_run0 : Option (Grid 12) := box27785_11_gram27_run0Rows.map Grid.ofRows
private theorem box27785_11_gram27_run0_eq : (box27785_11_gram25_right.bind (run row27785Orientation.signs 32 0x7652753276b132a0a3b8b7a852b66175ba7475a352a3b193a273b5415341b490b27032707620a3b8b7a873b460b475a471a470a4b3847384b084ba7454a3b193b483a1439143b043a043904380434031)) = box27785_11_gram27_run0 := by decide +kernel

private def box27785_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram27_run0.bind (run row27785Orientation.signs 8 0x7652753276b132a0a3b8b7a852b66175))).map Grid.toRows)
private def box27785_11_gram27_run32 : Option (Grid 12) := box27785_11_gram27_run32Rows.map Grid.ofRows
private theorem box27785_11_gram27_run32_eq : (box27785_11_gram27_run0.bind (run row27785Orientation.signs 8 0x7652753276b132a0a3b8b7a852b66175)) = box27785_11_gram27_run32 := by decide +kernel

private theorem box27785_11_gram27_run : box27785_11_gram25_right.bind (run row27785Orientation.signs 40 0x7652753276b132a0a3b8b7a852b66175ba7475a352a3b193a273b5415341b490b27032707620a3b8b7a873b460b475a471a470a4b3847384b084ba7454a3b193b483a1439143b043a043904380434031) = box27785_11_gram27_run32 :=
  run_from_eq row27785Orientation.signs 32 8 0x7652753276b132a0a3b8b7a852b66175ba7475a352a3b193a273b5415341b490b27032707620a3b8b7a873b460b475a471a470a4b3847384b084ba7454a3b193b483a1439143b043a043904380434031 box27785_11_gram27_run0_eq (box27785_11_gram27_run32_eq)

def box27785_11_gram27 : Tree 12 := .close 40 0x7652753276b132a0a3b8b7a852b66175ba7475a352a3b193a273b5415341b490b27032707620a3b8b7a873b460b475a471a470a4b3847384b084ba7454a3b193b483a1439143b043a043904380434031
private theorem box27785_11_gram27_checked : box27785_11_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram27_run (by decide +kernel)

def box27785_11_gram25 : Tree 12 := .split 23 0xa3b861b7b7a864b7607270a4ba74a043b490a3b8b7a8ba84ba74b083a041b490a784b384b184a184b08480436481 3 4 (96784157099689) box27785_11_gram26 box27785_11_gram27
private theorem box27785_11_gram25_checked : box27785_11_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram25_run box27785_11_gram25_left_eq box27785_11_gram25_right_eq box27785_11_gram26_checked box27785_11_gram27_checked

private def box27785_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram24_right.bind (run row27785Orientation.signs 4 0xa041b490a784a184))).map Grid.toRows)
private def box27785_11_gram28_run0 : Option (Grid 12) := box27785_11_gram28_run0Rows.map Grid.ofRows
private theorem box27785_11_gram28_run0_eq : (box27785_11_gram24_right.bind (run row27785Orientation.signs 4 0xa041b490a784a184)) = box27785_11_gram28_run0 := by decide +kernel

private theorem box27785_11_gram28_run : box27785_11_gram24_right.bind (run row27785Orientation.signs 4 0xa041b490a784a184) = box27785_11_gram28_run0 :=
  box27785_11_gram28_run0_eq

private def box27785_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram28_run0 0 0 3 4 (96784157099689) false).map Grid.toRows)
private def box27785_11_gram28_left : Option (Grid 12) := box27785_11_gram28_leftRows.map Grid.ofRows
private theorem box27785_11_gram28_left_eq : splitChild? row27785Orientation.signs box27785_11_gram28_run0 0 0 3 4 (96784157099689) false = box27785_11_gram28_left := by decide +kernel

private def box27785_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram28_run0 0 0 3 4 (96784157099689) true).map Grid.toRows)
private def box27785_11_gram28_right : Option (Grid 12) := box27785_11_gram28_rightRows.map Grid.ofRows
private theorem box27785_11_gram28_right_eq : splitChild? row27785Orientation.signs box27785_11_gram28_run0 0 0 3 4 (96784157099689) true = box27785_11_gram28_right := by decide +kernel

private def box27785_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram28_left.bind (run row27785Orientation.signs 32 0x86b18671762161b721b6b17661757532762152b66175b593527376b2b27195415341218082703270b7a875a470a4ba847384a08454a380438031b490ba4061a573a471a4a384a184b084b19391438143b043a0439043804354314031))).map Grid.toRows)
private def box27785_11_gram29_run0 : Option (Grid 12) := box27785_11_gram29_run0Rows.map Grid.ofRows
private theorem box27785_11_gram29_run0_eq : (box27785_11_gram28_left.bind (run row27785Orientation.signs 32 0x86b18671762161b721b6b17661757532762152b66175b593527376b2b27195415341218082703270b7a875a470a4ba847384a08454a380438031b490ba4061a573a471a4a384a184b084b19391438143b043a0439043804354314031)) = box27785_11_gram29_run0 := by decide +kernel

private def box27785_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram29_run0.bind (run row27785Orientation.signs 14 0x86b18671762161b721b6b17661757532762152b66175b593527376b2))).map Grid.toRows)
private def box27785_11_gram29_run32 : Option (Grid 12) := box27785_11_gram29_run32Rows.map Grid.ofRows
private theorem box27785_11_gram29_run32_eq : (box27785_11_gram29_run0.bind (run row27785Orientation.signs 14 0x86b18671762161b721b6b17661757532762152b66175b593527376b2)) = box27785_11_gram29_run32 := by decide +kernel

private theorem box27785_11_gram29_run : box27785_11_gram28_left.bind (run row27785Orientation.signs 46 0x86b18671762161b721b6b17661757532762152b66175b593527376b2b27195415341218082703270b7a875a470a4ba847384a08454a380438031b490ba4061a573a471a4a384a184b084b19391438143b043a0439043804354314031) = box27785_11_gram29_run32 :=
  run_from_eq row27785Orientation.signs 32 14 0x86b18671762161b721b6b17661757532762152b66175b593527376b2b27195415341218082703270b7a875a470a4ba847384a08454a380438031b490ba4061a573a471a4a384a184b084b19391438143b043a0439043804354314031 box27785_11_gram29_run0_eq (box27785_11_gram29_run32_eq)

def box27785_11_gram29 : Tree 12 := .close 46 0x86b18671762161b721b6b17661757532762152b66175b593527376b2b27195415341218082703270b7a875a470a4ba847384a08454a380438031b490ba4061a573a471a4a384a184b084b19391438143b043a0439043804354314031
private theorem box27785_11_gram29_checked : box27785_11_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram29_run (by decide +kernel)

private def box27785_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram28_right.bind (run row27785Orientation.signs 32 0x706276b16175762061a560b4a64064b77620b7a860b46072ba4064b775a471a470a454a3a143a043a3b8b7a8ba84b193b490ba40b384b0849143b043a043904380434031))).map Grid.toRows)
private def box27785_11_gram30_run0 : Option (Grid 12) := box27785_11_gram30_run0Rows.map Grid.ofRows
private theorem box27785_11_gram30_run0_eq : (box27785_11_gram28_right.bind (run row27785Orientation.signs 32 0x706276b16175762061a560b4a64064b77620b7a860b46072ba4064b775a471a470a454a3a143a043a3b8b7a8ba84b193b490ba40b384b0849143b043a043904380434031)) = box27785_11_gram30_run0 := by decide +kernel

private def box27785_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram30_run0.bind (run row27785Orientation.signs 2 0x706276b1))).map Grid.toRows)
private def box27785_11_gram30_run32 : Option (Grid 12) := box27785_11_gram30_run32Rows.map Grid.ofRows
private theorem box27785_11_gram30_run32_eq : (box27785_11_gram30_run0.bind (run row27785Orientation.signs 2 0x706276b1)) = box27785_11_gram30_run32 := by decide +kernel

private theorem box27785_11_gram30_run : box27785_11_gram28_right.bind (run row27785Orientation.signs 34 0x706276b16175762061a560b4a64064b77620b7a860b46072ba4064b775a471a470a454a3a143a043a3b8b7a8ba84b193b490ba40b384b0849143b043a043904380434031) = box27785_11_gram30_run32 :=
  run_from_eq row27785Orientation.signs 32 2 0x706276b16175762061a560b4a64064b77620b7a860b46072ba4064b775a471a470a454a3a143a043a3b8b7a8ba84b193b490ba40b384b0849143b043a043904380434031 box27785_11_gram30_run0_eq (box27785_11_gram30_run32_eq)

def box27785_11_gram30 : Tree 12 := .close 34 0x706276b16175762061a560b4a64064b77620b7a860b46072ba4064b775a471a470a454a3a143a043a3b8b7a8ba84b193b490ba40b384b0849143b043a043904380434031
private theorem box27785_11_gram30_checked : box27785_11_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram30_run (by decide +kernel)

def box27785_11_gram28 : Tree 12 := .split 4 0xa041b490a784a184 3 4 (96784157099689) box27785_11_gram29 box27785_11_gram30
private theorem box27785_11_gram28_checked : box27785_11_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram28_run box27785_11_gram28_left_eq box27785_11_gram28_right_eq box27785_11_gram29_checked box27785_11_gram30_checked

def box27785_11_gram24 : Tree 12 := .split 5 0xa1939143b04354314031 4 8 (-98284318718630) box27785_11_gram25 box27785_11_gram28
private theorem box27785_11_gram24_checked : box27785_11_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram24_run box27785_11_gram24_left_eq box27785_11_gram24_right_eq box27785_11_gram25_checked box27785_11_gram28_checked

private def box27785_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram23_right.bind (run row27785Orientation.signs 13 0xa193a3b8ba84ba73b490b3847384b0849143b043904380434031))).map Grid.toRows)
private def box27785_11_gram31_run0 : Option (Grid 12) := box27785_11_gram31_run0Rows.map Grid.ofRows
private theorem box27785_11_gram31_run0_eq : (box27785_11_gram23_right.bind (run row27785Orientation.signs 13 0xa193a3b8ba84ba73b490b3847384b0849143b043904380434031)) = box27785_11_gram31_run0 := by decide +kernel

private theorem box27785_11_gram31_run : box27785_11_gram23_right.bind (run row27785Orientation.signs 13 0xa193a3b8ba84ba73b490b3847384b0849143b043904380434031) = box27785_11_gram31_run0 :=
  box27785_11_gram31_run0_eq

private def box27785_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram31_run0 0 0 4 8 (-98284318718630) false).map Grid.toRows)
private def box27785_11_gram31_left : Option (Grid 12) := box27785_11_gram31_leftRows.map Grid.ofRows
private theorem box27785_11_gram31_left_eq : splitChild? row27785Orientation.signs box27785_11_gram31_run0 0 0 4 8 (-98284318718630) false = box27785_11_gram31_left := by decide +kernel

private def box27785_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram31_run0 0 0 4 8 (-98284318718630) true).map Grid.toRows)
private def box27785_11_gram31_right : Option (Grid 12) := box27785_11_gram31_rightRows.map Grid.ofRows
private theorem box27785_11_gram31_right_eq : splitChild? row27785Orientation.signs box27785_11_gram31_run0 0 0 4 8 (-98284318718630) true = box27785_11_gram31_right := by decide +kernel

private def box27785_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram31_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_11_gram32_run0 : Option (Grid 12) := box27785_11_gram32_run0Rows.map Grid.ofRows
private theorem box27785_11_gram32_run0_eq : (box27785_11_gram31_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_11_gram32_run0 := by decide +kernel

private theorem box27785_11_gram32_run : box27785_11_gram31_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_11_gram32_run0 :=
  box27785_11_gram32_run0_eq

def box27785_11_gram32 : Tree 12 := .close 1 0x8043
private theorem box27785_11_gram32_checked : box27785_11_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram32_run (by decide +kernel)

private def box27785_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram31_right.bind (run row27785Orientation.signs 11 0xa0413270a3b8b7a8a28770b4ba84b784a7847384a184))).map Grid.toRows)
private def box27785_11_gram33_run0 : Option (Grid 12) := box27785_11_gram33_run0Rows.map Grid.ofRows
private theorem box27785_11_gram33_run0_eq : (box27785_11_gram31_right.bind (run row27785Orientation.signs 11 0xa0413270a3b8b7a8a28770b4ba84b784a7847384a184)) = box27785_11_gram33_run0 := by decide +kernel

private theorem box27785_11_gram33_run : box27785_11_gram31_right.bind (run row27785Orientation.signs 11 0xa0413270a3b8b7a8a28770b4ba84b784a7847384a184) = box27785_11_gram33_run0 :=
  box27785_11_gram33_run0_eq

private def box27785_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram33_run0 0 0 3 4 (115869262314295) false).map Grid.toRows)
private def box27785_11_gram33_left : Option (Grid 12) := box27785_11_gram33_leftRows.map Grid.ofRows
private theorem box27785_11_gram33_left_eq : splitChild? row27785Orientation.signs box27785_11_gram33_run0 0 0 3 4 (115869262314295) false = box27785_11_gram33_left := by decide +kernel

private def box27785_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram33_run0 0 0 3 4 (115869262314295) true).map Grid.toRows)
private def box27785_11_gram33_right : Option (Grid 12) := box27785_11_gram33_rightRows.map Grid.ofRows
private theorem box27785_11_gram33_right_eq : splitChild? row27785Orientation.signs box27785_11_gram33_run0 0 0 3 4 (115869262314295) true = box27785_11_gram33_right := by decide +kernel

private def box27785_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram33_left.bind (run row27785Orientation.signs 32 0x706276b1617571a475a3753232a0762052b670b460b452a3a193b273a27332a0a3b8b7a864b773b475a3a2736072b54132a0b490ba40a94061b773b470a4738454a3b193b083a2739143b043a0439043804354314031))).map Grid.toRows)
private def box27785_11_gram34_run0 : Option (Grid 12) := box27785_11_gram34_run0Rows.map Grid.ofRows
private theorem box27785_11_gram34_run0_eq : (box27785_11_gram33_left.bind (run row27785Orientation.signs 32 0x706276b1617571a475a3753232a0762052b670b460b452a3a193b273a27332a0a3b8b7a864b773b475a3a2736072b54132a0b490ba40a94061b773b470a4738454a3b193b083a2739143b043a0439043804354314031)) = box27785_11_gram34_run0 := by decide +kernel

private def box27785_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram34_run0.bind (run row27785Orientation.signs 11 0x706276b1617571a475a3753232a0762052b670b460b4))).map Grid.toRows)
private def box27785_11_gram34_run32 : Option (Grid 12) := box27785_11_gram34_run32Rows.map Grid.ofRows
private theorem box27785_11_gram34_run32_eq : (box27785_11_gram34_run0.bind (run row27785Orientation.signs 11 0x706276b1617571a475a3753232a0762052b670b460b4)) = box27785_11_gram34_run32 := by decide +kernel

private theorem box27785_11_gram34_run : box27785_11_gram33_left.bind (run row27785Orientation.signs 43 0x706276b1617571a475a3753232a0762052b670b460b452a3a193b273a27332a0a3b8b7a864b773b475a3a2736072b54132a0b490ba40a94061b773b470a4738454a3b193b083a2739143b043a0439043804354314031) = box27785_11_gram34_run32 :=
  run_from_eq row27785Orientation.signs 32 11 0x706276b1617571a475a3753232a0762052b670b460b452a3a193b273a27332a0a3b8b7a864b773b475a3a2736072b54132a0b490ba40a94061b773b470a4738454a3b193b083a2739143b043a0439043804354314031 box27785_11_gram34_run0_eq (box27785_11_gram34_run32_eq)

def box27785_11_gram34 : Tree 12 := .close 43 0x706276b1617571a475a3753232a0762052b670b460b452a3a193b273a27332a0a3b8b7a864b773b475a3a2736072b54132a0b490ba40a94061b773b470a4738454a3b193b083a2739143b043a0439043804354314031
private theorem box27785_11_gram34_checked : box27785_11_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram34_run (by decide +kernel)

private def box27785_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram33_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_11_gram35_run0 : Option (Grid 12) := box27785_11_gram35_run0Rows.map Grid.ofRows
private theorem box27785_11_gram35_run0_eq : (box27785_11_gram33_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_11_gram35_run0 := by decide +kernel

private theorem box27785_11_gram35_run : box27785_11_gram33_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_11_gram35_run0 :=
  box27785_11_gram35_run0_eq

def box27785_11_gram35 : Tree 12 := .close 1 0x8043
private theorem box27785_11_gram35_checked : box27785_11_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram35_run (by decide +kernel)

def box27785_11_gram33 : Tree 12 := .split 11 0xa0413270a3b8b7a8a28770b4ba84b784a7847384a184 3 4 (115869262314295) box27785_11_gram34 box27785_11_gram35
private theorem box27785_11_gram33_checked : box27785_11_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram33_run box27785_11_gram33_left_eq box27785_11_gram33_right_eq box27785_11_gram34_checked box27785_11_gram35_checked

def box27785_11_gram31 : Tree 12 := .split 13 0xa193a3b8ba84ba73b490b3847384b0849143b043904380434031 4 8 (-98284318718630) box27785_11_gram32 box27785_11_gram33
private theorem box27785_11_gram31_checked : box27785_11_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram31_run box27785_11_gram31_left_eq box27785_11_gram31_right_eq box27785_11_gram32_checked box27785_11_gram33_checked

def box27785_11_gram23 : Tree 12 := .split 2 0xb384b083 3 4 (106326709706992) box27785_11_gram24 box27785_11_gram31
theorem box27785_11_gram23_checked : box27785_11_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram23_run box27785_11_gram23_left_eq box27785_11_gram23_right_eq box27785_11_gram24_checked box27785_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
