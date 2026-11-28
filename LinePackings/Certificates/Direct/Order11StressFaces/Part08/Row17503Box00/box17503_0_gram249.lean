module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_0_gram249_run : box17503_0_gram248_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram248_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram248_left

private def box17503_0_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram248_left 0 0 8 10 (-142622073275568) false).map Grid.toRows)
private def box17503_0_gram249_left : Option (Grid 11) := box17503_0_gram249_leftRows.map Grid.ofRows
private theorem box17503_0_gram249_left_eq : splitChild? row17503Orientation.signs box17503_0_gram248_left 0 0 8 10 (-142622073275568) false = box17503_0_gram249_left := by decide +kernel

private def box17503_0_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram248_left 0 0 8 10 (-142622073275568) true).map Grid.toRows)
private def box17503_0_gram249_right : Option (Grid 11) := box17503_0_gram249_rightRows.map Grid.ofRows
private theorem box17503_0_gram249_right_eq : splitChild? row17503Orientation.signs box17503_0_gram248_left 0 0 8 10 (-142622073275568) true = box17503_0_gram249_right := by decide +kernel

private def box17503_0_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram249_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_0_gram250_run0 : Option (Grid 11) := box17503_0_gram250_run0Rows.map Grid.ofRows
private theorem box17503_0_gram250_run0_eq : (box17503_0_gram249_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_0_gram250_run0 := by decide +kernel

private theorem box17503_0_gram250_run : box17503_0_gram249_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_0_gram250_run0 :=
  box17503_0_gram250_run0_eq

private def box17503_0_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram250_run0 0 0 1 8 (43811726480438) false).map Grid.toRows)
private def box17503_0_gram250_left : Option (Grid 11) := box17503_0_gram250_leftRows.map Grid.ofRows
private theorem box17503_0_gram250_left_eq : splitChild? row17503Orientation.signs box17503_0_gram250_run0 0 0 1 8 (43811726480438) false = box17503_0_gram250_left := by decide +kernel

private def box17503_0_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram250_run0 0 0 1 8 (43811726480438) true).map Grid.toRows)
private def box17503_0_gram250_right : Option (Grid 11) := box17503_0_gram250_rightRows.map Grid.ofRows
private theorem box17503_0_gram250_right_eq : splitChild? row17503Orientation.signs box17503_0_gram250_run0 0 0 1 8 (43811726480438) true = box17503_0_gram250_right := by decide +kernel

private def box17503_0_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram250_left.bind (run row17503Orientation.signs 8 0x408184314310408184314310408184314310408184314310408184314310408184314310408184a187312180))).map Grid.toRows)
private def box17503_0_gram251_run0 : Option (Grid 11) := box17503_0_gram251_run0Rows.map Grid.ofRows
private theorem box17503_0_gram251_run0_eq : (box17503_0_gram250_left.bind (run row17503Orientation.signs 8 0x408184314310408184314310408184314310408184314310408184314310408184314310408184a187312180)) = box17503_0_gram251_run0 := by decide +kernel

private def box17503_0_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram251_run0.bind (run row17503Orientation.signs 8 0x40818431431040818431431040818431431040818431431040818431))).map Grid.toRows)
private def box17503_0_gram251_run8 : Option (Grid 11) := box17503_0_gram251_run8Rows.map Grid.ofRows
private theorem box17503_0_gram251_run8_eq : (box17503_0_gram251_run0.bind (run row17503Orientation.signs 8 0x40818431431040818431431040818431431040818431431040818431)) = box17503_0_gram251_run8 := by decide +kernel

private def box17503_0_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram251_run8.bind (run row17503Orientation.signs 6 0x408184314310408184314310))).map Grid.toRows)
private def box17503_0_gram251_run16 : Option (Grid 11) := box17503_0_gram251_run16Rows.map Grid.ofRows
private theorem box17503_0_gram251_run16_eq : (box17503_0_gram251_run8.bind (run row17503Orientation.signs 6 0x408184314310408184314310)) = box17503_0_gram251_run16 := by decide +kernel

private theorem box17503_0_gram251_run : box17503_0_gram250_left.bind (run row17503Orientation.signs 22 0x408184314310408184314310408184314310408184314310408184314310408184314310408184a187312180) = box17503_0_gram251_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x408184314310408184314310408184314310408184314310408184314310408184314310408184a187312180 box17503_0_gram251_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x40818431431040818431431040818431431040818431431040818431 box17503_0_gram251_run8_eq (box17503_0_gram251_run16_eq))

private def box17503_0_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram251_run16 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram251_left : Option (Grid 11) := box17503_0_gram251_leftRows.map Grid.ofRows
private theorem box17503_0_gram251_left_eq : splitChild? row17503Orientation.signs box17503_0_gram251_run16 0 0 1 10 (116609310415177) false = box17503_0_gram251_left := by decide +kernel

private def box17503_0_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram251_run16 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram251_right : Option (Grid 11) := box17503_0_gram251_rightRows.map Grid.ofRows
private theorem box17503_0_gram251_right_eq : splitChild? row17503Orientation.signs box17503_0_gram251_run16 0 0 1 10 (116609310415177) true = box17503_0_gram251_right := by decide +kernel

private def box17503_0_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram251_left.bind (run row17503Orientation.signs 8 0x1083817380a2a08287a1a821218082a5a28582a1a240a081a0414280408184a142a14210))).map Grid.toRows)
private def box17503_0_gram252_run0 : Option (Grid 11) := box17503_0_gram252_run0Rows.map Grid.ofRows
private theorem box17503_0_gram252_run0_eq : (box17503_0_gram251_left.bind (run row17503Orientation.signs 8 0x1083817380a2a08287a1a821218082a5a28582a1a240a081a0414280408184a142a14210)) = box17503_0_gram252_run0 := by decide +kernel

private def box17503_0_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram252_run0.bind (run row17503Orientation.signs 8 0x1083817380a2a08287a1a821218082a5a28582a1))).map Grid.toRows)
private def box17503_0_gram252_run8 : Option (Grid 11) := box17503_0_gram252_run8Rows.map Grid.ofRows
private theorem box17503_0_gram252_run8_eq : (box17503_0_gram252_run0.bind (run row17503Orientation.signs 8 0x1083817380a2a08287a1a821218082a5a28582a1)) = box17503_0_gram252_run8 := by decide +kernel

private def box17503_0_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram252_run8.bind (run row17503Orientation.signs 2 0x10838173))).map Grid.toRows)
private def box17503_0_gram252_run16 : Option (Grid 11) := box17503_0_gram252_run16Rows.map Grid.ofRows
private theorem box17503_0_gram252_run16_eq : (box17503_0_gram252_run8.bind (run row17503Orientation.signs 2 0x10838173)) = box17503_0_gram252_run16 := by decide +kernel

private theorem box17503_0_gram252_run : box17503_0_gram251_left.bind (run row17503Orientation.signs 18 0x1083817380a2a08287a1a821218082a5a28582a1a240a081a0414280408184a142a14210) = box17503_0_gram252_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x1083817380a2a08287a1a821218082a5a28582a1a240a081a0414280408184a142a14210 box17503_0_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x1083817380a2a08287a1a821218082a5a28582a1 box17503_0_gram252_run8_eq (box17503_0_gram252_run16_eq))

def box17503_0_gram252 : Tree 11 := .close 18 0x1083817380a2a08287a1a821218082a5a28582a1a240a081a0414280408184a142a14210
private theorem box17503_0_gram252_checked : box17503_0_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram251_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram252_run (by decide +kernel)

private def box17503_0_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram251_right.bind (run row17503Orientation.signs 8 0xa04190414310a3854081867191a461a484a142a14210))).map Grid.toRows)
private def box17503_0_gram253_run0 : Option (Grid 11) := box17503_0_gram253_run0Rows.map Grid.ofRows
private theorem box17503_0_gram253_run0_eq : (box17503_0_gram251_right.bind (run row17503Orientation.signs 8 0xa04190414310a3854081867191a461a484a142a14210)) = box17503_0_gram253_run0 := by decide +kernel

private def box17503_0_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram253_run0.bind (run row17503Orientation.signs 3 0xa04190414310))).map Grid.toRows)
private def box17503_0_gram253_run8 : Option (Grid 11) := box17503_0_gram253_run8Rows.map Grid.ofRows
private theorem box17503_0_gram253_run8_eq : (box17503_0_gram253_run0.bind (run row17503Orientation.signs 3 0xa04190414310)) = box17503_0_gram253_run8 := by decide +kernel

private theorem box17503_0_gram253_run : box17503_0_gram251_right.bind (run row17503Orientation.signs 11 0xa04190414310a3854081867191a461a484a142a14210) = box17503_0_gram253_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa04190414310a3854081867191a461a484a142a14210 box17503_0_gram253_run0_eq (box17503_0_gram253_run8_eq)

private def box17503_0_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram253_run8 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram253_left : Option (Grid 11) := box17503_0_gram253_leftRows.map Grid.ofRows
private theorem box17503_0_gram253_left_eq : splitChild? row17503Orientation.signs box17503_0_gram253_run8 0 0 8 10 (-168634836135958) false = box17503_0_gram253_left := by decide +kernel

private def box17503_0_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram253_run8 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram253_right : Option (Grid 11) := box17503_0_gram253_rightRows.map Grid.ofRows
private theorem box17503_0_gram253_right_eq : splitChild? row17503Orientation.signs box17503_0_gram253_run8 0 0 8 10 (-168634836135958) true = box17503_0_gram253_right := by decide +kernel

private def box17503_0_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram253_left.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a0648042806420429692a460844081a0414280642084a14281408184a0a980))).map Grid.toRows)
private def box17503_0_gram254_run0 : Option (Grid 11) := box17503_0_gram254_run0Rows.map Grid.ofRows
private theorem box17503_0_gram254_run0_eq : (box17503_0_gram253_left.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a0648042806420429692a460844081a0414280642084a14281408184a0a980)) = box17503_0_gram254_run0 := by decide +kernel

private def box17503_0_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram254_run0.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a0648042806420429692a460844081))).map Grid.toRows)
private def box17503_0_gram254_run8 : Option (Grid 11) := box17503_0_gram254_run8Rows.map Grid.ofRows
private theorem box17503_0_gram254_run8_eq : (box17503_0_gram254_run0.bind (run row17503Orientation.signs 8 0x8042408142808420429692a4408184a0648042806420429692a460844081)) = box17503_0_gram254_run8 := by decide +kernel

private def box17503_0_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram254_run8.bind (run row17503Orientation.signs 7 0x8042408142808420429692a44081))).map Grid.toRows)
private def box17503_0_gram254_run16 : Option (Grid 11) := box17503_0_gram254_run16Rows.map Grid.ofRows
private theorem box17503_0_gram254_run16_eq : (box17503_0_gram254_run8.bind (run row17503Orientation.signs 7 0x8042408142808420429692a44081)) = box17503_0_gram254_run16 := by decide +kernel

private theorem box17503_0_gram254_run : box17503_0_gram253_left.bind (run row17503Orientation.signs 23 0x8042408142808420429692a4408184a0648042806420429692a460844081a0414280642084a14281408184a0a980) = box17503_0_gram254_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8042408142808420429692a4408184a0648042806420429692a460844081a0414280642084a14281408184a0a980 box17503_0_gram254_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8042408142808420429692a4408184a0648042806420429692a460844081 box17503_0_gram254_run8_eq (box17503_0_gram254_run16_eq))

def box17503_0_gram254 : Tree 11 := .close 23 0x8042408142808420429692a4408184a0648042806420429692a460844081a0414280642084a14281408184a0a980
private theorem box17503_0_gram254_checked : box17503_0_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram253_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram254_run (by decide +kernel)

private def box17503_0_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram253_right.bind (run row17503Orientation.signs 8 0x74627432643272a142a14381a281723163212180642081204210321021a882a5a285618282a121806120821082a521a5a285608486714280612051a8518353a8))).map Grid.toRows)
private def box17503_0_gram255_run0 : Option (Grid 11) := box17503_0_gram255_run0Rows.map Grid.ofRows
private theorem box17503_0_gram255_run0_eq : (box17503_0_gram253_right.bind (run row17503Orientation.signs 8 0x74627432643272a142a14381a281723163212180642081204210321021a882a5a285618282a121806120821082a521a5a285608486714280612051a8518353a8)) = box17503_0_gram255_run0 := by decide +kernel

private def box17503_0_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram255_run0.bind (run row17503Orientation.signs 8 0x74627432643272a142a14381a281723163212180642081204210321021a882a5a285618282a121806120821082a521a5))).map Grid.toRows)
private def box17503_0_gram255_run8 : Option (Grid 11) := box17503_0_gram255_run8Rows.map Grid.ofRows
private theorem box17503_0_gram255_run8_eq : (box17503_0_gram255_run0.bind (run row17503Orientation.signs 8 0x74627432643272a142a14381a281723163212180642081204210321021a882a5a285618282a121806120821082a521a5)) = box17503_0_gram255_run8 := by decide +kernel

private def box17503_0_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram255_run8.bind (run row17503Orientation.signs 8 0x74627432643272a142a14381a281723163212180642081204210321021a882a5))).map Grid.toRows)
private def box17503_0_gram255_run16 : Option (Grid 11) := box17503_0_gram255_run16Rows.map Grid.ofRows
private theorem box17503_0_gram255_run16_eq : (box17503_0_gram255_run8.bind (run row17503Orientation.signs 8 0x74627432643272a142a14381a281723163212180642081204210321021a882a5)) = box17503_0_gram255_run16 := by decide +kernel

private def box17503_0_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram255_run16.bind (run row17503Orientation.signs 8 0x74627432643272a142a14381a2817231))).map Grid.toRows)
private def box17503_0_gram255_run24 : Option (Grid 11) := box17503_0_gram255_run24Rows.map Grid.ofRows
private theorem box17503_0_gram255_run24_eq : (box17503_0_gram255_run16.bind (run row17503Orientation.signs 8 0x74627432643272a142a14381a2817231)) = box17503_0_gram255_run24 := by decide +kernel

private theorem box17503_0_gram255_run : box17503_0_gram253_right.bind (run row17503Orientation.signs 32 0x74627432643272a142a14381a281723163212180642081204210321021a882a5a285618282a121806120821082a521a5a285608486714280612051a8518353a8) = box17503_0_gram255_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x74627432643272a142a14381a281723163212180642081204210321021a882a5a285618282a121806120821082a521a5a285608486714280612051a8518353a8 box17503_0_gram255_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x74627432643272a142a14381a281723163212180642081204210321021a882a5a285618282a121806120821082a521a5 box17503_0_gram255_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x74627432643272a142a14381a281723163212180642081204210321021a882a5 box17503_0_gram255_run16_eq (box17503_0_gram255_run24_eq)))

def box17503_0_gram255 : Tree 11 := .close 32 0x74627432643272a142a14381a281723163212180642081204210321021a882a5a285618282a121806120821082a521a5a285608486714280612051a8518353a8
private theorem box17503_0_gram255_checked : box17503_0_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram253_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram255_run (by decide +kernel)

def box17503_0_gram253 : Tree 11 := .split 11 0xa04190414310a3854081867191a461a484a142a14210 8 10 (-168634836135958) box17503_0_gram254 box17503_0_gram255
private theorem box17503_0_gram253_checked : box17503_0_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram251_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram253_run box17503_0_gram253_left_eq box17503_0_gram253_right_eq box17503_0_gram254_checked box17503_0_gram255_checked

def box17503_0_gram251 : Tree 11 := .split 22 0x408184314310408184314310408184314310408184314310408184314310408184314310408184a187312180 1 10 (116609310415177) box17503_0_gram252 box17503_0_gram253
private theorem box17503_0_gram251_checked : box17503_0_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram250_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram251_run box17503_0_gram251_left_eq box17503_0_gram251_right_eq box17503_0_gram252_checked box17503_0_gram253_checked

private def box17503_0_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram250_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_0_gram256_run0 : Option (Grid 11) := box17503_0_gram256_run0Rows.map Grid.ofRows
private theorem box17503_0_gram256_run0_eq : (box17503_0_gram250_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_0_gram256_run0 := by decide +kernel

private theorem box17503_0_gram256_run : box17503_0_gram250_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_0_gram256_run0 :=
  box17503_0_gram256_run0_eq

private def box17503_0_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram256_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram256_left : Option (Grid 11) := box17503_0_gram256_leftRows.map Grid.ofRows
private theorem box17503_0_gram256_left_eq : splitChild? row17503Orientation.signs box17503_0_gram256_run0 0 0 1 10 (116609310415177) false = box17503_0_gram256_left := by decide +kernel

private def box17503_0_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram256_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram256_right : Option (Grid 11) := box17503_0_gram256_rightRows.map Grid.ofRows
private theorem box17503_0_gram256_right_eq : splitChild? row17503Orientation.signs box17503_0_gram256_run0 0 0 1 10 (116609310415177) true = box17503_0_gram256_right := by decide +kernel

private def box17503_0_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram256_left.bind (run row17503Orientation.signs 7 0xa98042a1a04190414210408184a1))).map Grid.toRows)
private def box17503_0_gram257_run0 : Option (Grid 11) := box17503_0_gram257_run0Rows.map Grid.ofRows
private theorem box17503_0_gram257_run0_eq : (box17503_0_gram256_left.bind (run row17503Orientation.signs 7 0xa98042a1a04190414210408184a1)) = box17503_0_gram257_run0 := by decide +kernel

private theorem box17503_0_gram257_run : box17503_0_gram256_left.bind (run row17503Orientation.signs 7 0xa98042a1a04190414210408184a1) = box17503_0_gram257_run0 :=
  box17503_0_gram257_run0_eq

private def box17503_0_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram257_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram257_left : Option (Grid 11) := box17503_0_gram257_leftRows.map Grid.ofRows
private theorem box17503_0_gram257_left_eq : splitChild? row17503Orientation.signs box17503_0_gram257_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram257_left := by decide +kernel

private def box17503_0_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram257_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram257_right : Option (Grid 11) := box17503_0_gram257_rightRows.map Grid.ofRows
private theorem box17503_0_gram257_right_eq : splitChild? row17503Orientation.signs box17503_0_gram257_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram257_right := by decide +kernel

private def box17503_0_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram257_left.bind (run row17503Orientation.signs 7 0x6420428084a0a041408184a0a980))).map Grid.toRows)
private def box17503_0_gram258_run0 : Option (Grid 11) := box17503_0_gram258_run0Rows.map Grid.ofRows
private theorem box17503_0_gram258_run0_eq : (box17503_0_gram257_left.bind (run row17503Orientation.signs 7 0x6420428084a0a041408184a0a980)) = box17503_0_gram258_run0 := by decide +kernel

private theorem box17503_0_gram258_run : box17503_0_gram257_left.bind (run row17503Orientation.signs 7 0x6420428084a0a041408184a0a980) = box17503_0_gram258_run0 :=
  box17503_0_gram258_run0_eq

private def box17503_0_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram258_run0 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram258_left : Option (Grid 11) := box17503_0_gram258_leftRows.map Grid.ofRows
private theorem box17503_0_gram258_left_eq : splitChild? row17503Orientation.signs box17503_0_gram258_run0 0 0 1 8 (68951038566423) false = box17503_0_gram258_left := by decide +kernel

private def box17503_0_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram258_run0 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram258_right : Option (Grid 11) := box17503_0_gram258_rightRows.map Grid.ofRows
private theorem box17503_0_gram258_right_eq : splitChild? row17503Orientation.signs box17503_0_gram258_run0 0 0 1 8 (68951038566423) true = box17503_0_gram258_right := by decide +kernel

private def box17503_0_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram258_left.bind (run row17503Orientation.signs 8 0x80648692607292a182a1a281728184a0a98021808240429682a5a28592a471a470a4918487a184a174a17481a0814081823180312180))).map Grid.toRows)
private def box17503_0_gram259_run0 : Option (Grid 11) := box17503_0_gram259_run0Rows.map Grid.ofRows
private theorem box17503_0_gram259_run0_eq : (box17503_0_gram258_left.bind (run row17503Orientation.signs 8 0x80648692607292a182a1a281728184a0a98021808240429682a5a28592a471a470a4918487a184a174a17481a0814081823180312180)) = box17503_0_gram259_run0 := by decide +kernel

private def box17503_0_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram259_run0.bind (run row17503Orientation.signs 8 0x80648692607292a182a1a281728184a0a98021808240429682a5a28592a471a470a4918487a1))).map Grid.toRows)
private def box17503_0_gram259_run8 : Option (Grid 11) := box17503_0_gram259_run8Rows.map Grid.ofRows
private theorem box17503_0_gram259_run8_eq : (box17503_0_gram259_run0.bind (run row17503Orientation.signs 8 0x80648692607292a182a1a281728184a0a98021808240429682a5a28592a471a470a4918487a1)) = box17503_0_gram259_run8 := by decide +kernel

private def box17503_0_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram259_run8.bind (run row17503Orientation.signs 8 0x80648692607292a182a1a281728184a0a98021808240))).map Grid.toRows)
private def box17503_0_gram259_run16 : Option (Grid 11) := box17503_0_gram259_run16Rows.map Grid.ofRows
private theorem box17503_0_gram259_run16_eq : (box17503_0_gram259_run8.bind (run row17503Orientation.signs 8 0x80648692607292a182a1a281728184a0a98021808240)) = box17503_0_gram259_run16 := by decide +kernel

private def box17503_0_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram259_run16.bind (run row17503Orientation.signs 3 0x806486926072))).map Grid.toRows)
private def box17503_0_gram259_run24 : Option (Grid 11) := box17503_0_gram259_run24Rows.map Grid.ofRows
private theorem box17503_0_gram259_run24_eq : (box17503_0_gram259_run16.bind (run row17503Orientation.signs 3 0x806486926072)) = box17503_0_gram259_run24 := by decide +kernel

private theorem box17503_0_gram259_run : box17503_0_gram258_left.bind (run row17503Orientation.signs 27 0x80648692607292a182a1a281728184a0a98021808240429682a5a28592a471a470a4918487a184a174a17481a0814081823180312180) = box17503_0_gram259_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80648692607292a182a1a281728184a0a98021808240429682a5a28592a471a470a4918487a184a174a17481a0814081823180312180 box17503_0_gram259_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80648692607292a182a1a281728184a0a98021808240429682a5a28592a471a470a4918487a1 box17503_0_gram259_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80648692607292a182a1a281728184a0a98021808240 box17503_0_gram259_run16_eq (box17503_0_gram259_run24_eq)))

def box17503_0_gram259 : Tree 11 := .close 27 0x80648692607292a182a1a281728184a0a98021808240429682a5a28592a471a470a4918487a184a174a17481a0814081823180312180
private theorem box17503_0_gram259_checked : box17503_0_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram258_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram259_run (by decide +kernel)

private def box17503_0_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram258_right.bind (run row17503Orientation.signs 8 0x927697a192a172818731218082a5a28597a471a4918474a174818231))).map Grid.toRows)
private def box17503_0_gram260_run0 : Option (Grid 11) := box17503_0_gram260_run0Rows.map Grid.ofRows
private theorem box17503_0_gram260_run0_eq : (box17503_0_gram258_right.bind (run row17503Orientation.signs 8 0x927697a192a172818731218082a5a28597a471a4918474a174818231)) = box17503_0_gram260_run0 := by decide +kernel

private def box17503_0_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram260_run0.bind (run row17503Orientation.signs 6 0x927697a192a1728187312180))).map Grid.toRows)
private def box17503_0_gram260_run8 : Option (Grid 11) := box17503_0_gram260_run8Rows.map Grid.ofRows
private theorem box17503_0_gram260_run8_eq : (box17503_0_gram260_run0.bind (run row17503Orientation.signs 6 0x927697a192a1728187312180)) = box17503_0_gram260_run8 := by decide +kernel

private theorem box17503_0_gram260_run : box17503_0_gram258_right.bind (run row17503Orientation.signs 14 0x927697a192a172818731218082a5a28597a471a4918474a174818231) = box17503_0_gram260_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172818731218082a5a28597a471a4918474a174818231 box17503_0_gram260_run0_eq (box17503_0_gram260_run8_eq)

def box17503_0_gram260 : Tree 11 := .close 14 0x927697a192a172818731218082a5a28597a471a4918474a174818231
private theorem box17503_0_gram260_checked : box17503_0_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram258_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram260_run (by decide +kernel)

def box17503_0_gram258 : Tree 11 := .split 7 0x6420428084a0a041408184a0a980 1 8 (68951038566423) box17503_0_gram259 box17503_0_gram260
private theorem box17503_0_gram258_checked : box17503_0_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram257_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram258_run box17503_0_gram258_left_eq box17503_0_gram258_right_eq box17503_0_gram259_checked box17503_0_gram260_checked

private def box17503_0_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram257_right.bind (run row17503Orientation.signs 8 0x84a04280408184a0408184a092a46052408184a0428050a882a5a285a081))).map Grid.toRows)
private def box17503_0_gram261_run0 : Option (Grid 11) := box17503_0_gram261_run0Rows.map Grid.ofRows
private theorem box17503_0_gram261_run0_eq : (box17503_0_gram257_right.bind (run row17503Orientation.signs 8 0x84a04280408184a0408184a092a46052408184a0428050a882a5a285a081)) = box17503_0_gram261_run0 := by decide +kernel

private def box17503_0_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram261_run0.bind (run row17503Orientation.signs 7 0x84a04280408184a0408184a092a4))).map Grid.toRows)
private def box17503_0_gram261_run8 : Option (Grid 11) := box17503_0_gram261_run8Rows.map Grid.ofRows
private theorem box17503_0_gram261_run8_eq : (box17503_0_gram261_run0.bind (run row17503Orientation.signs 7 0x84a04280408184a0408184a092a4)) = box17503_0_gram261_run8 := by decide +kernel

private theorem box17503_0_gram261_run : box17503_0_gram257_right.bind (run row17503Orientation.signs 15 0x84a04280408184a0408184a092a46052408184a0428050a882a5a285a081) = box17503_0_gram261_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84a04280408184a0408184a092a46052408184a0428050a882a5a285a081 box17503_0_gram261_run0_eq (box17503_0_gram261_run8_eq)

private def box17503_0_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram261_run8 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram261_left : Option (Grid 11) := box17503_0_gram261_leftRows.map Grid.ofRows
private theorem box17503_0_gram261_left_eq : splitChild? row17503Orientation.signs box17503_0_gram261_run8 0 0 1 8 (68951038566423) false = box17503_0_gram261_left := by decide +kernel

private def box17503_0_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram261_run8 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram261_right : Option (Grid 11) := box17503_0_gram261_rightRows.map Grid.ofRows
private theorem box17503_0_gram261_right_eq : splitChild? row17503Orientation.signs box17503_0_gram261_run8 0 0 1 8 (68951038566423) true = box17503_0_gram261_right := by decide +kernel

private def box17503_0_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram261_left.bind (run row17503Orientation.signs 6 0x208550a2508282a1a0818031))).map Grid.toRows)
private def box17503_0_gram262_run0 : Option (Grid 11) := box17503_0_gram262_run0Rows.map Grid.ofRows
private theorem box17503_0_gram262_run0_eq : (box17503_0_gram261_left.bind (run row17503Orientation.signs 6 0x208550a2508282a1a0818031)) = box17503_0_gram262_run0 := by decide +kernel

private theorem box17503_0_gram262_run : box17503_0_gram261_left.bind (run row17503Orientation.signs 6 0x208550a2508282a1a0818031) = box17503_0_gram262_run0 :=
  box17503_0_gram262_run0_eq

def box17503_0_gram262 : Tree 11 := .close 6 0x208550a2508282a1a0818031
private theorem box17503_0_gram262_checked : box17503_0_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram261_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram262_run (by decide +kernel)

private def box17503_0_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram261_right.bind (run row17503Orientation.signs 8 0x83628642634243813281842184a0648042802180824032408420429682a5a28582a143819281a0814081823180312180a2406420))).map Grid.toRows)
private def box17503_0_gram263_run0 : Option (Grid 11) := box17503_0_gram263_run0Rows.map Grid.ofRows
private theorem box17503_0_gram263_run0_eq : (box17503_0_gram261_right.bind (run row17503Orientation.signs 8 0x83628642634243813281842184a0648042802180824032408420429682a5a28582a143819281a0814081823180312180a2406420)) = box17503_0_gram263_run0 := by decide +kernel

private def box17503_0_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram263_run0.bind (run row17503Orientation.signs 8 0x83628642634243813281842184a0648042802180824032408420429682a5a28582a14381))).map Grid.toRows)
private def box17503_0_gram263_run8 : Option (Grid 11) := box17503_0_gram263_run8Rows.map Grid.ofRows
private theorem box17503_0_gram263_run8_eq : (box17503_0_gram263_run0.bind (run row17503Orientation.signs 8 0x83628642634243813281842184a0648042802180824032408420429682a5a28582a14381)) = box17503_0_gram263_run8 := by decide +kernel

private def box17503_0_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram263_run8.bind (run row17503Orientation.signs 8 0x83628642634243813281842184a0648042802180))).map Grid.toRows)
private def box17503_0_gram263_run16 : Option (Grid 11) := box17503_0_gram263_run16Rows.map Grid.ofRows
private theorem box17503_0_gram263_run16_eq : (box17503_0_gram263_run8.bind (run row17503Orientation.signs 8 0x83628642634243813281842184a0648042802180)) = box17503_0_gram263_run16 := by decide +kernel

private def box17503_0_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram263_run16.bind (run row17503Orientation.signs 2 0x83628642))).map Grid.toRows)
private def box17503_0_gram263_run24 : Option (Grid 11) := box17503_0_gram263_run24Rows.map Grid.ofRows
private theorem box17503_0_gram263_run24_eq : (box17503_0_gram263_run16.bind (run row17503Orientation.signs 2 0x83628642)) = box17503_0_gram263_run24 := by decide +kernel

private theorem box17503_0_gram263_run : box17503_0_gram261_right.bind (run row17503Orientation.signs 26 0x83628642634243813281842184a0648042802180824032408420429682a5a28582a143819281a0814081823180312180a2406420) = box17503_0_gram263_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x83628642634243813281842184a0648042802180824032408420429682a5a28582a143819281a0814081823180312180a2406420 box17503_0_gram263_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x83628642634243813281842184a0648042802180824032408420429682a5a28582a14381 box17503_0_gram263_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x83628642634243813281842184a0648042802180 box17503_0_gram263_run16_eq (box17503_0_gram263_run24_eq)))

def box17503_0_gram263 : Tree 11 := .close 26 0x83628642634243813281842184a0648042802180824032408420429682a5a28582a143819281a0814081823180312180a2406420
private theorem box17503_0_gram263_checked : box17503_0_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram261_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram263_run (by decide +kernel)

def box17503_0_gram261 : Tree 11 := .split 15 0x84a04280408184a0408184a092a46052408184a0428050a882a5a285a081 1 8 (68951038566423) box17503_0_gram262 box17503_0_gram263
private theorem box17503_0_gram261_checked : box17503_0_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram257_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram261_run box17503_0_gram261_left_eq box17503_0_gram261_right_eq box17503_0_gram262_checked box17503_0_gram263_checked

def box17503_0_gram257 : Tree 11 := .split 7 0xa98042a1a04190414210408184a1 8 10 (-168634836135958) box17503_0_gram258 box17503_0_gram261
private theorem box17503_0_gram257_checked : box17503_0_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram256_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram257_run box17503_0_gram257_left_eq box17503_0_gram257_right_eq box17503_0_gram258_checked box17503_0_gram261_checked

private def box17503_0_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram256_right.bind (run row17503Orientation.signs 6 0x421092a1a981408191a484a1))).map Grid.toRows)
private def box17503_0_gram264_run0 : Option (Grid 11) := box17503_0_gram264_run0Rows.map Grid.ofRows
private theorem box17503_0_gram264_run0_eq : (box17503_0_gram256_right.bind (run row17503Orientation.signs 6 0x421092a1a981408191a484a1)) = box17503_0_gram264_run0 := by decide +kernel

private theorem box17503_0_gram264_run : box17503_0_gram256_right.bind (run row17503Orientation.signs 6 0x421092a1a981408191a484a1) = box17503_0_gram264_run0 :=
  box17503_0_gram264_run0_eq

private def box17503_0_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram264_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram264_left : Option (Grid 11) := box17503_0_gram264_leftRows.map Grid.ofRows
private theorem box17503_0_gram264_left_eq : splitChild? row17503Orientation.signs box17503_0_gram264_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram264_left := by decide +kernel

private def box17503_0_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram264_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram264_right : Option (Grid 11) := box17503_0_gram264_rightRows.map Grid.ofRows
private theorem box17503_0_gram264_right_eq : splitChild? row17503Orientation.signs box17503_0_gram264_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram264_right := by decide +kernel

private def box17503_0_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram264_left.bind (run row17503Orientation.signs 4 0x84a0a041408184a1))).map Grid.toRows)
private def box17503_0_gram265_run0 : Option (Grid 11) := box17503_0_gram265_run0Rows.map Grid.ofRows
private theorem box17503_0_gram265_run0_eq : (box17503_0_gram264_left.bind (run row17503Orientation.signs 4 0x84a0a041408184a1)) = box17503_0_gram265_run0 := by decide +kernel

private theorem box17503_0_gram265_run : box17503_0_gram264_left.bind (run row17503Orientation.signs 4 0x84a0a041408184a1) = box17503_0_gram265_run0 :=
  box17503_0_gram265_run0_eq

private def box17503_0_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram265_run0 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram265_left : Option (Grid 11) := box17503_0_gram265_leftRows.map Grid.ofRows
private theorem box17503_0_gram265_left_eq : splitChild? row17503Orientation.signs box17503_0_gram265_run0 0 0 1 8 (68951038566423) false = box17503_0_gram265_left := by decide +kernel

private def box17503_0_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram265_run0 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram265_right : Option (Grid 11) := box17503_0_gram265_rightRows.map Grid.ofRows
private theorem box17503_0_gram265_right_eq : splitChild? row17503Orientation.signs box17503_0_gram265_run0 0 0 1 8 (68951038566423) true = box17503_0_gram265_right := by decide +kernel

private def box17503_0_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram265_left.bind (run row17503Orientation.signs 8 0x8420427682a5a28574a174817281823184a0218064203210729682a5a285928142814081823180312180))).map Grid.toRows)
private def box17503_0_gram266_run0 : Option (Grid 11) := box17503_0_gram266_run0Rows.map Grid.ofRows
private theorem box17503_0_gram266_run0_eq : (box17503_0_gram265_left.bind (run row17503Orientation.signs 8 0x8420427682a5a28574a174817281823184a0218064203210729682a5a285928142814081823180312180)) = box17503_0_gram266_run0 := by decide +kernel

private def box17503_0_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram266_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a28574a174817281823184a02180642032107296))).map Grid.toRows)
private def box17503_0_gram266_run8 : Option (Grid 11) := box17503_0_gram266_run8Rows.map Grid.ofRows
private theorem box17503_0_gram266_run8_eq : (box17503_0_gram266_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a28574a174817281823184a02180642032107296)) = box17503_0_gram266_run8 := by decide +kernel

private def box17503_0_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram266_run8.bind (run row17503Orientation.signs 5 0x8420427682a5a28574a1))).map Grid.toRows)
private def box17503_0_gram266_run16 : Option (Grid 11) := box17503_0_gram266_run16Rows.map Grid.ofRows
private theorem box17503_0_gram266_run16_eq : (box17503_0_gram266_run8.bind (run row17503Orientation.signs 5 0x8420427682a5a28574a1)) = box17503_0_gram266_run16 := by decide +kernel

private theorem box17503_0_gram266_run : box17503_0_gram265_left.bind (run row17503Orientation.signs 21 0x8420427682a5a28574a174817281823184a0218064203210729682a5a285928142814081823180312180) = box17503_0_gram266_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8420427682a5a28574a174817281823184a0218064203210729682a5a285928142814081823180312180 box17503_0_gram266_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8420427682a5a28574a174817281823184a02180642032107296 box17503_0_gram266_run8_eq (box17503_0_gram266_run16_eq))

def box17503_0_gram266 : Tree 11 := .close 21 0x8420427682a5a28574a174817281823184a0218064203210729682a5a285928142814081823180312180
private theorem box17503_0_gram266_checked : box17503_0_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram265_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram266_run (by decide +kernel)

private def box17503_0_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram265_right.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292818231218082a5a285408182318031))).map Grid.toRows)
private def box17503_0_gram267_run0 : Option (Grid 11) := box17503_0_gram267_run0Rows.map Grid.ofRows
private theorem box17503_0_gram267_run0_eq : (box17503_0_gram265_right.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292818231218082a5a285408182318031)) = box17503_0_gram267_run0 := by decide +kernel

private def box17503_0_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram267_run0.bind (run row17503Orientation.signs 5 0x862082a5a28560848692))).map Grid.toRows)
private def box17503_0_gram267_run8 : Option (Grid 11) := box17503_0_gram267_run8Rows.map Grid.ofRows
private theorem box17503_0_gram267_run8_eq : (box17503_0_gram267_run0.bind (run row17503Orientation.signs 5 0x862082a5a28560848692)) = box17503_0_gram267_run8 := by decide +kernel

private theorem box17503_0_gram267_run : box17503_0_gram265_right.bind (run row17503Orientation.signs 13 0x862082a5a2856084869292818231218082a5a285408182318031) = box17503_0_gram267_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x862082a5a2856084869292818231218082a5a285408182318031 box17503_0_gram267_run0_eq (box17503_0_gram267_run8_eq)

def box17503_0_gram267 : Tree 11 := .close 13 0x862082a5a2856084869292818231218082a5a285408182318031
private theorem box17503_0_gram267_checked : box17503_0_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram265_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram267_run (by decide +kernel)

def box17503_0_gram265 : Tree 11 := .split 4 0x84a0a041408184a1 1 8 (68951038566423) box17503_0_gram266 box17503_0_gram267
private theorem box17503_0_gram265_checked : box17503_0_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram264_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram265_run box17503_0_gram265_left_eq box17503_0_gram265_right_eq box17503_0_gram266_checked box17503_0_gram267_checked

private theorem box17503_0_gram268_run : box17503_0_gram264_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram264_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram264_right

private def box17503_0_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram264_right 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram268_left : Option (Grid 11) := box17503_0_gram268_leftRows.map Grid.ofRows
private theorem box17503_0_gram268_left_eq : splitChild? row17503Orientation.signs box17503_0_gram264_right 0 0 1 8 (68951038566423) false = box17503_0_gram268_left := by decide +kernel

private def box17503_0_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram264_right 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram268_right : Option (Grid 11) := box17503_0_gram268_rightRows.map Grid.ofRows
private theorem box17503_0_gram268_right_eq : splitChild? row17503Orientation.signs box17503_0_gram264_right 0 0 1 8 (68951038566423) true = box17503_0_gram268_right := by decide +kernel

private def box17503_0_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram268_left.bind (run row17503Orientation.signs 8 0x8064869260529281408184a082a0218050a882a5a285a081a04182313210408180312180))).map Grid.toRows)
private def box17503_0_gram269_run0 : Option (Grid 11) := box17503_0_gram269_run0Rows.map Grid.ofRows
private theorem box17503_0_gram269_run0_eq : (box17503_0_gram268_left.bind (run row17503Orientation.signs 8 0x8064869260529281408184a082a0218050a882a5a285a081a04182313210408180312180)) = box17503_0_gram269_run0 := by decide +kernel

private def box17503_0_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram269_run0.bind (run row17503Orientation.signs 8 0x8064869260529281408184a082a0218050a882a5))).map Grid.toRows)
private def box17503_0_gram269_run8 : Option (Grid 11) := box17503_0_gram269_run8Rows.map Grid.ofRows
private theorem box17503_0_gram269_run8_eq : (box17503_0_gram269_run0.bind (run row17503Orientation.signs 8 0x8064869260529281408184a082a0218050a882a5)) = box17503_0_gram269_run8 := by decide +kernel

private def box17503_0_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram269_run8.bind (run row17503Orientation.signs 2 0x80648692))).map Grid.toRows)
private def box17503_0_gram269_run16 : Option (Grid 11) := box17503_0_gram269_run16Rows.map Grid.ofRows
private theorem box17503_0_gram269_run16_eq : (box17503_0_gram269_run8.bind (run row17503Orientation.signs 2 0x80648692)) = box17503_0_gram269_run16 := by decide +kernel

private theorem box17503_0_gram269_run : box17503_0_gram268_left.bind (run row17503Orientation.signs 18 0x8064869260529281408184a082a0218050a882a5a285a081a04182313210408180312180) = box17503_0_gram269_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8064869260529281408184a082a0218050a882a5a285a081a04182313210408180312180 box17503_0_gram269_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8064869260529281408184a082a0218050a882a5 box17503_0_gram269_run8_eq (box17503_0_gram269_run16_eq))

def box17503_0_gram269 : Tree 11 := .close 18 0x8064869260529281408184a082a0218050a882a5a285a081a04182313210408180312180
private theorem box17503_0_gram269_checked : box17503_0_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram268_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram269_run (by decide +kernel)

private def box17503_0_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram268_right.bind (run row17503Orientation.signs 8 0x2176619491a2a98064806120869282a172a19281a04190418231218082a5a28584a1408182318031))).map Grid.toRows)
private def box17503_0_gram270_run0 : Option (Grid 11) := box17503_0_gram270_run0Rows.map Grid.ofRows
private theorem box17503_0_gram270_run0_eq : (box17503_0_gram268_right.bind (run row17503Orientation.signs 8 0x2176619491a2a98064806120869282a172a19281a04190418231218082a5a28584a1408182318031)) = box17503_0_gram270_run0 := by decide +kernel

private def box17503_0_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram270_run0.bind (run row17503Orientation.signs 8 0x2176619491a2a98064806120869282a172a19281a0419041))).map Grid.toRows)
private def box17503_0_gram270_run8 : Option (Grid 11) := box17503_0_gram270_run8Rows.map Grid.ofRows
private theorem box17503_0_gram270_run8_eq : (box17503_0_gram270_run0.bind (run row17503Orientation.signs 8 0x2176619491a2a98064806120869282a172a19281a0419041)) = box17503_0_gram270_run8 := by decide +kernel

private def box17503_0_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram270_run8.bind (run row17503Orientation.signs 4 0x2176619491a2a980))).map Grid.toRows)
private def box17503_0_gram270_run16 : Option (Grid 11) := box17503_0_gram270_run16Rows.map Grid.ofRows
private theorem box17503_0_gram270_run16_eq : (box17503_0_gram270_run8.bind (run row17503Orientation.signs 4 0x2176619491a2a980)) = box17503_0_gram270_run16 := by decide +kernel

private theorem box17503_0_gram270_run : box17503_0_gram268_right.bind (run row17503Orientation.signs 20 0x2176619491a2a98064806120869282a172a19281a04190418231218082a5a28584a1408182318031) = box17503_0_gram270_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x2176619491a2a98064806120869282a172a19281a04190418231218082a5a28584a1408182318031 box17503_0_gram270_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x2176619491a2a98064806120869282a172a19281a0419041 box17503_0_gram270_run8_eq (box17503_0_gram270_run16_eq))

def box17503_0_gram270 : Tree 11 := .close 20 0x2176619491a2a98064806120869282a172a19281a04190418231218082a5a28584a1408182318031
private theorem box17503_0_gram270_checked : box17503_0_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram268_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram270_run (by decide +kernel)

def box17503_0_gram268 : Tree 11 := .split 0 0x0 1 8 (68951038566423) box17503_0_gram269 box17503_0_gram270
private theorem box17503_0_gram268_checked : box17503_0_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram264_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram268_run box17503_0_gram268_left_eq box17503_0_gram268_right_eq box17503_0_gram269_checked box17503_0_gram270_checked

def box17503_0_gram264 : Tree 11 := .split 6 0x421092a1a981408191a484a1 8 10 (-168634836135958) box17503_0_gram265 box17503_0_gram268
private theorem box17503_0_gram264_checked : box17503_0_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram256_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram264_run box17503_0_gram264_left_eq box17503_0_gram264_right_eq box17503_0_gram265_checked box17503_0_gram268_checked

def box17503_0_gram256 : Tree 11 := .split 3 0x321021808031 1 10 (116609310415177) box17503_0_gram257 box17503_0_gram264
private theorem box17503_0_gram256_checked : box17503_0_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram250_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram256_run box17503_0_gram256_left_eq box17503_0_gram256_right_eq box17503_0_gram257_checked box17503_0_gram264_checked

def box17503_0_gram250 : Tree 11 := .split 5 0x82a5a28582a5a28582a5 1 8 (43811726480438) box17503_0_gram251 box17503_0_gram256
private theorem box17503_0_gram250_checked : box17503_0_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram249_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram250_run box17503_0_gram250_left_eq box17503_0_gram250_right_eq box17503_0_gram251_checked box17503_0_gram256_checked

private theorem box17503_0_gram271_run : box17503_0_gram249_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram249_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram249_right

private def box17503_0_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram249_right 0 0 1 8 (43811726480438) false).map Grid.toRows)
private def box17503_0_gram271_left : Option (Grid 11) := box17503_0_gram271_leftRows.map Grid.ofRows
private theorem box17503_0_gram271_left_eq : splitChild? row17503Orientation.signs box17503_0_gram249_right 0 0 1 8 (43811726480438) false = box17503_0_gram271_left := by decide +kernel

private def box17503_0_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram249_right 0 0 1 8 (43811726480438) true).map Grid.toRows)
private def box17503_0_gram271_right : Option (Grid 11) := box17503_0_gram271_rightRows.map Grid.ofRows
private theorem box17503_0_gram271_right_eq : splitChild? row17503Orientation.signs box17503_0_gram249_right 0 0 1 8 (43811726480438) true = box17503_0_gram271_right := by decide +kernel

private def box17503_0_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram271_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731))).map Grid.toRows)
private def box17503_0_gram272_run0 : Option (Grid 11) := box17503_0_gram272_run0Rows.map Grid.ofRows
private theorem box17503_0_gram272_run0_eq : (box17503_0_gram271_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731)) = box17503_0_gram272_run0 := by decide +kernel

private theorem box17503_0_gram272_run : box17503_0_gram271_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731) = box17503_0_gram272_run0 :=
  box17503_0_gram272_run0_eq

def box17503_0_gram272 : Tree 11 := .close 4 0x81a787a1a8718731
private theorem box17503_0_gram272_checked : box17503_0_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram271_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram272_run (by decide +kernel)

private def box17503_0_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram271_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram273_run0 : Option (Grid 11) := box17503_0_gram273_run0Rows.map Grid.ofRows
private theorem box17503_0_gram273_run0_eq : (box17503_0_gram271_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram273_run0 := by decide +kernel

private theorem box17503_0_gram273_run : box17503_0_gram271_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram273_run0 :=
  box17503_0_gram273_run0_eq

private def box17503_0_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram273_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram273_left : Option (Grid 11) := box17503_0_gram273_leftRows.map Grid.ofRows
private theorem box17503_0_gram273_left_eq : splitChild? row17503Orientation.signs box17503_0_gram273_run0 0 0 1 10 (116609310415177) false = box17503_0_gram273_left := by decide +kernel

private def box17503_0_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram273_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram273_right : Option (Grid 11) := box17503_0_gram273_rightRows.map Grid.ofRows
private theorem box17503_0_gram273_right_eq : splitChild? row17503Orientation.signs box17503_0_gram273_run0 0 0 1 10 (116609310415177) true = box17503_0_gram273_right := by decide +kernel

private def box17503_0_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram273_left.bind (run row17503Orientation.signs 4 0xa081a041408184a1))).map Grid.toRows)
private def box17503_0_gram274_run0 : Option (Grid 11) := box17503_0_gram274_run0Rows.map Grid.ofRows
private theorem box17503_0_gram274_run0_eq : (box17503_0_gram273_left.bind (run row17503Orientation.signs 4 0xa081a041408184a1)) = box17503_0_gram274_run0 := by decide +kernel

private theorem box17503_0_gram274_run : box17503_0_gram273_left.bind (run row17503Orientation.signs 4 0xa081a041408184a1) = box17503_0_gram274_run0 :=
  box17503_0_gram274_run0_eq

private def box17503_0_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram274_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram274_left : Option (Grid 11) := box17503_0_gram274_leftRows.map Grid.ofRows
private theorem box17503_0_gram274_left_eq : splitChild? row17503Orientation.signs box17503_0_gram274_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram274_left := by decide +kernel

private def box17503_0_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram274_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram274_right : Option (Grid 11) := box17503_0_gram274_rightRows.map Grid.ofRows
private theorem box17503_0_gram274_right_eq : splitChild? row17503Orientation.signs box17503_0_gram274_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram274_right := by decide +kernel

private def box17503_0_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram274_left.bind (run row17503Orientation.signs 8 0x108380a2a28582a1a2404280428142a14210408184a0218082a5a285408184a0))).map Grid.toRows)
private def box17503_0_gram275_run0 : Option (Grid 11) := box17503_0_gram275_run0Rows.map Grid.ofRows
private theorem box17503_0_gram275_run0_eq : (box17503_0_gram274_left.bind (run row17503Orientation.signs 8 0x108380a2a28582a1a2404280428142a14210408184a0218082a5a285408184a0)) = box17503_0_gram275_run0 := by decide +kernel

private def box17503_0_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram275_run0.bind (run row17503Orientation.signs 8 0x108380a2a28582a1a2404280428142a1))).map Grid.toRows)
private def box17503_0_gram275_run8 : Option (Grid 11) := box17503_0_gram275_run8Rows.map Grid.ofRows
private theorem box17503_0_gram275_run8_eq : (box17503_0_gram275_run0.bind (run row17503Orientation.signs 8 0x108380a2a28582a1a2404280428142a1)) = box17503_0_gram275_run8 := by decide +kernel

private theorem box17503_0_gram275_run : box17503_0_gram274_left.bind (run row17503Orientation.signs 16 0x108380a2a28582a1a2404280428142a14210408184a0218082a5a285408184a0) = box17503_0_gram275_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x108380a2a28582a1a2404280428142a14210408184a0218082a5a285408184a0 box17503_0_gram275_run0_eq (box17503_0_gram275_run8_eq)

def box17503_0_gram275 : Tree 11 := .close 16 0x108380a2a28582a1a2404280428142a14210408184a0218082a5a285408184a0
private theorem box17503_0_gram275_checked : box17503_0_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram274_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram275_run (by decide +kernel)

private theorem box17503_0_gram276_run : box17503_0_gram274_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram274_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram274_right

private def box17503_0_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram274_right 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram276_left : Option (Grid 11) := box17503_0_gram276_leftRows.map Grid.ofRows
private theorem box17503_0_gram276_left_eq : splitChild? row17503Orientation.signs box17503_0_gram274_right 0 0 1 8 (68951038566423) false = box17503_0_gram276_left := by decide +kernel

private def box17503_0_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram274_right 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram276_right : Option (Grid 11) := box17503_0_gram276_rightRows.map Grid.ofRows
private theorem box17503_0_gram276_right_eq : splitChild? row17503Orientation.signs box17503_0_gram274_right 0 0 1 8 (68951038566423) true = box17503_0_gram276_right := by decide +kernel

private def box17503_0_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram276_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_0_gram277_run0 : Option (Grid 11) := box17503_0_gram277_run0Rows.map Grid.ofRows
private theorem box17503_0_gram277_run0_eq : (box17503_0_gram276_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_0_gram277_run0 := by decide +kernel

private theorem box17503_0_gram277_run : box17503_0_gram276_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_0_gram277_run0 :=
  box17503_0_gram277_run0_eq

def box17503_0_gram277 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_0_gram277_checked : box17503_0_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram276_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram277_run (by decide +kernel)

private def box17503_0_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram276_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_0_gram278_run0 : Option (Grid 11) := box17503_0_gram278_run0Rows.map Grid.ofRows
private theorem box17503_0_gram278_run0_eq : (box17503_0_gram276_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_0_gram278_run0 := by decide +kernel

private theorem box17503_0_gram278_run : box17503_0_gram276_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_0_gram278_run0 :=
  box17503_0_gram278_run0_eq

def box17503_0_gram278 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_0_gram278_checked : box17503_0_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram276_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram278_run (by decide +kernel)

def box17503_0_gram276 : Tree 11 := .split 0 0x0 1 8 (68951038566423) box17503_0_gram277 box17503_0_gram278
private theorem box17503_0_gram276_checked : box17503_0_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram274_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram276_run box17503_0_gram276_left_eq box17503_0_gram276_right_eq box17503_0_gram277_checked box17503_0_gram278_checked

def box17503_0_gram274 : Tree 11 := .split 4 0xa081a041408184a1 8 10 (-116609310415178) box17503_0_gram275 box17503_0_gram276
private theorem box17503_0_gram274_checked : box17503_0_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram273_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram274_run box17503_0_gram274_left_eq box17503_0_gram274_right_eq box17503_0_gram275_checked box17503_0_gram276_checked

private theorem box17503_0_gram279_run : box17503_0_gram273_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram273_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram273_right

private def box17503_0_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram273_right 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram279_left : Option (Grid 11) := box17503_0_gram279_leftRows.map Grid.ofRows
private theorem box17503_0_gram279_left_eq : splitChild? row17503Orientation.signs box17503_0_gram273_right 0 0 8 10 (-116609310415178) false = box17503_0_gram279_left := by decide +kernel

private def box17503_0_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram273_right 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram279_right : Option (Grid 11) := box17503_0_gram279_rightRows.map Grid.ofRows
private theorem box17503_0_gram279_right_eq : splitChild? row17503Orientation.signs box17503_0_gram273_right 0 0 8 10 (-116609310415178) true = box17503_0_gram279_right := by decide +kernel

private def box17503_0_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram279_left.bind (run row17503Orientation.signs 7 0xa04132104081218053a882a584a1))).map Grid.toRows)
private def box17503_0_gram280_run0 : Option (Grid 11) := box17503_0_gram280_run0Rows.map Grid.ofRows
private theorem box17503_0_gram280_run0_eq : (box17503_0_gram279_left.bind (run row17503Orientation.signs 7 0xa04132104081218053a882a584a1)) = box17503_0_gram280_run0 := by decide +kernel

private theorem box17503_0_gram280_run : box17503_0_gram279_left.bind (run row17503Orientation.signs 7 0xa04132104081218053a882a584a1) = box17503_0_gram280_run0 :=
  box17503_0_gram280_run0_eq

private def box17503_0_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram280_run0 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram280_left : Option (Grid 11) := box17503_0_gram280_leftRows.map Grid.ofRows
private theorem box17503_0_gram280_left_eq : splitChild? row17503Orientation.signs box17503_0_gram280_run0 0 0 1 8 (68951038566423) false = box17503_0_gram280_left := by decide +kernel

private def box17503_0_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram280_run0 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram280_right : Option (Grid 11) := box17503_0_gram280_rightRows.map Grid.ofRows
private theorem box17503_0_gram280_right_eq : splitChild? row17503Orientation.signs box17503_0_gram280_run0 0 0 1 8 (68951038566423) true = box17503_0_gram280_right := by decide +kernel

private def box17503_0_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram280_left.bind (run row17503Orientation.signs 8 0x8210219892a4918482a14281825184a0a9802180a210421051a85183a081408180312180))).map Grid.toRows)
private def box17503_0_gram281_run0 : Option (Grid 11) := box17503_0_gram281_run0Rows.map Grid.ofRows
private theorem box17503_0_gram281_run0_eq : (box17503_0_gram280_left.bind (run row17503Orientation.signs 8 0x8210219892a4918482a14281825184a0a9802180a210421051a85183a081408180312180)) = box17503_0_gram281_run0 := by decide +kernel

private def box17503_0_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram281_run0.bind (run row17503Orientation.signs 8 0x8210219892a4918482a14281825184a0a9802180))).map Grid.toRows)
private def box17503_0_gram281_run8 : Option (Grid 11) := box17503_0_gram281_run8Rows.map Grid.ofRows
private theorem box17503_0_gram281_run8_eq : (box17503_0_gram281_run0.bind (run row17503Orientation.signs 8 0x8210219892a4918482a14281825184a0a9802180)) = box17503_0_gram281_run8 := by decide +kernel

private def box17503_0_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram281_run8.bind (run row17503Orientation.signs 2 0x82102198))).map Grid.toRows)
private def box17503_0_gram281_run16 : Option (Grid 11) := box17503_0_gram281_run16Rows.map Grid.ofRows
private theorem box17503_0_gram281_run16_eq : (box17503_0_gram281_run8.bind (run row17503Orientation.signs 2 0x82102198)) = box17503_0_gram281_run16 := by decide +kernel

private theorem box17503_0_gram281_run : box17503_0_gram280_left.bind (run row17503Orientation.signs 18 0x8210219892a4918482a14281825184a0a9802180a210421051a85183a081408180312180) = box17503_0_gram281_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8210219892a4918482a14281825184a0a9802180a210421051a85183a081408180312180 box17503_0_gram281_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8210219892a4918482a14281825184a0a9802180 box17503_0_gram281_run8_eq (box17503_0_gram281_run16_eq))

def box17503_0_gram281 : Tree 11 := .close 18 0x8210219892a4918482a14281825184a0a9802180a210421051a85183a081408180312180
private theorem box17503_0_gram281_checked : box17503_0_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram280_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram281_run (by decide +kernel)

private def box17503_0_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram280_right.bind (run row17503Orientation.signs 8 0x812082102198918484a082a0a285a081408182318031))).map Grid.toRows)
private def box17503_0_gram282_run0 : Option (Grid 11) := box17503_0_gram282_run0Rows.map Grid.ofRows
private theorem box17503_0_gram282_run0_eq : (box17503_0_gram280_right.bind (run row17503Orientation.signs 8 0x812082102198918484a082a0a285a081408182318031)) = box17503_0_gram282_run0 := by decide +kernel

private def box17503_0_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram282_run0.bind (run row17503Orientation.signs 3 0x812082102198))).map Grid.toRows)
private def box17503_0_gram282_run8 : Option (Grid 11) := box17503_0_gram282_run8Rows.map Grid.ofRows
private theorem box17503_0_gram282_run8_eq : (box17503_0_gram282_run0.bind (run row17503Orientation.signs 3 0x812082102198)) = box17503_0_gram282_run8 := by decide +kernel

private theorem box17503_0_gram282_run : box17503_0_gram280_right.bind (run row17503Orientation.signs 11 0x812082102198918484a082a0a285a081408182318031) = box17503_0_gram282_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x812082102198918484a082a0a285a081408182318031 box17503_0_gram282_run0_eq (box17503_0_gram282_run8_eq)

def box17503_0_gram282 : Tree 11 := .close 11 0x812082102198918484a082a0a285a081408182318031
private theorem box17503_0_gram282_checked : box17503_0_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram280_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram282_run (by decide +kernel)

def box17503_0_gram280 : Tree 11 := .split 7 0xa04132104081218053a882a584a1 1 8 (68951038566423) box17503_0_gram281 box17503_0_gram282
private theorem box17503_0_gram280_checked : box17503_0_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram279_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram280_run box17503_0_gram280_left_eq box17503_0_gram280_right_eq box17503_0_gram281_checked box17503_0_gram282_checked

private def box17503_0_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram279_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram283_run0 : Option (Grid 11) := box17503_0_gram283_run0Rows.map Grid.ofRows
private theorem box17503_0_gram283_run0_eq : (box17503_0_gram279_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram283_run0 := by decide +kernel

private theorem box17503_0_gram283_run : box17503_0_gram279_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram283_run0 :=
  box17503_0_gram283_run0_eq

private def box17503_0_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram283_run0 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram283_left : Option (Grid 11) := box17503_0_gram283_leftRows.map Grid.ofRows
private theorem box17503_0_gram283_left_eq : splitChild? row17503Orientation.signs box17503_0_gram283_run0 0 0 1 8 (68951038566423) false = box17503_0_gram283_left := by decide +kernel

private def box17503_0_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram283_run0 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram283_right : Option (Grid 11) := box17503_0_gram283_rightRows.map Grid.ofRows
private theorem box17503_0_gram283_right_eq : splitChild? row17503Orientation.signs box17503_0_gram283_run0 0 0 1 8 (68951038566423) true = box17503_0_gram283_right := by decide +kernel

private def box17503_0_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram283_left.bind (run row17503Orientation.signs 8 0x1083805282a0a25050a850a2a0818031))).map Grid.toRows)
private def box17503_0_gram284_run0 : Option (Grid 11) := box17503_0_gram284_run0Rows.map Grid.ofRows
private theorem box17503_0_gram284_run0_eq : (box17503_0_gram283_left.bind (run row17503Orientation.signs 8 0x1083805282a0a25050a850a2a0818031)) = box17503_0_gram284_run0 := by decide +kernel

private theorem box17503_0_gram284_run : box17503_0_gram283_left.bind (run row17503Orientation.signs 8 0x1083805282a0a25050a850a2a0818031) = box17503_0_gram284_run0 :=
  box17503_0_gram284_run0_eq

def box17503_0_gram284 : Tree 11 := .close 8 0x1083805282a0a25050a850a2a0818031
private theorem box17503_0_gram284_checked : box17503_0_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram283_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram284_run (by decide +kernel)

private def box17503_0_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram283_right.bind (run row17503Orientation.signs 8 0x87a3a391a940743070a890629231431091849381438184a09184a981408184a0a680918460524081904184a050a8a381a08140818031))).map Grid.toRows)
private def box17503_0_gram285_run0 : Option (Grid 11) := box17503_0_gram285_run0Rows.map Grid.ofRows
private theorem box17503_0_gram285_run0_eq : (box17503_0_gram283_right.bind (run row17503Orientation.signs 8 0x87a3a391a940743070a890629231431091849381438184a09184a981408184a0a680918460524081904184a050a8a381a08140818031)) = box17503_0_gram285_run0 := by decide +kernel

private def box17503_0_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram285_run0.bind (run row17503Orientation.signs 8 0x87a3a391a940743070a890629231431091849381438184a09184a981408184a0a68091846052))).map Grid.toRows)
private def box17503_0_gram285_run8 : Option (Grid 11) := box17503_0_gram285_run8Rows.map Grid.ofRows
private theorem box17503_0_gram285_run8_eq : (box17503_0_gram285_run0.bind (run row17503Orientation.signs 8 0x87a3a391a940743070a890629231431091849381438184a09184a981408184a0a68091846052)) = box17503_0_gram285_run8 := by decide +kernel

private def box17503_0_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram285_run8.bind (run row17503Orientation.signs 8 0x87a3a391a940743070a8906292314310918493814381))).map Grid.toRows)
private def box17503_0_gram285_run16 : Option (Grid 11) := box17503_0_gram285_run16Rows.map Grid.ofRows
private theorem box17503_0_gram285_run16_eq : (box17503_0_gram285_run8.bind (run row17503Orientation.signs 8 0x87a3a391a940743070a8906292314310918493814381)) = box17503_0_gram285_run16 := by decide +kernel

private def box17503_0_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram285_run16.bind (run row17503Orientation.signs 3 0x87a3a391a940))).map Grid.toRows)
private def box17503_0_gram285_run24 : Option (Grid 11) := box17503_0_gram285_run24Rows.map Grid.ofRows
private theorem box17503_0_gram285_run24_eq : (box17503_0_gram285_run16.bind (run row17503Orientation.signs 3 0x87a3a391a940)) = box17503_0_gram285_run24 := by decide +kernel

private theorem box17503_0_gram285_run : box17503_0_gram283_right.bind (run row17503Orientation.signs 27 0x87a3a391a940743070a890629231431091849381438184a09184a981408184a0a680918460524081904184a050a8a381a08140818031) = box17503_0_gram285_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x87a3a391a940743070a890629231431091849381438184a09184a981408184a0a680918460524081904184a050a8a381a08140818031 box17503_0_gram285_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x87a3a391a940743070a890629231431091849381438184a09184a981408184a0a68091846052 box17503_0_gram285_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x87a3a391a940743070a8906292314310918493814381 box17503_0_gram285_run16_eq (box17503_0_gram285_run24_eq)))

private def box17503_0_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram285_run24 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram285_left : Option (Grid 11) := box17503_0_gram285_leftRows.map Grid.ofRows
private theorem box17503_0_gram285_left_eq : splitChild? row17503Orientation.signs box17503_0_gram285_run24 0 0 1 10 (129615691845372) false = box17503_0_gram285_left := by decide +kernel

private def box17503_0_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram285_run24 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram285_right : Option (Grid 11) := box17503_0_gram285_rightRows.map Grid.ofRows
private theorem box17503_0_gram285_right_eq : splitChild? row17503Orientation.signs box17503_0_gram285_run24 0 0 1 10 (129615691845372) true = box17503_0_gram285_right := by decide +kernel

private def box17503_0_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram285_left.bind (run row17503Orientation.signs 8 0xa9719731a921932132a021a021808270a2502150a940723051a870a850a8a3875187a08791a470a49783817350a287a1a081))).map Grid.toRows)
private def box17503_0_gram286_run0 : Option (Grid 11) := box17503_0_gram286_run0Rows.map Grid.ofRows
private theorem box17503_0_gram286_run0_eq : (box17503_0_gram285_left.bind (run row17503Orientation.signs 8 0xa9719731a921932132a021a021808270a2502150a940723051a870a850a8a3875187a08791a470a49783817350a287a1a081)) = box17503_0_gram286_run0 := by decide +kernel

private def box17503_0_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram286_run0.bind (run row17503Orientation.signs 8 0xa9719731a921932132a021a021808270a2502150a940723051a870a850a8a3875187))).map Grid.toRows)
private def box17503_0_gram286_run8 : Option (Grid 11) := box17503_0_gram286_run8Rows.map Grid.ofRows
private theorem box17503_0_gram286_run8_eq : (box17503_0_gram286_run0.bind (run row17503Orientation.signs 8 0xa9719731a921932132a021a021808270a2502150a940723051a870a850a8a3875187)) = box17503_0_gram286_run8 := by decide +kernel

private def box17503_0_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram286_run8.bind (run row17503Orientation.signs 8 0xa9719731a921932132a021a021808270a250))).map Grid.toRows)
private def box17503_0_gram286_run16 : Option (Grid 11) := box17503_0_gram286_run16Rows.map Grid.ofRows
private theorem box17503_0_gram286_run16_eq : (box17503_0_gram286_run8.bind (run row17503Orientation.signs 8 0xa9719731a921932132a021a021808270a250)) = box17503_0_gram286_run16 := by decide +kernel

private def box17503_0_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram286_run16.bind (run row17503Orientation.signs 1 0xa971))).map Grid.toRows)
private def box17503_0_gram286_run24 : Option (Grid 11) := box17503_0_gram286_run24Rows.map Grid.ofRows
private theorem box17503_0_gram286_run24_eq : (box17503_0_gram286_run16.bind (run row17503Orientation.signs 1 0xa971)) = box17503_0_gram286_run24 := by decide +kernel

private theorem box17503_0_gram286_run : box17503_0_gram285_left.bind (run row17503Orientation.signs 25 0xa9719731a921932132a021a021808270a2502150a940723051a870a850a8a3875187a08791a470a49783817350a287a1a081) = box17503_0_gram286_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa9719731a921932132a021a021808270a2502150a940723051a870a850a8a3875187a08791a470a49783817350a287a1a081 box17503_0_gram286_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa9719731a921932132a021a021808270a2502150a940723051a870a850a8a3875187 box17503_0_gram286_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa9719731a921932132a021a021808270a250 box17503_0_gram286_run16_eq (box17503_0_gram286_run24_eq)))

def box17503_0_gram286 : Tree 11 := .close 25 0xa9719731a921932132a021a021808270a2502150a940723051a870a850a8a3875187a08791a470a49783817350a287a1a081
private theorem box17503_0_gram286_checked : box17503_0_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram285_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram286_run (by decide +kernel)

private def box17503_0_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram285_right.bind (run row17503Orientation.signs 8 0x907690846084605297a1978184a06480a94050a864a771a487a374a1a381a341a041))).map Grid.toRows)
private def box17503_0_gram287_run0 : Option (Grid 11) := box17503_0_gram287_run0Rows.map Grid.ofRows
private theorem box17503_0_gram287_run0_eq : (box17503_0_gram285_right.bind (run row17503Orientation.signs 8 0x907690846084605297a1978184a06480a94050a864a771a487a374a1a381a341a041)) = box17503_0_gram287_run0 := by decide +kernel

private def box17503_0_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram287_run0.bind (run row17503Orientation.signs 8 0x907690846084605297a1978184a06480a940))).map Grid.toRows)
private def box17503_0_gram287_run8 : Option (Grid 11) := box17503_0_gram287_run8Rows.map Grid.ofRows
private theorem box17503_0_gram287_run8_eq : (box17503_0_gram287_run0.bind (run row17503Orientation.signs 8 0x907690846084605297a1978184a06480a940)) = box17503_0_gram287_run8 := by decide +kernel

private def box17503_0_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram287_run8.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_0_gram287_run16 : Option (Grid 11) := box17503_0_gram287_run16Rows.map Grid.ofRows
private theorem box17503_0_gram287_run16_eq : (box17503_0_gram287_run8.bind (run row17503Orientation.signs 1 0x9076)) = box17503_0_gram287_run16 := by decide +kernel

private theorem box17503_0_gram287_run : box17503_0_gram285_right.bind (run row17503Orientation.signs 17 0x907690846084605297a1978184a06480a94050a864a771a487a374a1a381a341a041) = box17503_0_gram287_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x907690846084605297a1978184a06480a94050a864a771a487a374a1a381a341a041 box17503_0_gram287_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x907690846084605297a1978184a06480a940 box17503_0_gram287_run8_eq (box17503_0_gram287_run16_eq))

def box17503_0_gram287 : Tree 11 := .close 17 0x907690846084605297a1978184a06480a94050a864a771a487a374a1a381a341a041
private theorem box17503_0_gram287_checked : box17503_0_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram285_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram287_run (by decide +kernel)

def box17503_0_gram285 : Tree 11 := .split 27 0x87a3a391a940743070a890629231431091849381438184a09184a981408184a0a680918460524081904184a050a8a381a08140818031 1 10 (129615691845372) box17503_0_gram286 box17503_0_gram287
private theorem box17503_0_gram285_checked : box17503_0_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram283_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram285_run box17503_0_gram285_left_eq box17503_0_gram285_right_eq box17503_0_gram286_checked box17503_0_gram287_checked

def box17503_0_gram283 : Tree 11 := .split 1 0xa041 1 8 (68951038566423) box17503_0_gram284 box17503_0_gram285
private theorem box17503_0_gram283_checked : box17503_0_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram279_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram283_run box17503_0_gram283_left_eq box17503_0_gram283_right_eq box17503_0_gram284_checked box17503_0_gram285_checked

def box17503_0_gram279 : Tree 11 := .split 0 0x0 8 10 (-116609310415178) box17503_0_gram280 box17503_0_gram283
private theorem box17503_0_gram279_checked : box17503_0_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram273_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram279_run box17503_0_gram279_left_eq box17503_0_gram279_right_eq box17503_0_gram280_checked box17503_0_gram283_checked

def box17503_0_gram273 : Tree 11 := .split 1 0x8031 1 10 (116609310415177) box17503_0_gram274 box17503_0_gram279
private theorem box17503_0_gram273_checked : box17503_0_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram271_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram273_run box17503_0_gram273_left_eq box17503_0_gram273_right_eq box17503_0_gram274_checked box17503_0_gram279_checked

def box17503_0_gram271 : Tree 11 := .split 0 0x0 1 8 (43811726480438) box17503_0_gram272 box17503_0_gram273
private theorem box17503_0_gram271_checked : box17503_0_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram249_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram271_run box17503_0_gram271_left_eq box17503_0_gram271_right_eq box17503_0_gram272_checked box17503_0_gram273_checked

def box17503_0_gram249 : Tree 11 := .split 0 0x0 8 10 (-142622073275568) box17503_0_gram250 box17503_0_gram271
theorem box17503_0_gram249_checked : box17503_0_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram248_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram249_run box17503_0_gram249_left_eq box17503_0_gram249_right_eq box17503_0_gram250_checked box17503_0_gram271_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
