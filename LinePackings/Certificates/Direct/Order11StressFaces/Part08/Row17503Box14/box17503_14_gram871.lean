module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram871_run : box17503_14_gram870_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram870_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram870_left

private def box17503_14_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram870_left 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram871_left : Option (Grid 11) := box17503_14_gram871_leftRows.map Grid.ofRows
private theorem box17503_14_gram871_left_eq : splitChild? row17503Orientation.signs box17503_14_gram870_left 0 0 8 10 (-126695877778564) false = box17503_14_gram871_left := by decide +kernel

private def box17503_14_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram870_left 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram871_right : Option (Grid 11) := box17503_14_gram871_rightRows.map Grid.ofRows
private theorem box17503_14_gram871_right_eq : splitChild? row17503Orientation.signs box17503_14_gram870_left 0 0 8 10 (-126695877778564) true = box17503_14_gram871_right := by decide +kernel

private def box17503_14_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram871_left.bind (run row17503Orientation.signs 6 0x9041408182a5a28591a484a1))).map Grid.toRows)
private def box17503_14_gram872_run0 : Option (Grid 11) := box17503_14_gram872_run0Rows.map Grid.ofRows
private theorem box17503_14_gram872_run0_eq : (box17503_14_gram871_left.bind (run row17503Orientation.signs 6 0x9041408182a5a28591a484a1)) = box17503_14_gram872_run0 := by decide +kernel

private theorem box17503_14_gram872_run : box17503_14_gram871_left.bind (run row17503Orientation.signs 6 0x9041408182a5a28591a484a1) = box17503_14_gram872_run0 :=
  box17503_14_gram872_run0_eq

private def box17503_14_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram872_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram872_left : Option (Grid 11) := box17503_14_gram872_leftRows.map Grid.ofRows
private theorem box17503_14_gram872_left_eq : splitChild? row17503Orientation.signs box17503_14_gram872_run0 0 0 1 8 (80881412316146) false = box17503_14_gram872_left := by decide +kernel

private def box17503_14_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram872_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram872_right : Option (Grid 11) := box17503_14_gram872_rightRows.map Grid.ofRows
private theorem box17503_14_gram872_right_eq : splitChild? row17503Orientation.signs box17503_14_gram872_run0 0 0 1 8 (80881412316146) true = box17503_14_gram872_right := by decide +kernel

private def box17503_14_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram872_left.bind (run row17503Orientation.signs 8 0xa980421090814081218091a4a9818031))).map Grid.toRows)
private def box17503_14_gram873_run0 : Option (Grid 11) := box17503_14_gram873_run0Rows.map Grid.ofRows
private theorem box17503_14_gram873_run0_eq : (box17503_14_gram872_left.bind (run row17503Orientation.signs 8 0xa980421090814081218091a4a9818031)) = box17503_14_gram873_run0 := by decide +kernel

private theorem box17503_14_gram873_run : box17503_14_gram872_left.bind (run row17503Orientation.signs 8 0xa980421090814081218091a4a9818031) = box17503_14_gram873_run0 :=
  box17503_14_gram873_run0_eq

private def box17503_14_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram873_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram873_left : Option (Grid 11) := box17503_14_gram873_leftRows.map Grid.ofRows
private theorem box17503_14_gram873_left_eq : splitChild? row17503Orientation.signs box17503_14_gram873_run0 0 0 1 10 (163680793849423) false = box17503_14_gram873_left := by decide +kernel

private def box17503_14_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram873_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram873_right : Option (Grid 11) := box17503_14_gram873_rightRows.map Grid.ofRows
private theorem box17503_14_gram873_right_eq : splitChild? row17503Orientation.signs box17503_14_gram873_run0 0 0 1 10 (163680793849423) true = box17503_14_gram873_right := by decide +kernel

private def box17503_14_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram873_left.bind (run row17503Orientation.signs 8 0xa194a1848490a980918090a2905292a14081a28584a082a0a285408184a082a0958050a8a081a041))).map Grid.toRows)
private def box17503_14_gram874_run0 : Option (Grid 11) := box17503_14_gram874_run0Rows.map Grid.ofRows
private theorem box17503_14_gram874_run0_eq : (box17503_14_gram873_left.bind (run row17503Orientation.signs 8 0xa194a1848490a980918090a2905292a14081a28584a082a0a285408184a082a0958050a8a081a041)) = box17503_14_gram874_run0 := by decide +kernel

private def box17503_14_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram874_run0.bind (run row17503Orientation.signs 8 0xa194a1848490a980918090a2905292a14081a28584a082a0))).map Grid.toRows)
private def box17503_14_gram874_run8 : Option (Grid 11) := box17503_14_gram874_run8Rows.map Grid.ofRows
private theorem box17503_14_gram874_run8_eq : (box17503_14_gram874_run0.bind (run row17503Orientation.signs 8 0xa194a1848490a980918090a2905292a14081a28584a082a0)) = box17503_14_gram874_run8 := by decide +kernel

private def box17503_14_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram874_run8.bind (run row17503Orientation.signs 4 0xa194a1848490a980))).map Grid.toRows)
private def box17503_14_gram874_run16 : Option (Grid 11) := box17503_14_gram874_run16Rows.map Grid.ofRows
private theorem box17503_14_gram874_run16_eq : (box17503_14_gram874_run8.bind (run row17503Orientation.signs 4 0xa194a1848490a980)) = box17503_14_gram874_run16 := by decide +kernel

private theorem box17503_14_gram874_run : box17503_14_gram873_left.bind (run row17503Orientation.signs 20 0xa194a1848490a980918090a2905292a14081a28584a082a0a285408184a082a0958050a8a081a041) = box17503_14_gram874_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa194a1848490a980918090a2905292a14081a28584a082a0a285408184a082a0958050a8a081a041 box17503_14_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa194a1848490a980918090a2905292a14081a28584a082a0 box17503_14_gram874_run8_eq (box17503_14_gram874_run16_eq))

def box17503_14_gram874 : Tree 11 := .close 20 0xa194a1848490a980918090a2905292a14081a28584a082a0a285408184a082a0958050a8a081a041
private theorem box17503_14_gram874_checked : box17503_14_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram873_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram874_run (by decide +kernel)

private def box17503_14_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram873_right.bind (run row17503Orientation.signs 8 0x905292a191a491a2a980a28582a095802180a2856052908182a050a8a28591a48254a081a04142804281408184a142a1))).map Grid.toRows)
private def box17503_14_gram875_run0 : Option (Grid 11) := box17503_14_gram875_run0Rows.map Grid.ofRows
private theorem box17503_14_gram875_run0_eq : (box17503_14_gram873_right.bind (run row17503Orientation.signs 8 0x905292a191a491a2a980a28582a095802180a2856052908182a050a8a28591a48254a081a04142804281408184a142a1)) = box17503_14_gram875_run0 := by decide +kernel

private def box17503_14_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram875_run0.bind (run row17503Orientation.signs 8 0x905292a191a491a2a980a28582a095802180a2856052908182a050a8a28591a4))).map Grid.toRows)
private def box17503_14_gram875_run8 : Option (Grid 11) := box17503_14_gram875_run8Rows.map Grid.ofRows
private theorem box17503_14_gram875_run8_eq : (box17503_14_gram875_run0.bind (run row17503Orientation.signs 8 0x905292a191a491a2a980a28582a095802180a2856052908182a050a8a28591a4)) = box17503_14_gram875_run8 := by decide +kernel

private def box17503_14_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram875_run8.bind (run row17503Orientation.signs 8 0x905292a191a491a2a980a28582a09580))).map Grid.toRows)
private def box17503_14_gram875_run16 : Option (Grid 11) := box17503_14_gram875_run16Rows.map Grid.ofRows
private theorem box17503_14_gram875_run16_eq : (box17503_14_gram875_run8.bind (run row17503Orientation.signs 8 0x905292a191a491a2a980a28582a09580)) = box17503_14_gram875_run16 := by decide +kernel

private theorem box17503_14_gram875_run : box17503_14_gram873_right.bind (run row17503Orientation.signs 24 0x905292a191a491a2a980a28582a095802180a2856052908182a050a8a28591a48254a081a04142804281408184a142a1) = box17503_14_gram875_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292a191a491a2a980a28582a095802180a2856052908182a050a8a28591a48254a081a04142804281408184a142a1 box17503_14_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a191a491a2a980a28582a095802180a2856052908182a050a8a28591a4 box17503_14_gram875_run8_eq (box17503_14_gram875_run16_eq))

private def box17503_14_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram875_run16 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram875_left : Option (Grid 11) := box17503_14_gram875_leftRows.map Grid.ofRows
private theorem box17503_14_gram875_left_eq : splitChild? row17503Orientation.signs box17503_14_gram875_run16 0 0 8 10 (-139024183135517) false = box17503_14_gram875_left := by decide +kernel

private def box17503_14_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram875_run16 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram875_right : Option (Grid 11) := box17503_14_gram875_rightRows.map Grid.ofRows
private theorem box17503_14_gram875_right_eq : splitChild? row17503Orientation.signs box17503_14_gram875_run16 0 0 8 10 (-139024183135517) true = box17503_14_gram875_right := by decide +kernel

private def box17503_14_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram875_left.bind (run row17503Orientation.signs 8 0x829192818261862191806180218082406130842042966194609491a290a260526480218050a886a782a5a28591a487a1408184a0a980))).map Grid.toRows)
private def box17503_14_gram876_run0 : Option (Grid 11) := box17503_14_gram876_run0Rows.map Grid.ofRows
private theorem box17503_14_gram876_run0_eq : (box17503_14_gram875_left.bind (run row17503Orientation.signs 8 0x829192818261862191806180218082406130842042966194609491a290a260526480218050a886a782a5a28591a487a1408184a0a980)) = box17503_14_gram876_run0 := by decide +kernel

private def box17503_14_gram876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram876_run0.bind (run row17503Orientation.signs 8 0x829192818261862191806180218082406130842042966194609491a290a260526480218050a8))).map Grid.toRows)
private def box17503_14_gram876_run8 : Option (Grid 11) := box17503_14_gram876_run8Rows.map Grid.ofRows
private theorem box17503_14_gram876_run8_eq : (box17503_14_gram876_run0.bind (run row17503Orientation.signs 8 0x829192818261862191806180218082406130842042966194609491a290a260526480218050a8)) = box17503_14_gram876_run8 := by decide +kernel

private def box17503_14_gram876_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram876_run8.bind (run row17503Orientation.signs 8 0x82919281826186219180618021808240613084204296))).map Grid.toRows)
private def box17503_14_gram876_run16 : Option (Grid 11) := box17503_14_gram876_run16Rows.map Grid.ofRows
private theorem box17503_14_gram876_run16_eq : (box17503_14_gram876_run8.bind (run row17503Orientation.signs 8 0x82919281826186219180618021808240613084204296)) = box17503_14_gram876_run16 := by decide +kernel

private def box17503_14_gram876_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram876_run16.bind (run row17503Orientation.signs 3 0x829192818261))).map Grid.toRows)
private def box17503_14_gram876_run24 : Option (Grid 11) := box17503_14_gram876_run24Rows.map Grid.ofRows
private theorem box17503_14_gram876_run24_eq : (box17503_14_gram876_run16.bind (run row17503Orientation.signs 3 0x829192818261)) = box17503_14_gram876_run24 := by decide +kernel

private theorem box17503_14_gram876_run : box17503_14_gram875_left.bind (run row17503Orientation.signs 27 0x829192818261862191806180218082406130842042966194609491a290a260526480218050a886a782a5a28591a487a1408184a0a980) = box17503_14_gram876_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x829192818261862191806180218082406130842042966194609491a290a260526480218050a886a782a5a28591a487a1408184a0a980 box17503_14_gram876_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x829192818261862191806180218082406130842042966194609491a290a260526480218050a8 box17503_14_gram876_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x82919281826186219180618021808240613084204296 box17503_14_gram876_run16_eq (box17503_14_gram876_run24_eq)))

def box17503_14_gram876 : Tree 11 := .close 27 0x829192818261862191806180218082406130842042966194609491a290a260526480218050a886a782a5a28591a487a1408184a0a980
private theorem box17503_14_gram876_checked : box17503_14_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram875_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram876_run (by decide +kernel)

private def box17503_14_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram875_right.bind (run row17503Orientation.signs 8 0x862082a9a285608486924081a94192a082a084909180a94090a2a081))).map Grid.toRows)
private def box17503_14_gram877_run0 : Option (Grid 11) := box17503_14_gram877_run0Rows.map Grid.ofRows
private theorem box17503_14_gram877_run0_eq : (box17503_14_gram875_right.bind (run row17503Orientation.signs 8 0x862082a9a285608486924081a94192a082a084909180a94090a2a081)) = box17503_14_gram877_run0 := by decide +kernel

private def box17503_14_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram877_run0.bind (run row17503Orientation.signs 6 0x862082a9a285608486924081))).map Grid.toRows)
private def box17503_14_gram877_run8 : Option (Grid 11) := box17503_14_gram877_run8Rows.map Grid.ofRows
private theorem box17503_14_gram877_run8_eq : (box17503_14_gram877_run0.bind (run row17503Orientation.signs 6 0x862082a9a285608486924081)) = box17503_14_gram877_run8 := by decide +kernel

private theorem box17503_14_gram877_run : box17503_14_gram875_right.bind (run row17503Orientation.signs 14 0x862082a9a285608486924081a94192a082a084909180a94090a2a081) = box17503_14_gram877_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x862082a9a285608486924081a94192a082a084909180a94090a2a081 box17503_14_gram877_run0_eq (box17503_14_gram877_run8_eq)

def box17503_14_gram877 : Tree 11 := .close 14 0x862082a9a285608486924081a94192a082a084909180a94090a2a081
private theorem box17503_14_gram877_checked : box17503_14_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram875_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram877_run (by decide +kernel)

def box17503_14_gram875 : Tree 11 := .split 24 0x905292a191a491a2a980a28582a095802180a2856052908182a050a8a28591a48254a081a04142804281408184a142a1 8 10 (-139024183135517) box17503_14_gram876 box17503_14_gram877
private theorem box17503_14_gram875_checked : box17503_14_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram873_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram875_run box17503_14_gram875_left_eq box17503_14_gram875_right_eq box17503_14_gram876_checked box17503_14_gram877_checked

def box17503_14_gram873 : Tree 11 := .split 8 0xa980421090814081218091a4a9818031 1 10 (163680793849423) box17503_14_gram874 box17503_14_gram875
private theorem box17503_14_gram873_checked : box17503_14_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram872_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram873_run box17503_14_gram873_left_eq box17503_14_gram873_right_eq box17503_14_gram874_checked box17503_14_gram875_checked

private def box17503_14_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram872_right.bind (run row17503Orientation.signs 6 0x8490908191a891a4a9818031))).map Grid.toRows)
private def box17503_14_gram878_run0 : Option (Grid 11) := box17503_14_gram878_run0Rows.map Grid.ofRows
private theorem box17503_14_gram878_run0_eq : (box17503_14_gram872_right.bind (run row17503Orientation.signs 6 0x8490908191a891a4a9818031)) = box17503_14_gram878_run0 := by decide +kernel

private theorem box17503_14_gram878_run : box17503_14_gram872_right.bind (run row17503Orientation.signs 6 0x8490908191a891a4a9818031) = box17503_14_gram878_run0 :=
  box17503_14_gram878_run0_eq

private def box17503_14_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram878_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram878_left : Option (Grid 11) := box17503_14_gram878_leftRows.map Grid.ofRows
private theorem box17503_14_gram878_left_eq : splitChild? row17503Orientation.signs box17503_14_gram878_run0 0 0 1 10 (163680793849423) false = box17503_14_gram878_left := by decide +kernel

private def box17503_14_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram878_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram878_right : Option (Grid 11) := box17503_14_gram878_rightRows.map Grid.ofRows
private theorem box17503_14_gram878_right_eq : splitChild? row17503Orientation.signs box17503_14_gram878_run0 0 0 1 10 (163680793849423) true = box17503_14_gram878_right := by decide +kernel

private def box17503_14_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram878_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_14_gram879_run0 : Option (Grid 11) := box17503_14_gram879_run0Rows.map Grid.ofRows
private theorem box17503_14_gram879_run0_eq : (box17503_14_gram878_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_14_gram879_run0 := by decide +kernel

private theorem box17503_14_gram879_run : box17503_14_gram878_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_14_gram879_run0 :=
  box17503_14_gram879_run0_eq

private def box17503_14_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram879_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram879_left : Option (Grid 11) := box17503_14_gram879_leftRows.map Grid.ofRows
private theorem box17503_14_gram879_left_eq : splitChild? row17503Orientation.signs box17503_14_gram879_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram879_left := by decide +kernel

private def box17503_14_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram879_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram879_right : Option (Grid 11) := box17503_14_gram879_rightRows.map Grid.ofRows
private theorem box17503_14_gram879_right_eq : splitChild? row17503Orientation.signs box17503_14_gram879_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram879_right := by decide +kernel

private def box17503_14_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram879_left.bind (run row17503Orientation.signs 8 0xa4214296a2856482867121808240429661946480428042818671612042106194605292a1218064a991a850a882a5718387a184a1a081a980))).map Grid.toRows)
private def box17503_14_gram880_run0 : Option (Grid 11) := box17503_14_gram880_run0Rows.map Grid.ofRows
private theorem box17503_14_gram880_run0_eq : (box17503_14_gram879_left.bind (run row17503Orientation.signs 8 0xa4214296a2856482867121808240429661946480428042818671612042106194605292a1218064a991a850a882a5718387a184a1a081a980)) = box17503_14_gram880_run0 := by decide +kernel

private def box17503_14_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram880_run0.bind (run row17503Orientation.signs 8 0xa4214296a2856482867121808240429661946480428042818671612042106194605292a1218064a9))).map Grid.toRows)
private def box17503_14_gram880_run8 : Option (Grid 11) := box17503_14_gram880_run8Rows.map Grid.ofRows
private theorem box17503_14_gram880_run8_eq : (box17503_14_gram880_run0.bind (run row17503Orientation.signs 8 0xa4214296a2856482867121808240429661946480428042818671612042106194605292a1218064a9)) = box17503_14_gram880_run8 := by decide +kernel

private def box17503_14_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram880_run8.bind (run row17503Orientation.signs 8 0xa4214296a285648286712180824042966194648042804281))).map Grid.toRows)
private def box17503_14_gram880_run16 : Option (Grid 11) := box17503_14_gram880_run16Rows.map Grid.ofRows
private theorem box17503_14_gram880_run16_eq : (box17503_14_gram880_run8.bind (run row17503Orientation.signs 8 0xa4214296a285648286712180824042966194648042804281)) = box17503_14_gram880_run16 := by decide +kernel

private def box17503_14_gram880_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram880_run16.bind (run row17503Orientation.signs 4 0xa4214296a2856482))).map Grid.toRows)
private def box17503_14_gram880_run24 : Option (Grid 11) := box17503_14_gram880_run24Rows.map Grid.ofRows
private theorem box17503_14_gram880_run24_eq : (box17503_14_gram880_run16.bind (run row17503Orientation.signs 4 0xa4214296a2856482)) = box17503_14_gram880_run24 := by decide +kernel

private theorem box17503_14_gram880_run : box17503_14_gram879_left.bind (run row17503Orientation.signs 28 0xa4214296a2856482867121808240429661946480428042818671612042106194605292a1218064a991a850a882a5718387a184a1a081a980) = box17503_14_gram880_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa4214296a2856482867121808240429661946480428042818671612042106194605292a1218064a991a850a882a5718387a184a1a081a980 box17503_14_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa4214296a2856482867121808240429661946480428042818671612042106194605292a1218064a9 box17503_14_gram880_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa4214296a285648286712180824042966194648042804281 box17503_14_gram880_run16_eq (box17503_14_gram880_run24_eq)))

def box17503_14_gram880 : Tree 11 := .close 28 0xa4214296a2856482867121808240429661946480428042818671612042106194605292a1218064a991a850a882a5718387a184a1a081a980
private theorem box17503_14_gram880_checked : box17503_14_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram879_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram880_run (by decide +kernel)

private def box17503_14_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram879_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081))).map Grid.toRows)
private def box17503_14_gram881_run0 : Option (Grid 11) := box17503_14_gram881_run0Rows.map Grid.ofRows
private theorem box17503_14_gram881_run0_eq : (box17503_14_gram879_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081)) = box17503_14_gram881_run0 := by decide +kernel

private theorem box17503_14_gram881_run : box17503_14_gram879_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081) = box17503_14_gram881_run0 :=
  box17503_14_gram881_run0_eq

private def box17503_14_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram881_run0 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram881_left : Option (Grid 11) := box17503_14_gram881_leftRows.map Grid.ofRows
private theorem box17503_14_gram881_left_eq : splitChild? row17503Orientation.signs box17503_14_gram881_run0 0 0 1 8 (92859842076559) false = box17503_14_gram881_left := by decide +kernel

private def box17503_14_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram881_run0 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram881_right : Option (Grid 11) := box17503_14_gram881_rightRows.map Grid.ofRows
private theorem box17503_14_gram881_right_eq : splitChild? row17503Orientation.signs box17503_14_gram881_run0 0 0 1 8 (92859842076559) true = box17503_14_gram881_right := by decide +kernel

private def box17503_14_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram881_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a28591a484a082a0a98095802180a081908140818031))).map Grid.toRows)
private def box17503_14_gram882_run0 : Option (Grid 11) := box17503_14_gram882_run0Rows.map Grid.ofRows
private theorem box17503_14_gram882_run0_eq : (box17503_14_gram881_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a28591a484a082a0a98095802180a081908140818031)) = box17503_14_gram882_run0 := by decide +kernel

private def box17503_14_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram882_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a28591a484a0))).map Grid.toRows)
private def box17503_14_gram882_run8 : Option (Grid 11) := box17503_14_gram882_run8Rows.map Grid.ofRows
private theorem box17503_14_gram882_run8_eq : (box17503_14_gram882_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a28591a484a0)) = box17503_14_gram882_run8 := by decide +kernel

private def box17503_14_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram882_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram882_run16 : Option (Grid 11) := box17503_14_gram882_run16Rows.map Grid.ofRows
private theorem box17503_14_gram882_run16_eq : (box17503_14_gram882_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram882_run16 := by decide +kernel

private theorem box17503_14_gram882_run : box17503_14_gram881_left.bind (run row17503Orientation.signs 17 0x809490a2a092905292a19081a28591a484a082a0a98095802180a081908140818031) = box17503_14_gram882_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2a092905292a19081a28591a484a082a0a98095802180a081908140818031 box17503_14_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a092905292a19081a28591a484a0 box17503_14_gram882_run8_eq (box17503_14_gram882_run16_eq))

def box17503_14_gram882 : Tree 11 := .close 17 0x809490a2a092905292a19081a28591a484a082a0a98095802180a081908140818031
private theorem box17503_14_gram882_checked : box17503_14_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram881_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram882_run (by decide +kernel)

private def box17503_14_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram881_right.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a142814081a25182a042a0a98064802180215051a850a886a751a487a184a1a08140818031))).map Grid.toRows)
private def box17503_14_gram883_run0 : Option (Grid 11) := box17503_14_gram883_run0Rows.map Grid.ofRows
private theorem box17503_14_gram883_run0_eq : (box17503_14_gram881_right.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a142814081a25182a042a0a98064802180215051a850a886a751a487a184a1a08140818031)) = box17503_14_gram883_run0 := by decide +kernel

private def box17503_14_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram883_run0.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a142814081a25182a042a0a98064802180215051a8))).map Grid.toRows)
private def box17503_14_gram883_run8 : Option (Grid 11) := box17503_14_gram883_run8Rows.map Grid.ofRows
private theorem box17503_14_gram883_run8_eq : (box17503_14_gram883_run0.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a142814081a25182a042a0a98064802180215051a8)) = box17503_14_gram883_run8 := by decide +kernel

private def box17503_14_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram883_run8.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a142814081))).map Grid.toRows)
private def box17503_14_gram883_run16 : Option (Grid 11) := box17503_14_gram883_run16Rows.map Grid.ofRows
private theorem box17503_14_gram883_run16_eq : (box17503_14_gram883_run8.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a142814081)) = box17503_14_gram883_run16 := by decide +kernel

private def box17503_14_gram883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram883_run16.bind (run row17503Orientation.signs 1 0xa142))).map Grid.toRows)
private def box17503_14_gram883_run24 : Option (Grid 11) := box17503_14_gram883_run24Rows.map Grid.ofRows
private theorem box17503_14_gram883_run24_eq : (box17503_14_gram883_run16.bind (run row17503Orientation.signs 1 0xa142)) = box17503_14_gram883_run24 := by decide +kernel

private theorem box17503_14_gram883_run : box17503_14_gram881_right.bind (run row17503Orientation.signs 25 0xa1422180824084204296a28592a142814081a25182a042a0a98064802180215051a850a886a751a487a184a1a08140818031) = box17503_14_gram883_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa1422180824084204296a28592a142814081a25182a042a0a98064802180215051a850a886a751a487a184a1a08140818031 box17503_14_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa1422180824084204296a28592a142814081a25182a042a0a98064802180215051a8 box17503_14_gram883_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa1422180824084204296a28592a142814081 box17503_14_gram883_run16_eq (box17503_14_gram883_run24_eq)))

def box17503_14_gram883 : Tree 11 := .close 25 0xa1422180824084204296a28592a142814081a25182a042a0a98064802180215051a850a886a751a487a184a1a08140818031
private theorem box17503_14_gram883_checked : box17503_14_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram881_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram883_run (by decide +kernel)

def box17503_14_gram881 : Tree 11 := .split 4 0x605250a884a1a081 1 8 (92859842076559) box17503_14_gram882 box17503_14_gram883
private theorem box17503_14_gram881_checked : box17503_14_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram879_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram881_run box17503_14_gram881_left_eq box17503_14_gram881_right_eq box17503_14_gram882_checked box17503_14_gram883_checked

def box17503_14_gram879 : Tree 11 := .split 3 0xa041408184a1 8 10 (-139024183135517) box17503_14_gram880 box17503_14_gram881
private theorem box17503_14_gram879_checked : box17503_14_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram878_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram879_run box17503_14_gram879_left_eq box17503_14_gram879_right_eq box17503_14_gram880_checked box17503_14_gram881_checked

private def box17503_14_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram878_right.bind (run row17503Orientation.signs 8 0x91a440818490a980908191a4a980718387a184a1a081a031))).map Grid.toRows)
private def box17503_14_gram884_run0 : Option (Grid 11) := box17503_14_gram884_run0Rows.map Grid.ofRows
private theorem box17503_14_gram884_run0_eq : (box17503_14_gram878_right.bind (run row17503Orientation.signs 8 0x91a440818490a980908191a4a980718387a184a1a081a031)) = box17503_14_gram884_run0 := by decide +kernel

private def box17503_14_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram884_run0.bind (run row17503Orientation.signs 4 0x91a440818490a980))).map Grid.toRows)
private def box17503_14_gram884_run8 : Option (Grid 11) := box17503_14_gram884_run8Rows.map Grid.ofRows
private theorem box17503_14_gram884_run8_eq : (box17503_14_gram884_run0.bind (run row17503Orientation.signs 4 0x91a440818490a980)) = box17503_14_gram884_run8 := by decide +kernel

private theorem box17503_14_gram884_run : box17503_14_gram878_right.bind (run row17503Orientation.signs 12 0x91a440818490a980908191a4a980718387a184a1a081a031) = box17503_14_gram884_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a440818490a980908191a4a980718387a184a1a081a031 box17503_14_gram884_run0_eq (box17503_14_gram884_run8_eq)

private def box17503_14_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram884_run8 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram884_left : Option (Grid 11) := box17503_14_gram884_leftRows.map Grid.ofRows
private theorem box17503_14_gram884_left_eq : splitChild? row17503Orientation.signs box17503_14_gram884_run8 0 0 8 10 (-139024183135517) false = box17503_14_gram884_left := by decide +kernel

private def box17503_14_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram884_run8 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram884_right : Option (Grid 11) := box17503_14_gram884_rightRows.map Grid.ofRows
private theorem box17503_14_gram884_right_eq : splitChild? row17503Orientation.signs box17503_14_gram884_run8 0 0 8 10 (-139024183135517) true = box17503_14_gram884_right := by decide +kernel

private def box17503_14_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram884_left.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946084605292a1428142a06480218091a850a8a09886a782a5a28587a184a1a081))).map Grid.toRows)
private def box17503_14_gram885_run0 : Option (Grid 11) := box17503_14_gram885_run0Rows.map Grid.ofRows
private theorem box17503_14_gram885_run0_eq : (box17503_14_gram884_left.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946084605292a1428142a06480218091a850a8a09886a782a5a28587a184a1a081)) = box17503_14_gram885_run0 := by decide +kernel

private def box17503_14_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram885_run0.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946084605292a1428142a06480218091a8))).map Grid.toRows)
private def box17503_14_gram885_run8 : Option (Grid 11) := box17503_14_gram885_run8Rows.map Grid.ofRows
private theorem box17503_14_gram885_run8_eq : (box17503_14_gram885_run0.bind (run row17503Orientation.signs 8 0x86216180218082406120429661946084605292a1428142a06480218091a8)) = box17503_14_gram885_run8 := by decide +kernel

private def box17503_14_gram885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram885_run8.bind (run row17503Orientation.signs 7 0x8621618021808240612042966194))).map Grid.toRows)
private def box17503_14_gram885_run16 : Option (Grid 11) := box17503_14_gram885_run16Rows.map Grid.ofRows
private theorem box17503_14_gram885_run16_eq : (box17503_14_gram885_run8.bind (run row17503Orientation.signs 7 0x8621618021808240612042966194)) = box17503_14_gram885_run16 := by decide +kernel

private theorem box17503_14_gram885_run : box17503_14_gram884_left.bind (run row17503Orientation.signs 23 0x86216180218082406120429661946084605292a1428142a06480218091a850a8a09886a782a5a28587a184a1a081) = box17503_14_gram885_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x86216180218082406120429661946084605292a1428142a06480218091a850a8a09886a782a5a28587a184a1a081 box17503_14_gram885_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x86216180218082406120429661946084605292a1428142a06480218091a8 box17503_14_gram885_run8_eq (box17503_14_gram885_run16_eq))

def box17503_14_gram885 : Tree 11 := .close 23 0x86216180218082406120429661946084605292a1428142a06480218091a850a8a09886a782a5a28587a184a1a081
private theorem box17503_14_gram885_checked : box17503_14_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram884_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram885_run (by decide +kernel)

private def box17503_14_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram884_right.bind (run row17503Orientation.signs 8 0x619464806120867161946480605253a891a850a886a7a381))).map Grid.toRows)
private def box17503_14_gram886_run0 : Option (Grid 11) := box17503_14_gram886_run0Rows.map Grid.ofRows
private theorem box17503_14_gram886_run0_eq : (box17503_14_gram884_right.bind (run row17503Orientation.signs 8 0x619464806120867161946480605253a891a850a886a7a381)) = box17503_14_gram886_run0 := by decide +kernel

private def box17503_14_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram886_run0.bind (run row17503Orientation.signs 4 0x6194648061208671))).map Grid.toRows)
private def box17503_14_gram886_run8 : Option (Grid 11) := box17503_14_gram886_run8Rows.map Grid.ofRows
private theorem box17503_14_gram886_run8_eq : (box17503_14_gram886_run0.bind (run row17503Orientation.signs 4 0x6194648061208671)) = box17503_14_gram886_run8 := by decide +kernel

private theorem box17503_14_gram886_run : box17503_14_gram884_right.bind (run row17503Orientation.signs 12 0x619464806120867161946480605253a891a850a886a7a381) = box17503_14_gram886_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x619464806120867161946480605253a891a850a886a7a381 box17503_14_gram886_run0_eq (box17503_14_gram886_run8_eq)

private def box17503_14_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram886_run8 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram886_left : Option (Grid 11) := box17503_14_gram886_leftRows.map Grid.ofRows
private theorem box17503_14_gram886_left_eq : splitChild? row17503Orientation.signs box17503_14_gram886_run8 0 0 1 8 (92859842076559) false = box17503_14_gram886_left := by decide +kernel

private def box17503_14_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram886_run8 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram886_right : Option (Grid 11) := box17503_14_gram886_rightRows.map Grid.ofRows
private theorem box17503_14_gram886_right_eq : splitChild? row17503Orientation.signs box17503_14_gram886_run8 0 0 1 8 (92859842076559) true = box17503_14_gram886_right := by decide +kernel

private def box17503_14_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram886_left.bind (run row17503Orientation.signs 8 0x90626052908192712180652050a860849781a081408186718031))).map Grid.toRows)
private def box17503_14_gram887_run0 : Option (Grid 11) := box17503_14_gram887_run0Rows.map Grid.ofRows
private theorem box17503_14_gram887_run0_eq : (box17503_14_gram886_left.bind (run row17503Orientation.signs 8 0x90626052908192712180652050a860849781a081408186718031)) = box17503_14_gram887_run0 := by decide +kernel

private def box17503_14_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram887_run0.bind (run row17503Orientation.signs 5 0x90626052908192712180))).map Grid.toRows)
private def box17503_14_gram887_run8 : Option (Grid 11) := box17503_14_gram887_run8Rows.map Grid.ofRows
private theorem box17503_14_gram887_run8_eq : (box17503_14_gram887_run0.bind (run row17503Orientation.signs 5 0x90626052908192712180)) = box17503_14_gram887_run8 := by decide +kernel

private theorem box17503_14_gram887_run : box17503_14_gram886_left.bind (run row17503Orientation.signs 13 0x90626052908192712180652050a860849781a081408186718031) = box17503_14_gram887_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90626052908192712180652050a860849781a081408186718031 box17503_14_gram887_run0_eq (box17503_14_gram887_run8_eq)

def box17503_14_gram887 : Tree 11 := .close 13 0x90626052908192712180652050a860849781a081408186718031
private theorem box17503_14_gram887_checked : box17503_14_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram886_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram887_run (by decide +kernel)

private def box17503_14_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram886_right.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652091a851a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_14_gram888_run0 : Option (Grid 11) := box17503_14_gram888_run0Rows.map Grid.ofRows
private theorem box17503_14_gram888_run0_eq : (box17503_14_gram886_right.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652091a851a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031)) = box17503_14_gram888_run0 := by decide +kernel

private def box17503_14_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram888_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652091a851a850a85198a09891a4608495a384a1))).map Grid.toRows)
private def box17503_14_gram888_run8 : Option (Grid 11) := box17503_14_gram888_run8Rows.map Grid.ofRows
private theorem box17503_14_gram888_run8_eq : (box17503_14_gram888_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652091a851a850a85198a09891a4608495a384a1)) = box17503_14_gram888_run8 := by decide +kernel

private def box17503_14_gram888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram888_run8.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652091a8))).map Grid.toRows)
private def box17503_14_gram888_run16 : Option (Grid 11) := box17503_14_gram888_run16Rows.map Grid.ofRows
private theorem box17503_14_gram888_run16_eq : (box17503_14_gram888_run8.bind (run row17503Orientation.signs 8 0x9062605292a19081a25121802150652091a8)) = box17503_14_gram888_run16 := by decide +kernel

private def box17503_14_gram888_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram888_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_14_gram888_run24 : Option (Grid 11) := box17503_14_gram888_run24Rows.map Grid.ofRows
private theorem box17503_14_gram888_run24_eq : (box17503_14_gram888_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_14_gram888_run24 := by decide +kernel

private theorem box17503_14_gram888_run : box17503_14_gram886_right.bind (run row17503Orientation.signs 25 0x9062605292a19081a25121802150652091a851a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031) = box17503_14_gram888_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9062605292a19081a25121802150652091a851a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031 box17503_14_gram888_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9062605292a19081a25121802150652091a851a850a85198a09891a4608495a384a1 box17503_14_gram888_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9062605292a19081a25121802150652091a8 box17503_14_gram888_run16_eq (box17503_14_gram888_run24_eq)))

def box17503_14_gram888 : Tree 11 := .close 25 0x9062605292a19081a25121802150652091a851a850a85198a09891a4608495a384a1a981a3819381a0819081408186718031
private theorem box17503_14_gram888_checked : box17503_14_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram886_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram888_run (by decide +kernel)

def box17503_14_gram886 : Tree 11 := .split 12 0x619464806120867161946480605253a891a850a886a7a381 1 8 (92859842076559) box17503_14_gram887 box17503_14_gram888
private theorem box17503_14_gram886_checked : box17503_14_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram884_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram886_run box17503_14_gram886_left_eq box17503_14_gram886_right_eq box17503_14_gram887_checked box17503_14_gram888_checked

def box17503_14_gram884 : Tree 11 := .split 12 0x91a440818490a980908191a4a980718387a184a1a081a031 8 10 (-139024183135517) box17503_14_gram885 box17503_14_gram886
private theorem box17503_14_gram884_checked : box17503_14_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram878_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram884_run box17503_14_gram884_left_eq box17503_14_gram884_right_eq box17503_14_gram885_checked box17503_14_gram886_checked

def box17503_14_gram878 : Tree 11 := .split 6 0x8490908191a891a4a9818031 1 10 (163680793849423) box17503_14_gram879 box17503_14_gram884
private theorem box17503_14_gram878_checked : box17503_14_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram872_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram878_run box17503_14_gram878_left_eq box17503_14_gram878_right_eq box17503_14_gram879_checked box17503_14_gram884_checked

def box17503_14_gram872 : Tree 11 := .split 6 0x9041408182a5a28591a484a1 1 8 (80881412316146) box17503_14_gram873 box17503_14_gram878
private theorem box17503_14_gram872_checked : box17503_14_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram871_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram872_run box17503_14_gram872_left_eq box17503_14_gram872_right_eq box17503_14_gram873_checked box17503_14_gram878_checked

private theorem box17503_14_gram889_run : box17503_14_gram871_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram871_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram871_right

private def box17503_14_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram871_right 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram889_left : Option (Grid 11) := box17503_14_gram889_leftRows.map Grid.ofRows
private theorem box17503_14_gram889_left_eq : splitChild? row17503Orientation.signs box17503_14_gram871_right 0 0 1 8 (80881412316146) false = box17503_14_gram889_left := by decide +kernel

private def box17503_14_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram871_right 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram889_right : Option (Grid 11) := box17503_14_gram889_rightRows.map Grid.ofRows
private theorem box17503_14_gram889_right_eq : splitChild? row17503Orientation.signs box17503_14_gram871_right 0 0 1 8 (80881412316146) true = box17503_14_gram889_right := by decide +kernel

private def box17503_14_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram889_left.bind (run row17503Orientation.signs 8 0xa0814081a071904191a484a1a981708140818031))).map Grid.toRows)
private def box17503_14_gram890_run0 : Option (Grid 11) := box17503_14_gram890_run0Rows.map Grid.ofRows
private theorem box17503_14_gram890_run0_eq : (box17503_14_gram889_left.bind (run row17503Orientation.signs 8 0xa0814081a071904191a484a1a981708140818031)) = box17503_14_gram890_run0 := by decide +kernel

private def box17503_14_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram890_run0.bind (run row17503Orientation.signs 2 0xa0814081))).map Grid.toRows)
private def box17503_14_gram890_run8 : Option (Grid 11) := box17503_14_gram890_run8Rows.map Grid.ofRows
private theorem box17503_14_gram890_run8_eq : (box17503_14_gram890_run0.bind (run row17503Orientation.signs 2 0xa0814081)) = box17503_14_gram890_run8 := by decide +kernel

private theorem box17503_14_gram890_run : box17503_14_gram889_left.bind (run row17503Orientation.signs 10 0xa0814081a071904191a484a1a981708140818031) = box17503_14_gram890_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0814081a071904191a484a1a981708140818031 box17503_14_gram890_run0_eq (box17503_14_gram890_run8_eq)

private def box17503_14_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram890_run8 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram890_left : Option (Grid 11) := box17503_14_gram890_leftRows.map Grid.ofRows
private theorem box17503_14_gram890_left_eq : splitChild? row17503Orientation.signs box17503_14_gram890_run8 0 0 1 10 (163680793849423) false = box17503_14_gram890_left := by decide +kernel

private def box17503_14_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram890_run8 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram890_right : Option (Grid 11) := box17503_14_gram890_rightRows.map Grid.ofRows
private theorem box17503_14_gram890_right_eq : splitChild? row17503Orientation.signs box17503_14_gram890_run8 0 0 1 10 (163680793849423) true = box17503_14_gram890_right := by decide +kernel

private def box17503_14_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram890_left.bind (run row17503Orientation.signs 4 0x4310408184a0a081))).map Grid.toRows)
private def box17503_14_gram891_run0 : Option (Grid 11) := box17503_14_gram891_run0Rows.map Grid.ofRows
private theorem box17503_14_gram891_run0_eq : (box17503_14_gram890_left.bind (run row17503Orientation.signs 4 0x4310408184a0a081)) = box17503_14_gram891_run0 := by decide +kernel

private theorem box17503_14_gram891_run : box17503_14_gram890_left.bind (run row17503Orientation.signs 4 0x4310408184a0a081) = box17503_14_gram891_run0 :=
  box17503_14_gram891_run0_eq

private def box17503_14_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram891_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram891_left : Option (Grid 11) := box17503_14_gram891_leftRows.map Grid.ofRows
private theorem box17503_14_gram891_left_eq : splitChild? row17503Orientation.signs box17503_14_gram891_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram891_left := by decide +kernel

private def box17503_14_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram891_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram891_right : Option (Grid 11) := box17503_14_gram891_rightRows.map Grid.ofRows
private theorem box17503_14_gram891_right_eq : splitChild? row17503Orientation.signs box17503_14_gram891_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram891_right := by decide +kernel

private def box17503_14_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram891_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a9809580a285908484a082a050a882a5a2859184))).map Grid.toRows)
private def box17503_14_gram892_run0 : Option (Grid 11) := box17503_14_gram892_run0Rows.map Grid.ofRows
private theorem box17503_14_gram892_run0_eq : (box17503_14_gram891_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a9809580a285908484a082a050a882a5a2859184)) = box17503_14_gram892_run0 := by decide +kernel

private def box17503_14_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram892_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a9809580))).map Grid.toRows)
private def box17503_14_gram892_run8 : Option (Grid 11) := box17503_14_gram892_run8Rows.map Grid.ofRows
private theorem box17503_14_gram892_run8_eq : (box17503_14_gram892_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a9809580)) = box17503_14_gram892_run8 := by decide +kernel

private def box17503_14_gram892_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram892_run8.bind (run row17503Orientation.signs 2 0x50a2a092))).map Grid.toRows)
private def box17503_14_gram892_run16 : Option (Grid 11) := box17503_14_gram892_run16Rows.map Grid.ofRows
private theorem box17503_14_gram892_run16_eq : (box17503_14_gram892_run8.bind (run row17503Orientation.signs 2 0x50a2a092)) = box17503_14_gram892_run16 := by decide +kernel

private theorem box17503_14_gram892_run : box17503_14_gram891_left.bind (run row17503Orientation.signs 18 0x50a2a09250929582905292a182a021a0a9809580a285908484a082a050a882a5a2859184) = box17503_14_gram892_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x50a2a09250929582905292a182a021a0a9809580a285908484a082a050a882a5a2859184 box17503_14_gram892_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x50a2a09250929582905292a182a021a0a9809580 box17503_14_gram892_run8_eq (box17503_14_gram892_run16_eq))

def box17503_14_gram892 : Tree 11 := .close 18 0x50a2a09250929582905292a182a021a0a9809580a285908484a082a050a882a5a2859184
private theorem box17503_14_gram892_checked : box17503_14_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram891_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram892_run (by decide +kernel)

private def box17503_14_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram891_right.bind (run row17503Orientation.signs 8 0x421021a94098a285809491849062605260329281923184a082a042a032a021a0a980a31050a8a285938491849084a081408184a082a0))).map Grid.toRows)
private def box17503_14_gram893_run0 : Option (Grid 11) := box17503_14_gram893_run0Rows.map Grid.ofRows
private theorem box17503_14_gram893_run0_eq : (box17503_14_gram891_right.bind (run row17503Orientation.signs 8 0x421021a94098a285809491849062605260329281923184a082a042a032a021a0a980a31050a8a285938491849084a081408184a082a0)) = box17503_14_gram893_run0 := by decide +kernel

private def box17503_14_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram893_run0.bind (run row17503Orientation.signs 8 0x421021a94098a285809491849062605260329281923184a082a042a032a021a0a980a31050a8))).map Grid.toRows)
private def box17503_14_gram893_run8 : Option (Grid 11) := box17503_14_gram893_run8Rows.map Grid.ofRows
private theorem box17503_14_gram893_run8_eq : (box17503_14_gram893_run0.bind (run row17503Orientation.signs 8 0x421021a94098a285809491849062605260329281923184a082a042a032a021a0a980a31050a8)) = box17503_14_gram893_run8 := by decide +kernel

private def box17503_14_gram893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram893_run8.bind (run row17503Orientation.signs 8 0x421021a94098a2858094918490626052603292819231))).map Grid.toRows)
private def box17503_14_gram893_run16 : Option (Grid 11) := box17503_14_gram893_run16Rows.map Grid.ofRows
private theorem box17503_14_gram893_run16_eq : (box17503_14_gram893_run8.bind (run row17503Orientation.signs 8 0x421021a94098a2858094918490626052603292819231)) = box17503_14_gram893_run16 := by decide +kernel

private def box17503_14_gram893_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram893_run16.bind (run row17503Orientation.signs 3 0x421021a94098))).map Grid.toRows)
private def box17503_14_gram893_run24 : Option (Grid 11) := box17503_14_gram893_run24Rows.map Grid.ofRows
private theorem box17503_14_gram893_run24_eq : (box17503_14_gram893_run16.bind (run row17503Orientation.signs 3 0x421021a94098)) = box17503_14_gram893_run24 := by decide +kernel

private theorem box17503_14_gram893_run : box17503_14_gram891_right.bind (run row17503Orientation.signs 27 0x421021a94098a285809491849062605260329281923184a082a042a032a021a0a980a31050a8a285938491849084a081408184a082a0) = box17503_14_gram893_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x421021a94098a285809491849062605260329281923184a082a042a032a021a0a980a31050a8a285938491849084a081408184a082a0 box17503_14_gram893_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x421021a94098a285809491849062605260329281923184a082a042a032a021a0a980a31050a8 box17503_14_gram893_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x421021a94098a2858094918490626052603292819231 box17503_14_gram893_run16_eq (box17503_14_gram893_run24_eq)))

def box17503_14_gram893 : Tree 11 := .close 27 0x421021a94098a285809491849062605260329281923184a082a042a032a021a0a980a31050a8a285938491849084a081408184a082a0
private theorem box17503_14_gram893_checked : box17503_14_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram891_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram893_run (by decide +kernel)

def box17503_14_gram891 : Tree 11 := .split 4 0x4310408184a0a081 8 10 (-114367572421611) box17503_14_gram892 box17503_14_gram893
private theorem box17503_14_gram891_checked : box17503_14_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram890_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram891_run box17503_14_gram891_left_eq box17503_14_gram891_right_eq box17503_14_gram892_checked box17503_14_gram893_checked

private def box17503_14_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram890_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285908182a0a2859184408184a082a050a8a041))).map Grid.toRows)
private def box17503_14_gram894_run0 : Option (Grid 11) := box17503_14_gram894_run0Rows.map Grid.ofRows
private theorem box17503_14_gram894_run0_eq : (box17503_14_gram890_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285908182a0a2859184408184a082a050a8a041)) = box17503_14_gram894_run0 := by decide +kernel

private def box17503_14_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram894_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859081))).map Grid.toRows)
private def box17503_14_gram894_run8 : Option (Grid 11) := box17503_14_gram894_run8Rows.map Grid.ofRows
private theorem box17503_14_gram894_run8_eq : (box17503_14_gram894_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859081)) = box17503_14_gram894_run8 := by decide +kernel

private def box17503_14_gram894_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram894_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram894_run16 : Option (Grid 11) := box17503_14_gram894_run16Rows.map Grid.ofRows
private theorem box17503_14_gram894_run16_eq : (box17503_14_gram894_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram894_run16 := by decide +kernel

private theorem box17503_14_gram894_run : box17503_14_gram890_right.bind (run row17503Orientation.signs 17 0x809490a2905292a121a0a9809580a285908182a0a2859184408184a082a050a8a041) = box17503_14_gram894_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a121a0a9809580a285908182a0a2859184408184a082a050a8a041 box17503_14_gram894_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a121a0a9809580a2859081 box17503_14_gram894_run8_eq (box17503_14_gram894_run16_eq))

def box17503_14_gram894 : Tree 11 := .close 17 0x809490a2905292a121a0a9809580a285908182a0a2859184408184a082a050a8a041
private theorem box17503_14_gram894_checked : box17503_14_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram890_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram894_run (by decide +kernel)

def box17503_14_gram890 : Tree 11 := .split 10 0xa0814081a071904191a484a1a981708140818031 1 10 (163680793849423) box17503_14_gram891 box17503_14_gram894
private theorem box17503_14_gram890_checked : box17503_14_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram889_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram890_run box17503_14_gram890_left_eq box17503_14_gram890_right_eq box17503_14_gram891_checked box17503_14_gram894_checked

private def box17503_14_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram889_right.bind (run row17503Orientation.signs 5 0x9041408191a484a18031))).map Grid.toRows)
private def box17503_14_gram895_run0 : Option (Grid 11) := box17503_14_gram895_run0Rows.map Grid.ofRows
private theorem box17503_14_gram895_run0_eq : (box17503_14_gram889_right.bind (run row17503Orientation.signs 5 0x9041408191a484a18031)) = box17503_14_gram895_run0 := by decide +kernel

private theorem box17503_14_gram895_run : box17503_14_gram889_right.bind (run row17503Orientation.signs 5 0x9041408191a484a18031) = box17503_14_gram895_run0 :=
  box17503_14_gram895_run0_eq

private def box17503_14_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram895_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram895_left : Option (Grid 11) := box17503_14_gram895_leftRows.map Grid.ofRows
private theorem box17503_14_gram895_left_eq : splitChild? row17503Orientation.signs box17503_14_gram895_run0 0 0 1 10 (163680793849423) false = box17503_14_gram895_left := by decide +kernel

private def box17503_14_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram895_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram895_right : Option (Grid 11) := box17503_14_gram895_rightRows.map Grid.ofRows
private theorem box17503_14_gram895_right_eq : splitChild? row17503Orientation.signs box17503_14_gram895_run0 0 0 1 10 (163680793849423) true = box17503_14_gram895_right := by decide +kernel

private def box17503_14_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram895_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram896_run0 : Option (Grid 11) := box17503_14_gram896_run0Rows.map Grid.ofRows
private theorem box17503_14_gram896_run0_eq : (box17503_14_gram895_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram896_run0 := by decide +kernel

private theorem box17503_14_gram896_run : box17503_14_gram895_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram896_run0 :=
  box17503_14_gram896_run0_eq

private def box17503_14_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram896_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram896_left : Option (Grid 11) := box17503_14_gram896_leftRows.map Grid.ofRows
private theorem box17503_14_gram896_left_eq : splitChild? row17503Orientation.signs box17503_14_gram896_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram896_left := by decide +kernel

private def box17503_14_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram896_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram896_right : Option (Grid 11) := box17503_14_gram896_rightRows.map Grid.ofRows
private theorem box17503_14_gram896_right_eq : splitChild? row17503Orientation.signs box17503_14_gram896_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram896_right := by decide +kernel

private def box17503_14_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram896_left.bind (run row17503Orientation.signs 5 0x91a882a5a28591a4a980))).map Grid.toRows)
private def box17503_14_gram897_run0 : Option (Grid 11) := box17503_14_gram897_run0Rows.map Grid.ofRows
private theorem box17503_14_gram897_run0_eq : (box17503_14_gram896_left.bind (run row17503Orientation.signs 5 0x91a882a5a28591a4a980)) = box17503_14_gram897_run0 := by decide +kernel

private theorem box17503_14_gram897_run : box17503_14_gram896_left.bind (run row17503Orientation.signs 5 0x91a882a5a28591a4a980) = box17503_14_gram897_run0 :=
  box17503_14_gram897_run0_eq

private def box17503_14_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram897_run0 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram897_left : Option (Grid 11) := box17503_14_gram897_leftRows.map Grid.ofRows
private theorem box17503_14_gram897_left_eq : splitChild? row17503Orientation.signs box17503_14_gram897_run0 0 0 1 8 (92859842076559) false = box17503_14_gram897_left := by decide +kernel

private def box17503_14_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram897_run0 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram897_right : Option (Grid 11) := box17503_14_gram897_rightRows.map Grid.ofRows
private theorem box17503_14_gram897_right_eq : splitChild? row17503Orientation.signs box17503_14_gram897_run0 0 0 1 8 (92859842076559) true = box17503_14_gram897_right := by decide +kernel

private def box17503_14_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram897_left.bind (run row17503Orientation.signs 8 0x809490a29052928182a095802180a285918492a14081a25184a082a0a9802180215051a850a8a08190818031))).map Grid.toRows)
private def box17503_14_gram898_run0 : Option (Grid 11) := box17503_14_gram898_run0Rows.map Grid.ofRows
private theorem box17503_14_gram898_run0_eq : (box17503_14_gram897_left.bind (run row17503Orientation.signs 8 0x809490a29052928182a095802180a285918492a14081a25184a082a0a9802180215051a850a8a08190818031)) = box17503_14_gram898_run0 := by decide +kernel

private def box17503_14_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram898_run0.bind (run row17503Orientation.signs 8 0x809490a29052928182a095802180a285918492a14081a25184a082a0))).map Grid.toRows)
private def box17503_14_gram898_run8 : Option (Grid 11) := box17503_14_gram898_run8Rows.map Grid.ofRows
private theorem box17503_14_gram898_run8_eq : (box17503_14_gram898_run0.bind (run row17503Orientation.signs 8 0x809490a29052928182a095802180a285918492a14081a25184a082a0)) = box17503_14_gram898_run8 := by decide +kernel

private def box17503_14_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram898_run8.bind (run row17503Orientation.signs 6 0x809490a29052928182a09580))).map Grid.toRows)
private def box17503_14_gram898_run16 : Option (Grid 11) := box17503_14_gram898_run16Rows.map Grid.ofRows
private theorem box17503_14_gram898_run16_eq : (box17503_14_gram898_run8.bind (run row17503Orientation.signs 6 0x809490a29052928182a09580)) = box17503_14_gram898_run16 := by decide +kernel

private theorem box17503_14_gram898_run : box17503_14_gram897_left.bind (run row17503Orientation.signs 22 0x809490a29052928182a095802180a285918492a14081a25184a082a0a9802180215051a850a8a08190818031) = box17503_14_gram898_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a29052928182a095802180a285918492a14081a25184a082a0a9802180215051a850a8a08190818031 box17503_14_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052928182a095802180a285918492a14081a25184a082a0 box17503_14_gram898_run8_eq (box17503_14_gram898_run16_eq))

def box17503_14_gram898 : Tree 11 := .close 22 0x809490a29052928182a095802180a285918492a14081a25184a082a0a9802180215051a850a8a08190818031
private theorem box17503_14_gram898_checked : box17503_14_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram897_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram898_run (by decide +kernel)

private def box17503_14_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram897_right.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a285905292a1908182a021a0a28591a4408182a0a980958091a850a884a1a08190818031))).map Grid.toRows)
private def box17503_14_gram899_run0 : Option (Grid 11) := box17503_14_gram899_run0Rows.map Grid.ofRows
private theorem box17503_14_gram899_run0_eq : (box17503_14_gram897_right.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a285905292a1908182a021a0a28591a4408182a0a980958091a850a884a1a08190818031)) = box17503_14_gram899_run0 := by decide +kernel

private def box17503_14_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram899_run0.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a285905292a1908182a021a0a28591a4408182a0))).map Grid.toRows)
private def box17503_14_gram899_run8 : Option (Grid 11) := box17503_14_gram899_run8Rows.map Grid.ofRows
private theorem box17503_14_gram899_run8_eq : (box17503_14_gram899_run0.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a285905292a1908182a021a0a28591a4408182a0)) = box17503_14_gram899_run8 := by decide +kernel

private def box17503_14_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram899_run8.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a2859052))).map Grid.toRows)
private def box17503_14_gram899_run16 : Option (Grid 11) := box17503_14_gram899_run16Rows.map Grid.ofRows
private theorem box17503_14_gram899_run16_eq : (box17503_14_gram899_run8.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a2859052)) = box17503_14_gram899_run16 := by decide +kernel

private def box17503_14_gram899_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram899_run16.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_14_gram899_run24 : Option (Grid 11) := box17503_14_gram899_run24Rows.map Grid.ofRows
private theorem box17503_14_gram899_run24_eq : (box17503_14_gram899_run16.bind (run row17503Orientation.signs 1 0xa092)) = box17503_14_gram899_run24 := by decide +kernel

private theorem box17503_14_gram899_run : box17503_14_gram897_right.bind (run row17503Orientation.signs 25 0xa092905292a191802180a940a920a285905292a1908182a021a0a28591a4408182a0a980958091a850a884a1a08190818031) = box17503_14_gram899_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa092905292a191802180a940a920a285905292a1908182a021a0a28591a4408182a0a980958091a850a884a1a08190818031 box17503_14_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa092905292a191802180a940a920a285905292a1908182a021a0a28591a4408182a0 box17503_14_gram899_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa092905292a191802180a940a920a2859052 box17503_14_gram899_run16_eq (box17503_14_gram899_run24_eq)))

def box17503_14_gram899 : Tree 11 := .close 25 0xa092905292a191802180a940a920a285905292a1908182a021a0a28591a4408182a0a980958091a850a884a1a08190818031
private theorem box17503_14_gram899_checked : box17503_14_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram897_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram899_run (by decide +kernel)

def box17503_14_gram897 : Tree 11 := .split 5 0x91a882a5a28591a4a980 1 8 (92859842076559) box17503_14_gram898 box17503_14_gram899
private theorem box17503_14_gram897_checked : box17503_14_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram896_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram897_run box17503_14_gram897_left_eq box17503_14_gram897_right_eq box17503_14_gram898_checked box17503_14_gram899_checked

private def box17503_14_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram896_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28582a0a28582a0918490844081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_14_gram900_run0 : Option (Grid 11) := box17503_14_gram900_run0Rows.map Grid.ofRows
private theorem box17503_14_gram900_run0_eq : (box17503_14_gram896_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28582a0a28582a0918490844081a25184a051a850a8a081)) = box17503_14_gram900_run0 := by decide +kernel

private def box17503_14_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram900_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram900_run8 : Option (Grid 11) := box17503_14_gram900_run8Rows.map Grid.ofRows
private theorem box17503_14_gram900_run8_eq : (box17503_14_gram900_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28582a0a28582a0)) = box17503_14_gram900_run8 := by decide +kernel

private def box17503_14_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram900_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_14_gram900_run16 : Option (Grid 11) := box17503_14_gram900_run16Rows.map Grid.ofRows
private theorem box17503_14_gram900_run16_eq : (box17503_14_gram900_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_14_gram900_run16 := by decide +kernel

private theorem box17503_14_gram900_run : box17503_14_gram896_right.bind (run row17503Orientation.signs 19 0x809490a2905292a121a0a9809580a28582a0a28582a0918490844081a25184a051a850a8a081) = box17503_14_gram900_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a121a0a9809580a28582a0a28582a0918490844081a25184a051a850a8a081 box17503_14_gram900_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a121a0a9809580a28582a0a28582a0 box17503_14_gram900_run8_eq (box17503_14_gram900_run16_eq))

def box17503_14_gram900 : Tree 11 := .close 19 0x809490a2905292a121a0a9809580a28582a0a28582a0918490844081a25184a051a850a8a081
private theorem box17503_14_gram900_checked : box17503_14_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram896_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram900_run (by decide +kernel)

def box17503_14_gram896 : Tree 11 := .split 1 0x51a4 8 10 (-114367572421611) box17503_14_gram897 box17503_14_gram900
private theorem box17503_14_gram896_checked : box17503_14_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram895_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram896_run box17503_14_gram896_left_eq box17503_14_gram896_right_eq box17503_14_gram897_checked box17503_14_gram900_checked

private def box17503_14_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram895_right.bind (run row17503Orientation.signs 6 0x91a4a98051a4a081a041a031))).map Grid.toRows)
private def box17503_14_gram901_run0 : Option (Grid 11) := box17503_14_gram901_run0Rows.map Grid.ofRows
private theorem box17503_14_gram901_run0_eq : (box17503_14_gram895_right.bind (run row17503Orientation.signs 6 0x91a4a98051a4a081a041a031)) = box17503_14_gram901_run0 := by decide +kernel

private theorem box17503_14_gram901_run : box17503_14_gram895_right.bind (run row17503Orientation.signs 6 0x91a4a98051a4a081a041a031) = box17503_14_gram901_run0 :=
  box17503_14_gram901_run0_eq

private def box17503_14_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram901_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram901_left : Option (Grid 11) := box17503_14_gram901_leftRows.map Grid.ofRows
private theorem box17503_14_gram901_left_eq : splitChild? row17503Orientation.signs box17503_14_gram901_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram901_left := by decide +kernel

private def box17503_14_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram901_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram901_right : Option (Grid 11) := box17503_14_gram901_rightRows.map Grid.ofRows
private theorem box17503_14_gram901_right_eq : splitChild? row17503Orientation.signs box17503_14_gram901_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram901_right := by decide +kernel

private def box17503_14_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram901_left.bind (run row17503Orientation.signs 8 0x61946480867191a46194a9806480612060529081408191a850a886a782a591a487a184a1a980))).map Grid.toRows)
private def box17503_14_gram902_run0 : Option (Grid 11) := box17503_14_gram902_run0Rows.map Grid.ofRows
private theorem box17503_14_gram902_run0_eq : (box17503_14_gram901_left.bind (run row17503Orientation.signs 8 0x61946480867191a46194a9806480612060529081408191a850a886a782a591a487a184a1a980)) = box17503_14_gram902_run0 := by decide +kernel

private def box17503_14_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram902_run0.bind (run row17503Orientation.signs 8 0x61946480867191a46194a98064806120605290814081))).map Grid.toRows)
private def box17503_14_gram902_run8 : Option (Grid 11) := box17503_14_gram902_run8Rows.map Grid.ofRows
private theorem box17503_14_gram902_run8_eq : (box17503_14_gram902_run0.bind (run row17503Orientation.signs 8 0x61946480867191a46194a98064806120605290814081)) = box17503_14_gram902_run8 := by decide +kernel

private def box17503_14_gram902_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram902_run8.bind (run row17503Orientation.signs 3 0x619464808671))).map Grid.toRows)
private def box17503_14_gram902_run16 : Option (Grid 11) := box17503_14_gram902_run16Rows.map Grid.ofRows
private theorem box17503_14_gram902_run16_eq : (box17503_14_gram902_run8.bind (run row17503Orientation.signs 3 0x619464808671)) = box17503_14_gram902_run16 := by decide +kernel

private theorem box17503_14_gram902_run : box17503_14_gram901_left.bind (run row17503Orientation.signs 19 0x61946480867191a46194a9806480612060529081408191a850a886a782a591a487a184a1a980) = box17503_14_gram902_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x61946480867191a46194a9806480612060529081408191a850a886a782a591a487a184a1a980 box17503_14_gram902_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x61946480867191a46194a98064806120605290814081 box17503_14_gram902_run8_eq (box17503_14_gram902_run16_eq))

private def box17503_14_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram902_run16 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram902_left : Option (Grid 11) := box17503_14_gram902_leftRows.map Grid.ofRows
private theorem box17503_14_gram902_left_eq : splitChild? row17503Orientation.signs box17503_14_gram902_run16 0 0 1 8 (92859842076559) false = box17503_14_gram902_left := by decide +kernel

private def box17503_14_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram902_run16 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram902_right : Option (Grid 11) := box17503_14_gram902_rightRows.map Grid.ofRows
private theorem box17503_14_gram902_right_eq : splitChild? row17503Orientation.signs box17503_14_gram902_run16 0 0 1 8 (92859842076559) true = box17503_14_gram902_right := by decide +kernel

private def box17503_14_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram902_left.bind (run row17503Orientation.signs 8 0x409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a0819081408186718031))).map Grid.toRows)
private def box17503_14_gram903_run0 : Option (Grid 11) := box17503_14_gram903_run0Rows.map Grid.ofRows
private theorem box17503_14_gram903_run0_eq : (box17503_14_gram902_left.bind (run row17503Orientation.signs 8 0x409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a0819081408186718031)) = box17503_14_gram903_run0 := by decide +kernel

private def box17503_14_gram903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram903_run0.bind (run row17503Orientation.signs 8 0x409660949062605292a14081a25184a0a980648021802150652051a8))).map Grid.toRows)
private def box17503_14_gram903_run8 : Option (Grid 11) := box17503_14_gram903_run8Rows.map Grid.ofRows
private theorem box17503_14_gram903_run8_eq : (box17503_14_gram903_run0.bind (run row17503Orientation.signs 8 0x409660949062605292a14081a25184a0a980648021802150652051a8)) = box17503_14_gram903_run8 := by decide +kernel

private def box17503_14_gram903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram903_run8.bind (run row17503Orientation.signs 6 0x409660949062605292a14081))).map Grid.toRows)
private def box17503_14_gram903_run16 : Option (Grid 11) := box17503_14_gram903_run16Rows.map Grid.ofRows
private theorem box17503_14_gram903_run16_eq : (box17503_14_gram903_run8.bind (run row17503Orientation.signs 6 0x409660949062605292a14081)) = box17503_14_gram903_run16 := by decide +kernel

private theorem box17503_14_gram903_run : box17503_14_gram902_left.bind (run row17503Orientation.signs 22 0x409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a0819081408186718031) = box17503_14_gram903_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a0819081408186718031 box17503_14_gram903_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x409660949062605292a14081a25184a0a980648021802150652051a8 box17503_14_gram903_run8_eq (box17503_14_gram903_run16_eq))

def box17503_14_gram903 : Tree 11 := .close 22 0x409660949062605292a14081a25184a0a980648021802150652051a850a8608484a1a0819081408186718031
private theorem box17503_14_gram903_checked : box17503_14_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram902_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram903_run (by decide +kernel)

private def box17503_14_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram902_right.bind (run row17503Orientation.signs 8 0x9062908160819271726121a061806130a28561946084605297814081867182a064806380a250652091a850a886a76084718387a184a1a081408186718031))).map Grid.toRows)
private def box17503_14_gram904_run0 : Option (Grid 11) := box17503_14_gram904_run0Rows.map Grid.ofRows
private theorem box17503_14_gram904_run0_eq : (box17503_14_gram902_right.bind (run row17503Orientation.signs 8 0x9062908160819271726121a061806130a28561946084605297814081867182a064806380a250652091a850a886a76084718387a184a1a081408186718031)) = box17503_14_gram904_run0 := by decide +kernel

private def box17503_14_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram904_run0.bind (run row17503Orientation.signs 8 0x9062908160819271726121a061806130a28561946084605297814081867182a064806380a250652091a850a886a7))).map Grid.toRows)
private def box17503_14_gram904_run8 : Option (Grid 11) := box17503_14_gram904_run8Rows.map Grid.ofRows
private theorem box17503_14_gram904_run8_eq : (box17503_14_gram904_run0.bind (run row17503Orientation.signs 8 0x9062908160819271726121a061806130a28561946084605297814081867182a064806380a250652091a850a886a7)) = box17503_14_gram904_run8 := by decide +kernel

private def box17503_14_gram904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram904_run8.bind (run row17503Orientation.signs 8 0x9062908160819271726121a061806130a285619460846052978140818671))).map Grid.toRows)
private def box17503_14_gram904_run16 : Option (Grid 11) := box17503_14_gram904_run16Rows.map Grid.ofRows
private theorem box17503_14_gram904_run16_eq : (box17503_14_gram904_run8.bind (run row17503Orientation.signs 8 0x9062908160819271726121a061806130a285619460846052978140818671)) = box17503_14_gram904_run16 := by decide +kernel

private def box17503_14_gram904_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram904_run16.bind (run row17503Orientation.signs 7 0x9062908160819271726121a06180))).map Grid.toRows)
private def box17503_14_gram904_run24 : Option (Grid 11) := box17503_14_gram904_run24Rows.map Grid.ofRows
private theorem box17503_14_gram904_run24_eq : (box17503_14_gram904_run16.bind (run row17503Orientation.signs 7 0x9062908160819271726121a06180)) = box17503_14_gram904_run24 := by decide +kernel

private theorem box17503_14_gram904_run : box17503_14_gram902_right.bind (run row17503Orientation.signs 31 0x9062908160819271726121a061806130a28561946084605297814081867182a064806380a250652091a850a886a76084718387a184a1a081408186718031) = box17503_14_gram904_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9062908160819271726121a061806130a28561946084605297814081867182a064806380a250652091a850a886a76084718387a184a1a081408186718031 box17503_14_gram904_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9062908160819271726121a061806130a28561946084605297814081867182a064806380a250652091a850a886a7 box17503_14_gram904_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9062908160819271726121a061806130a285619460846052978140818671 box17503_14_gram904_run16_eq (box17503_14_gram904_run24_eq)))

def box17503_14_gram904 : Tree 11 := .close 31 0x9062908160819271726121a061806130a28561946084605297814081867182a064806380a250652091a850a886a76084718387a184a1a081408186718031
private theorem box17503_14_gram904_checked : box17503_14_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram902_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram904_run (by decide +kernel)

def box17503_14_gram902 : Tree 11 := .split 19 0x61946480867191a46194a9806480612060529081408191a850a886a782a591a487a184a1a980 1 8 (92859842076559) box17503_14_gram903 box17503_14_gram904
private theorem box17503_14_gram902_checked : box17503_14_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram901_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram902_run box17503_14_gram902_left_eq box17503_14_gram902_right_eq box17503_14_gram903_checked box17503_14_gram904_checked

private def box17503_14_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram901_right.bind (run row17503Orientation.signs 4 0x84a0605250a8a081))).map Grid.toRows)
private def box17503_14_gram905_run0 : Option (Grid 11) := box17503_14_gram905_run0Rows.map Grid.ofRows
private theorem box17503_14_gram905_run0_eq : (box17503_14_gram901_right.bind (run row17503Orientation.signs 4 0x84a0605250a8a081)) = box17503_14_gram905_run0 := by decide +kernel

private theorem box17503_14_gram905_run : box17503_14_gram901_right.bind (run row17503Orientation.signs 4 0x84a0605250a8a081) = box17503_14_gram905_run0 :=
  box17503_14_gram905_run0_eq

private def box17503_14_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram905_run0 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram905_left : Option (Grid 11) := box17503_14_gram905_leftRows.map Grid.ofRows
private theorem box17503_14_gram905_left_eq : splitChild? row17503Orientation.signs box17503_14_gram905_run0 0 0 1 8 (92859842076559) false = box17503_14_gram905_left := by decide +kernel

private def box17503_14_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram905_run0 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram905_right : Option (Grid 11) := box17503_14_gram905_rightRows.map Grid.ofRows
private theorem box17503_14_gram905_right_eq : splitChild? row17503Orientation.signs box17503_14_gram905_run0 0 0 1 8 (92859842076559) true = box17503_14_gram905_right := by decide +kernel

private def box17503_14_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram905_left.bind (run row17503Orientation.signs 8 0x5042408142a04296a2859285954354a19381438184a082a06480a25053a851a850a886a7918487a384a1a381a08140818031))).map Grid.toRows)
private def box17503_14_gram906_run0 : Option (Grid 11) := box17503_14_gram906_run0Rows.map Grid.ofRows
private theorem box17503_14_gram906_run0_eq : (box17503_14_gram905_left.bind (run row17503Orientation.signs 8 0x5042408142a04296a2859285954354a19381438184a082a06480a25053a851a850a886a7918487a384a1a381a08140818031)) = box17503_14_gram906_run0 := by decide +kernel

private def box17503_14_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram906_run0.bind (run row17503Orientation.signs 8 0x5042408142a04296a2859285954354a19381438184a082a06480a25053a851a850a8))).map Grid.toRows)
private def box17503_14_gram906_run8 : Option (Grid 11) := box17503_14_gram906_run8Rows.map Grid.ofRows
private theorem box17503_14_gram906_run8_eq : (box17503_14_gram906_run0.bind (run row17503Orientation.signs 8 0x5042408142a04296a2859285954354a19381438184a082a06480a25053a851a850a8)) = box17503_14_gram906_run8 := by decide +kernel

private def box17503_14_gram906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram906_run8.bind (run row17503Orientation.signs 8 0x5042408142a04296a2859285954354a19381))).map Grid.toRows)
private def box17503_14_gram906_run16 : Option (Grid 11) := box17503_14_gram906_run16Rows.map Grid.ofRows
private theorem box17503_14_gram906_run16_eq : (box17503_14_gram906_run8.bind (run row17503Orientation.signs 8 0x5042408142a04296a2859285954354a19381)) = box17503_14_gram906_run16 := by decide +kernel

private def box17503_14_gram906_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram906_run16.bind (run row17503Orientation.signs 1 0x5042))).map Grid.toRows)
private def box17503_14_gram906_run24 : Option (Grid 11) := box17503_14_gram906_run24Rows.map Grid.ofRows
private theorem box17503_14_gram906_run24_eq : (box17503_14_gram906_run16.bind (run row17503Orientation.signs 1 0x5042)) = box17503_14_gram906_run24 := by decide +kernel

private theorem box17503_14_gram906_run : box17503_14_gram905_left.bind (run row17503Orientation.signs 25 0x5042408142a04296a2859285954354a19381438184a082a06480a25053a851a850a886a7918487a384a1a381a08140818031) = box17503_14_gram906_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x5042408142a04296a2859285954354a19381438184a082a06480a25053a851a850a886a7918487a384a1a381a08140818031 box17503_14_gram906_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x5042408142a04296a2859285954354a19381438184a082a06480a25053a851a850a8 box17503_14_gram906_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x5042408142a04296a2859285954354a19381 box17503_14_gram906_run16_eq (box17503_14_gram906_run24_eq)))

def box17503_14_gram906 : Tree 11 := .close 25 0x5042408142a04296a2859285954354a19381438184a082a06480a25053a851a850a886a7918487a384a1a381a08140818031
private theorem box17503_14_gram906_checked : box17503_14_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram905_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram906_run (by decide +kernel)

private def box17503_14_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram905_right.bind (run row17503Orientation.signs 8 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381408182a042a06480a25053a891a851a850a886a787a184a1a381a08140818031))).map Grid.toRows)
private def box17503_14_gram907_run0 : Option (Grid 11) := box17503_14_gram907_run0Rows.map Grid.ofRows
private theorem box17503_14_gram907_run0_eq : (box17503_14_gram905_right.bind (run row17503Orientation.signs 8 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381408182a042a06480a25053a891a851a850a886a787a184a1a381a08140818031)) = box17503_14_gram907_run0 := by decide +kernel

private def box17503_14_gram907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram907_run0.bind (run row17503Orientation.signs 8 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381408182a042a06480a25053a891a851a8))).map Grid.toRows)
private def box17503_14_gram907_run8 : Option (Grid 11) := box17503_14_gram907_run8Rows.map Grid.ofRows
private theorem box17503_14_gram907_run8_eq : (box17503_14_gram907_run0.bind (run row17503Orientation.signs 8 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381408182a042a06480a25053a891a851a8)) = box17503_14_gram907_run8 := by decide +kernel

private def box17503_14_gram907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram907_run8.bind (run row17503Orientation.signs 8 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381))).map Grid.toRows)
private def box17503_14_gram907_run16 : Option (Grid 11) := box17503_14_gram907_run16Rows.map Grid.ofRows
private theorem box17503_14_gram907_run16_eq : (box17503_14_gram907_run8.bind (run row17503Orientation.signs 8 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381)) = box17503_14_gram907_run16 := by decide +kernel

private def box17503_14_gram907_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram907_run16.bind (run row17503Orientation.signs 8 0xa2404296a285924392a182a042a021a064803240))).map Grid.toRows)
private def box17503_14_gram907_run24 : Option (Grid 11) := box17503_14_gram907_run24Rows.map Grid.ofRows
private theorem box17503_14_gram907_run24_eq : (box17503_14_gram907_run16.bind (run row17503Orientation.signs 8 0xa2404296a285924392a182a042a021a064803240)) = box17503_14_gram907_run24 := by decide +kernel

private def box17503_14_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram907_run24.bind (run row17503Orientation.signs 2 0xa2404296))).map Grid.toRows)
private def box17503_14_gram907_run32 : Option (Grid 11) := box17503_14_gram907_run32Rows.map Grid.ofRows
private theorem box17503_14_gram907_run32_eq : (box17503_14_gram907_run24.bind (run row17503Orientation.signs 2 0xa2404296)) = box17503_14_gram907_run32 := by decide +kernel

private theorem box17503_14_gram907_run : box17503_14_gram905_right.bind (run row17503Orientation.signs 34 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381408182a042a06480a25053a891a851a850a886a787a184a1a381a08140818031) = box17503_14_gram907_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381408182a042a06480a25053a891a851a850a886a787a184a1a381a08140818031 box17503_14_gram907_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381408182a042a06480a25053a891a851a8 box17503_14_gram907_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381 box17503_14_gram907_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa2404296a285924392a182a042a021a064803240 box17503_14_gram907_run24_eq (box17503_14_gram907_run32_eq))))

def box17503_14_gram907 : Tree 11 := .close 34 0xa2404296a285924392a182a042a021a0648032404296a28592858694954354a193814381408182a042a06480a25053a891a851a850a886a787a184a1a381a08140818031
private theorem box17503_14_gram907_checked : box17503_14_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram905_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram907_run (by decide +kernel)

def box17503_14_gram905 : Tree 11 := .split 4 0x84a0605250a8a081 1 8 (92859842076559) box17503_14_gram906 box17503_14_gram907
private theorem box17503_14_gram905_checked : box17503_14_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram901_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram905_run box17503_14_gram905_left_eq box17503_14_gram905_right_eq box17503_14_gram906_checked box17503_14_gram907_checked

def box17503_14_gram901 : Tree 11 := .split 6 0x91a4a98051a4a081a041a031 8 10 (-114367572421611) box17503_14_gram902 box17503_14_gram905
private theorem box17503_14_gram901_checked : box17503_14_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram895_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram901_run box17503_14_gram901_left_eq box17503_14_gram901_right_eq box17503_14_gram902_checked box17503_14_gram905_checked

def box17503_14_gram895 : Tree 11 := .split 5 0x9041408191a484a18031 1 10 (163680793849423) box17503_14_gram896 box17503_14_gram901
private theorem box17503_14_gram895_checked : box17503_14_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram889_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram895_run box17503_14_gram895_left_eq box17503_14_gram895_right_eq box17503_14_gram896_checked box17503_14_gram901_checked

def box17503_14_gram889 : Tree 11 := .split 0 0x0 1 8 (80881412316146) box17503_14_gram890 box17503_14_gram895
private theorem box17503_14_gram889_checked : box17503_14_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram871_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram889_run box17503_14_gram889_left_eq box17503_14_gram889_right_eq box17503_14_gram890_checked box17503_14_gram895_checked

def box17503_14_gram871 : Tree 11 := .split 0 0x0 8 10 (-126695877778564) box17503_14_gram872 box17503_14_gram889
theorem box17503_14_gram871_checked : box17503_14_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram870_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram871_run box17503_14_gram871_left_eq box17503_14_gram871_right_eq box17503_14_gram872_checked box17503_14_gram889_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
