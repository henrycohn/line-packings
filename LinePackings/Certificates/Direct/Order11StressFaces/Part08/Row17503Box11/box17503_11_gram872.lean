module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram872_run : box17503_11_gram871_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram871_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram871_left

private def box17503_11_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram871_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram872_left : Option (Grid 11) := box17503_11_gram872_leftRows.map Grid.ofRows
private theorem box17503_11_gram872_left_eq : splitChild? row17503Orientation.signs box17503_11_gram871_left 0 0 1 8 (126722505192529) false = box17503_11_gram872_left := by decide +kernel

private def box17503_11_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram871_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram872_right : Option (Grid 11) := box17503_11_gram872_rightRows.map Grid.ofRows
private theorem box17503_11_gram872_right_eq : splitChild? row17503Orientation.signs box17503_11_gram871_left 0 0 1 8 (126722505192529) true = box17503_11_gram872_right := by decide +kernel

private def box17503_11_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram872_left.bind (run row17503Orientation.signs 6 0xa0814081a083a38187318031))).map Grid.toRows)
private def box17503_11_gram873_run0 : Option (Grid 11) := box17503_11_gram873_run0Rows.map Grid.ofRows
private theorem box17503_11_gram873_run0_eq : (box17503_11_gram872_left.bind (run row17503Orientation.signs 6 0xa0814081a083a38187318031)) = box17503_11_gram873_run0 := by decide +kernel

private theorem box17503_11_gram873_run : box17503_11_gram872_left.bind (run row17503Orientation.signs 6 0xa0814081a083a38187318031) = box17503_11_gram873_run0 :=
  box17503_11_gram873_run0_eq

private def box17503_11_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram873_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram873_left : Option (Grid 11) := box17503_11_gram873_leftRows.map Grid.ofRows
private theorem box17503_11_gram873_left_eq : splitChild? row17503Orientation.signs box17503_11_gram873_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram873_left := by decide +kernel

private def box17503_11_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram873_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram873_right : Option (Grid 11) := box17503_11_gram873_rightRows.map Grid.ofRows
private theorem box17503_11_gram873_right_eq : splitChild? row17503Orientation.signs box17503_11_gram873_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram873_right := by decide +kernel

private def box17503_11_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram873_left.bind (run row17503Orientation.signs 6 0x408184a051a851a075a850a8))).map Grid.toRows)
private def box17503_11_gram874_run0 : Option (Grid 11) := box17503_11_gram874_run0Rows.map Grid.ofRows
private theorem box17503_11_gram874_run0_eq : (box17503_11_gram873_left.bind (run row17503Orientation.signs 6 0x408184a051a851a075a850a8)) = box17503_11_gram874_run0 := by decide +kernel

private theorem box17503_11_gram874_run : box17503_11_gram873_left.bind (run row17503Orientation.signs 6 0x408184a051a851a075a850a8) = box17503_11_gram874_run0 :=
  box17503_11_gram874_run0_eq

private def box17503_11_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram874_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram874_left : Option (Grid 11) := box17503_11_gram874_leftRows.map Grid.ofRows
private theorem box17503_11_gram874_left_eq : splitChild? row17503Orientation.signs box17503_11_gram874_run0 0 0 1 10 (112041907122222) false = box17503_11_gram874_left := by decide +kernel

private def box17503_11_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram874_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram874_right : Option (Grid 11) := box17503_11_gram874_rightRows.map Grid.ofRows
private theorem box17503_11_gram874_right_eq : splitChild? row17503Orientation.signs box17503_11_gram874_run0 0 0 1 10 (112041907122222) true = box17503_11_gram874_right := by decide +kernel

private def box17503_11_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram874_left.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a0a2859184718387a184a082a087a575a184a182a1a081a251))).map Grid.toRows)
private def box17503_11_gram875_run0 : Option (Grid 11) := box17503_11_gram875_run0Rows.map Grid.ofRows
private theorem box17503_11_gram875_run0_eq : (box17503_11_gram874_left.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a0a2859184718387a184a082a087a575a184a182a1a081a251)) = box17503_11_gram875_run0 := by decide +kernel

private def box17503_11_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram875_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a0a2859184718387a1))).map Grid.toRows)
private def box17503_11_gram875_run8 : Option (Grid 11) := box17503_11_gram875_run8Rows.map Grid.ofRows
private theorem box17503_11_gram875_run8_eq : (box17503_11_gram875_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a0a2859184718387a1)) = box17503_11_gram875_run8 := by decide +kernel

private def box17503_11_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram875_run8.bind (run row17503Orientation.signs 4 0x9276728575a192a1))).map Grid.toRows)
private def box17503_11_gram875_run16 : Option (Grid 11) := box17503_11_gram875_run16Rows.map Grid.ofRows
private theorem box17503_11_gram875_run16_eq : (box17503_11_gram875_run8.bind (run row17503Orientation.signs 4 0x9276728575a192a1)) = box17503_11_gram875_run16 := by decide +kernel

private theorem box17503_11_gram875_run : box17503_11_gram874_left.bind (run row17503Orientation.signs 20 0x9276728575a192a1a981978182a021a0a2859184718387a184a082a087a575a184a182a1a081a251) = box17503_11_gram875_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276728575a192a1a981978182a021a0a2859184718387a184a082a087a575a184a182a1a081a251 box17503_11_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728575a192a1a981978182a021a0a2859184718387a1 box17503_11_gram875_run8_eq (box17503_11_gram875_run16_eq))

def box17503_11_gram875 : Tree 11 := .close 20 0x9276728575a192a1a981978182a021a0a2859184718387a184a082a087a575a184a182a1a081a251
private theorem box17503_11_gram875_checked : box17503_11_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram874_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram875_run (by decide +kernel)

private def box17503_11_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram874_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a1a981978182a021a0a285918484a082a082a587a14081a25184a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram876_run0 : Option (Grid 11) := box17503_11_gram876_run0Rows.map Grid.ofRows
private theorem box17503_11_gram876_run0_eq : (box17503_11_gram874_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a1a981978182a021a0a285918484a082a082a587a14081a25184a051a887a384a1a381a081)) = box17503_11_gram876_run0 := by decide +kernel

private def box17503_11_gram876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram876_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a1a981978182a021a0a285918484a082a082a587a1))).map Grid.toRows)
private def box17503_11_gram876_run8 : Option (Grid 11) := box17503_11_gram876_run8Rows.map Grid.ofRows
private theorem box17503_11_gram876_run8_eq : (box17503_11_gram876_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a1a981978182a021a0a285918484a082a082a587a1)) = box17503_11_gram876_run8 := by decide +kernel

private def box17503_11_gram876_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram876_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a1a9819781))).map Grid.toRows)
private def box17503_11_gram876_run16 : Option (Grid 11) := box17503_11_gram876_run16Rows.map Grid.ofRows
private theorem box17503_11_gram876_run16_eq : (box17503_11_gram876_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28592a172a1a9819781)) = box17503_11_gram876_run16 := by decide +kernel

private def box17503_11_gram876_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram876_run16.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_11_gram876_run24 : Option (Grid 11) := box17503_11_gram876_run24Rows.map Grid.ofRows
private theorem box17503_11_gram876_run24_eq : (box17503_11_gram876_run16.bind (run row17503Orientation.signs 1 0x2198)) = box17503_11_gram876_run24 := by decide +kernel

private theorem box17503_11_gram876_run : box17503_11_gram874_right.bind (run row17503Orientation.signs 25 0x219821a772969276a28592a172a1a981978182a021a0a285918484a082a082a587a14081a25184a051a887a384a1a381a081) = box17503_11_gram876_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x219821a772969276a28592a172a1a981978182a021a0a285918484a082a082a587a14081a25184a051a887a384a1a381a081 box17503_11_gram876_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a772969276a28592a172a1a981978182a021a0a285918484a082a082a587a1 box17503_11_gram876_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a772969276a28592a172a1a9819781 box17503_11_gram876_run16_eq (box17503_11_gram876_run24_eq)))

def box17503_11_gram876 : Tree 11 := .close 25 0x219821a772969276a28592a172a1a981978182a021a0a285918484a082a082a587a14081a25184a051a887a384a1a381a081
private theorem box17503_11_gram876_checked : box17503_11_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram874_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram876_run (by decide +kernel)

def box17503_11_gram874 : Tree 11 := .split 6 0x408184a051a851a075a850a8 1 10 (112041907122222) box17503_11_gram875 box17503_11_gram876
private theorem box17503_11_gram874_checked : box17503_11_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram873_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram874_run box17503_11_gram874_left_eq box17503_11_gram874_right_eq box17503_11_gram875_checked box17503_11_gram876_checked

private def box17503_11_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram873_right.bind (run row17503Orientation.signs 8 0x51a851834081904153a8918484a1a081408184a0))).map Grid.toRows)
private def box17503_11_gram877_run0 : Option (Grid 11) := box17503_11_gram877_run0Rows.map Grid.ofRows
private theorem box17503_11_gram877_run0_eq : (box17503_11_gram873_right.bind (run row17503Orientation.signs 8 0x51a851834081904153a8918484a1a081408184a0)) = box17503_11_gram877_run0 := by decide +kernel

private def box17503_11_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram877_run0.bind (run row17503Orientation.signs 2 0x51a85183))).map Grid.toRows)
private def box17503_11_gram877_run8 : Option (Grid 11) := box17503_11_gram877_run8Rows.map Grid.ofRows
private theorem box17503_11_gram877_run8_eq : (box17503_11_gram877_run0.bind (run row17503Orientation.signs 2 0x51a85183)) = box17503_11_gram877_run8 := by decide +kernel

private theorem box17503_11_gram877_run : box17503_11_gram873_right.bind (run row17503Orientation.signs 10 0x51a851834081904153a8918484a1a081408184a0) = box17503_11_gram877_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a851834081904153a8918484a1a081408184a0 box17503_11_gram877_run0_eq (box17503_11_gram877_run8_eq)

private def box17503_11_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram877_run8 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram877_left : Option (Grid 11) := box17503_11_gram877_leftRows.map Grid.ofRows
private theorem box17503_11_gram877_left_eq : splitChild? row17503Orientation.signs box17503_11_gram877_run8 0 0 1 10 (112041907122222) false = box17503_11_gram877_left := by decide +kernel

private def box17503_11_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram877_run8 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram877_right : Option (Grid 11) := box17503_11_gram877_rightRows.map Grid.ofRows
private theorem box17503_11_gram877_right_eq : splitChild? row17503Orientation.signs box17503_11_gram877_run8 0 0 1 10 (112041907122222) true = box17503_11_gram877_right := by decide +kernel

private def box17503_11_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram877_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0958050a8a087a2859184908487a1408184a082a070a8a28587a384a182a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram878_run0 : Option (Grid 11) := box17503_11_gram878_run0Rows.map Grid.ofRows
private theorem box17503_11_gram878_run0_eq : (box17503_11_gram877_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0958050a8a087a2859184908487a1408184a082a070a8a28587a384a182a1a381a081a251)) = box17503_11_gram878_run0 := by decide +kernel

private def box17503_11_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram878_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0958050a8a087a2859184908487a1408184a082a0))).map Grid.toRows)
private def box17503_11_gram878_run8 : Option (Grid 11) := box17503_11_gram878_run8Rows.map Grid.ofRows
private theorem box17503_11_gram878_run8_eq : (box17503_11_gram878_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0958050a8a087a2859184908487a1408184a082a0)) = box17503_11_gram878_run8 := by decide +kernel

private def box17503_11_gram878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram878_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0958050a8))).map Grid.toRows)
private def box17503_11_gram878_run16 : Option (Grid 11) := box17503_11_gram878_run16Rows.map Grid.ofRows
private theorem box17503_11_gram878_run16_eq : (box17503_11_gram878_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a0958050a8)) = box17503_11_gram878_run16 := by decide +kernel

private def box17503_11_gram878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram878_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram878_run24 : Option (Grid 11) := box17503_11_gram878_run24Rows.map Grid.ofRows
private theorem box17503_11_gram878_run24_eq : (box17503_11_gram878_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram878_run24 := by decide +kernel

private theorem box17503_11_gram878_run : box17503_11_gram877_left.bind (run row17503Orientation.signs 25 0x8094905292a1a981408184a021a0958050a8a087a2859184908487a1408184a082a070a8a28587a384a182a1a381a081a251) = box17503_11_gram878_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8094905292a1a981408184a021a0958050a8a087a2859184908487a1408184a082a070a8a28587a384a182a1a381a081a251 box17503_11_gram878_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905292a1a981408184a021a0958050a8a087a2859184908487a1408184a082a0 box17503_11_gram878_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a1a981408184a021a0958050a8 box17503_11_gram878_run16_eq (box17503_11_gram878_run24_eq)))

def box17503_11_gram878 : Tree 11 := .close 25 0x8094905292a1a981408184a021a0958050a8a087a2859184908487a1408184a082a070a8a28587a384a182a1a381a081a251
private theorem box17503_11_gram878_checked : box17503_11_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram877_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram878_run (by decide +kernel)

private def box17503_11_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram877_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a021a0a285918487a184a082a087a3a381a251a041))).map Grid.toRows)
private def box17503_11_gram879_run0 : Option (Grid 11) := box17503_11_gram879_run0Rows.map Grid.ofRows
private theorem box17503_11_gram879_run0_eq : (box17503_11_gram877_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a021a0a285918487a184a082a087a3a381a251a041)) = box17503_11_gram879_run0 := by decide +kernel

private def box17503_11_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram879_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a021a0a285))).map Grid.toRows)
private def box17503_11_gram879_run8 : Option (Grid 11) := box17503_11_gram879_run8Rows.map Grid.ofRows
private theorem box17503_11_gram879_run8_eq : (box17503_11_gram879_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a021a0a285)) = box17503_11_gram879_run8 := by decide +kernel

private def box17503_11_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram879_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_11_gram879_run16 : Option (Grid 11) := box17503_11_gram879_run16Rows.map Grid.ofRows
private theorem box17503_11_gram879_run16_eq : (box17503_11_gram879_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_11_gram879_run16 := by decide +kernel

private theorem box17503_11_gram879_run : box17503_11_gram877_right.bind (run row17503Orientation.signs 17 0x21a77296a28592a1a981978182a021a0a285918487a184a082a087a3a381a251a041) = box17503_11_gram879_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a1a981978182a021a0a285918487a184a082a087a3a381a251a041 box17503_11_gram879_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a1a981978182a021a0a285 box17503_11_gram879_run8_eq (box17503_11_gram879_run16_eq))

def box17503_11_gram879 : Tree 11 := .close 17 0x21a77296a28592a1a981978182a021a0a285918487a184a082a087a3a381a251a041
private theorem box17503_11_gram879_checked : box17503_11_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram877_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram879_run (by decide +kernel)

def box17503_11_gram877 : Tree 11 := .split 10 0x51a851834081904153a8918484a1a081408184a0 1 10 (112041907122222) box17503_11_gram878 box17503_11_gram879
private theorem box17503_11_gram877_checked : box17503_11_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram873_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram877_run box17503_11_gram877_left_eq box17503_11_gram877_right_eq box17503_11_gram878_checked box17503_11_gram879_checked

def box17503_11_gram873 : Tree 11 := .split 6 0xa0814081a083a38187318031 8 10 (-112041907122223) box17503_11_gram874 box17503_11_gram877
private theorem box17503_11_gram873_checked : box17503_11_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram872_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram873_run box17503_11_gram873_left_eq box17503_11_gram873_right_eq box17503_11_gram874_checked box17503_11_gram877_checked

private def box17503_11_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram872_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_11_gram880_run0 : Option (Grid 11) := box17503_11_gram880_run0Rows.map Grid.ofRows
private theorem box17503_11_gram880_run0_eq : (box17503_11_gram872_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_11_gram880_run0 := by decide +kernel

private theorem box17503_11_gram880_run : box17503_11_gram872_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_11_gram880_run0 :=
  box17503_11_gram880_run0_eq

private def box17503_11_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram880_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram880_left : Option (Grid 11) := box17503_11_gram880_leftRows.map Grid.ofRows
private theorem box17503_11_gram880_left_eq : splitChild? row17503Orientation.signs box17503_11_gram880_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram880_left := by decide +kernel

private def box17503_11_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram880_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram880_right : Option (Grid 11) := box17503_11_gram880_rightRows.map Grid.ofRows
private theorem box17503_11_gram880_right_eq : splitChild? row17503Orientation.signs box17503_11_gram880_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram880_right := by decide +kernel

private def box17503_11_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram880_left.bind (run row17503Orientation.signs 1 0xa381))).map Grid.toRows)
private def box17503_11_gram881_run0 : Option (Grid 11) := box17503_11_gram881_run0Rows.map Grid.ofRows
private theorem box17503_11_gram881_run0_eq : (box17503_11_gram880_left.bind (run row17503Orientation.signs 1 0xa381)) = box17503_11_gram881_run0 := by decide +kernel

private theorem box17503_11_gram881_run : box17503_11_gram880_left.bind (run row17503Orientation.signs 1 0xa381) = box17503_11_gram881_run0 :=
  box17503_11_gram881_run0_eq

private def box17503_11_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram881_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram881_left : Option (Grid 11) := box17503_11_gram881_leftRows.map Grid.ofRows
private theorem box17503_11_gram881_left_eq : splitChild? row17503Orientation.signs box17503_11_gram881_run0 0 0 1 10 (112041907122222) false = box17503_11_gram881_left := by decide +kernel

private def box17503_11_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram881_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram881_right : Option (Grid 11) := box17503_11_gram881_rightRows.map Grid.ofRows
private theorem box17503_11_gram881_right_eq : splitChild? row17503Orientation.signs box17503_11_gram881_run0 0 0 1 10 (112041907122222) true = box17503_11_gram881_right := by decide +kernel

private def box17503_11_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram881_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a884a1a081a041))).map Grid.toRows)
private def box17503_11_gram882_run0 : Option (Grid 11) := box17503_11_gram882_run0Rows.map Grid.ofRows
private theorem box17503_11_gram882_run0_eq : (box17503_11_gram881_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a884a1a081a041)) = box17503_11_gram882_run0 := by decide +kernel

private def box17503_11_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram882_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a28572a182a021a0a28582a0a980a2859041))).map Grid.toRows)
private def box17503_11_gram882_run8 : Option (Grid 11) := box17503_11_gram882_run8Rows.map Grid.ofRows
private theorem box17503_11_gram882_run8_eq : (box17503_11_gram882_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a28572a182a021a0a28582a0a980a2859041)) = box17503_11_gram882_run8 := by decide +kernel

private def box17503_11_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram882_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a285))).map Grid.toRows)
private def box17503_11_gram882_run16 : Option (Grid 11) := box17503_11_gram882_run16Rows.map Grid.ofRows
private theorem box17503_11_gram882_run16_eq : (box17503_11_gram882_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a285)) = box17503_11_gram882_run16 := by decide +kernel

private def box17503_11_gram882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram882_run16.bind (run row17503Orientation.signs 6 0x809490a2905292a190a1a941))).map Grid.toRows)
private def box17503_11_gram882_run24 : Option (Grid 11) := box17503_11_gram882_run24Rows.map Grid.ofRows
private theorem box17503_11_gram882_run24_eq : (box17503_11_gram882_run16.bind (run row17503Orientation.signs 6 0x809490a2905292a190a1a941)) = box17503_11_gram882_run24 := by decide +kernel

private theorem box17503_11_gram882_run : box17503_11_gram881_left.bind (run row17503Orientation.signs 30 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a884a1a081a041) = box17503_11_gram882_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a884a1a081a041 box17503_11_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a28572a182a021a0a28582a0a980a2859041 box17503_11_gram882_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a285 box17503_11_gram882_run16_eq (box17503_11_gram882_run24_eq)))

def box17503_11_gram882 : Tree 11 := .close 30 0x809490a2905292a190a1a94191a2a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a884a1a081a041
private theorem box17503_11_gram882_checked : box17503_11_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram881_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram882_run (by decide +kernel)

private def box17503_11_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram881_right.bind (run row17503Orientation.signs 8 0xa251904191a851a891a451a440a1a081a031))).map Grid.toRows)
private def box17503_11_gram883_run0 : Option (Grid 11) := box17503_11_gram883_run0Rows.map Grid.ofRows
private theorem box17503_11_gram883_run0_eq : (box17503_11_gram881_right.bind (run row17503Orientation.signs 8 0xa251904191a851a891a451a440a1a081a031)) = box17503_11_gram883_run0 := by decide +kernel

private def box17503_11_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram883_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_11_gram883_run8 : Option (Grid 11) := box17503_11_gram883_run8Rows.map Grid.ofRows
private theorem box17503_11_gram883_run8_eq : (box17503_11_gram883_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_11_gram883_run8 := by decide +kernel

private theorem box17503_11_gram883_run : box17503_11_gram881_right.bind (run row17503Orientation.signs 9 0xa251904191a851a891a451a440a1a081a031) = box17503_11_gram883_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa251904191a851a891a451a440a1a081a031 box17503_11_gram883_run0_eq (box17503_11_gram883_run8_eq)

private def box17503_11_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram883_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram883_left : Option (Grid 11) := box17503_11_gram883_leftRows.map Grid.ofRows
private theorem box17503_11_gram883_left_eq : splitChild? row17503Orientation.signs box17503_11_gram883_run8 0 0 1 8 (138831440114157) false = box17503_11_gram883_left := by decide +kernel

private def box17503_11_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram883_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram883_right : Option (Grid 11) := box17503_11_gram883_rightRows.map Grid.ofRows
private theorem box17503_11_gram883_right_eq : splitChild? row17503Orientation.signs box17503_11_gram883_run8 0 0 1 8 (138831440114157) true = box17503_11_gram883_right := by decide +kernel

private def box17503_11_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram883_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a285954354a1938143819081408182a053a850a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram884_run0 : Option (Grid 11) := box17503_11_gram884_run0Rows.map Grid.ofRows
private theorem box17503_11_gram884_run0_eq : (box17503_11_gram883_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a285954354a1938143819081408182a053a850a8918484a190a1a981a0818031)) = box17503_11_gram884_run0 := by decide +kernel

private def box17503_11_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram884_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a285954354a1938143819081408182a0))).map Grid.toRows)
private def box17503_11_gram884_run8 : Option (Grid 11) := box17503_11_gram884_run8Rows.map Grid.ofRows
private theorem box17503_11_gram884_run8_eq : (box17503_11_gram884_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a285954354a1938143819081408182a0)) = box17503_11_gram884_run8 := by decide +kernel

private def box17503_11_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram884_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a121a0a980))).map Grid.toRows)
private def box17503_11_gram884_run16 : Option (Grid 11) := box17503_11_gram884_run16Rows.map Grid.ofRows
private theorem box17503_11_gram884_run16_eq : (box17503_11_gram884_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a121a0a980)) = box17503_11_gram884_run16 := by decide +kernel

private theorem box17503_11_gram884_run : box17503_11_gram883_left.bind (run row17503Orientation.signs 22 0x809490a2905292a121a0a980a285954354a1938143819081408182a053a850a8918484a190a1a981a0818031) = box17503_11_gram884_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a121a0a980a285954354a1938143819081408182a053a850a8918484a190a1a981a0818031 box17503_11_gram884_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a121a0a980a285954354a1938143819081408182a0 box17503_11_gram884_run8_eq (box17503_11_gram884_run16_eq))

def box17503_11_gram884 : Tree 11 := .close 22 0x809490a2905292a121a0a980a285954354a1938143819081408182a053a850a8918484a190a1a981a0818031
private theorem box17503_11_gram884_checked : box17503_11_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram883_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram884_run (by decide +kernel)

private def box17503_11_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram883_right.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a2905292a121a0a28582a0a980a285954354a182a053a891a850a8908484a190a140a1a98193814381a0818031))).map Grid.toRows)
private def box17503_11_gram885_run0 : Option (Grid 11) := box17503_11_gram885_run0Rows.map Grid.ofRows
private theorem box17503_11_gram885_run0_eq : (box17503_11_gram883_right.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a2905292a121a0a28582a0a980a285954354a182a053a891a850a8908484a190a140a1a98193814381a0818031)) = box17503_11_gram885_run0 := by decide +kernel

private def box17503_11_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram885_run0.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a2905292a121a0a28582a0a980a285954354a182a053a891a850a89084))).map Grid.toRows)
private def box17503_11_gram885_run8 : Option (Grid 11) := box17503_11_gram885_run8Rows.map Grid.ofRows
private theorem box17503_11_gram885_run8_eq : (box17503_11_gram885_run0.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a2905292a121a0a28582a0a980a285954354a182a053a891a850a89084)) = box17503_11_gram885_run8 := by decide +kernel

private def box17503_11_gram885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram885_run8.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a2905292a121a0a28582a0a980))).map Grid.toRows)
private def box17503_11_gram885_run16 : Option (Grid 11) := box17503_11_gram885_run16Rows.map Grid.ofRows
private theorem box17503_11_gram885_run16_eq : (box17503_11_gram885_run8.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a2905292a121a0a28582a0a980)) = box17503_11_gram885_run16 := by decide +kernel

private def box17503_11_gram885_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram885_run16.bind (run row17503Orientation.signs 5 0x908490a2a94184909180))).map Grid.toRows)
private def box17503_11_gram885_run24 : Option (Grid 11) := box17503_11_gram885_run24Rows.map Grid.ofRows
private theorem box17503_11_gram885_run24_eq : (box17503_11_gram885_run16.bind (run row17503Orientation.signs 5 0x908490a2a94184909180)) = box17503_11_gram885_run24 := by decide +kernel

private theorem box17503_11_gram885_run : box17503_11_gram883_right.bind (run row17503Orientation.signs 29 0x908490a2a94184909180409890a2905292a121a0a28582a0a980a285954354a182a053a891a850a8908484a190a140a1a98193814381a0818031) = box17503_11_gram885_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x908490a2a94184909180409890a2905292a121a0a28582a0a980a285954354a182a053a891a850a8908484a190a140a1a98193814381a0818031 box17503_11_gram885_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x908490a2a94184909180409890a2905292a121a0a28582a0a980a285954354a182a053a891a850a89084 box17503_11_gram885_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x908490a2a94184909180409890a2905292a121a0a28582a0a980 box17503_11_gram885_run16_eq (box17503_11_gram885_run24_eq)))

def box17503_11_gram885 : Tree 11 := .close 29 0x908490a2a94184909180409890a2905292a121a0a28582a0a980a285954354a182a053a891a850a8908484a190a140a1a98193814381a0818031
private theorem box17503_11_gram885_checked : box17503_11_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram883_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram885_run (by decide +kernel)

def box17503_11_gram883 : Tree 11 := .split 9 0xa251904191a851a891a451a440a1a081a031 1 8 (138831440114157) box17503_11_gram884 box17503_11_gram885
private theorem box17503_11_gram883_checked : box17503_11_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram881_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram883_run box17503_11_gram883_left_eq box17503_11_gram883_right_eq box17503_11_gram884_checked box17503_11_gram885_checked

def box17503_11_gram881 : Tree 11 := .split 1 0xa381 1 10 (112041907122222) box17503_11_gram882 box17503_11_gram883
private theorem box17503_11_gram881_checked : box17503_11_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram880_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram881_run box17503_11_gram881_left_eq box17503_11_gram881_right_eq box17503_11_gram882_checked box17503_11_gram883_checked

private def box17503_11_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram880_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_11_gram886_run0 : Option (Grid 11) := box17503_11_gram886_run0Rows.map Grid.ofRows
private theorem box17503_11_gram886_run0_eq : (box17503_11_gram880_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_11_gram886_run0 := by decide +kernel

private theorem box17503_11_gram886_run : box17503_11_gram880_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_11_gram886_run0 :=
  box17503_11_gram886_run0_eq

private def box17503_11_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram886_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram886_left : Option (Grid 11) := box17503_11_gram886_leftRows.map Grid.ofRows
private theorem box17503_11_gram886_left_eq : splitChild? row17503Orientation.signs box17503_11_gram886_run0 0 0 1 10 (112041907122222) false = box17503_11_gram886_left := by decide +kernel

private def box17503_11_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram886_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram886_right : Option (Grid 11) := box17503_11_gram886_rightRows.map Grid.ofRows
private theorem box17503_11_gram886_right_eq : splitChild? row17503Orientation.signs box17503_11_gram886_run0 0 0 1 10 (112041907122222) true = box17503_11_gram886_right := by decide +kernel

private def box17503_11_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram886_left.bind (run row17503Orientation.signs 8 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a042a021a0a28582a0a28582a087a1a981a25151a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_11_gram887_run0 : Option (Grid 11) := box17503_11_gram887_run0Rows.map Grid.ofRows
private theorem box17503_11_gram887_run0_eq : (box17503_11_gram886_left.bind (run row17503Orientation.signs 8 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a042a021a0a28582a0a28582a087a1a981a25151a8918487a384a1a381a081a371)) = box17503_11_gram887_run0 := by decide +kernel

private def box17503_11_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram887_run0.bind (run row17503Orientation.signs 8 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a042a021a0a28582a0a28582a087a1a981))).map Grid.toRows)
private def box17503_11_gram887_run8 : Option (Grid 11) := box17503_11_gram887_run8Rows.map Grid.ofRows
private theorem box17503_11_gram887_run8_eq : (box17503_11_gram887_run0.bind (run row17503Orientation.signs 8 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a042a021a0a28582a0a28582a087a1a981)) = box17503_11_gram887_run8 := by decide +kernel

private def box17503_11_gram887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram887_run8.bind (run row17503Orientation.signs 8 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a0))).map Grid.toRows)
private def box17503_11_gram887_run16 : Option (Grid 11) := box17503_11_gram887_run16Rows.map Grid.ofRows
private theorem box17503_11_gram887_run16_eq : (box17503_11_gram887_run8.bind (run row17503Orientation.signs 8 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a0)) = box17503_11_gram887_run16 := by decide +kernel

private def box17503_11_gram887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram887_run16.bind (run row17503Orientation.signs 8 0x21a77296a28521a4829492a142a1978121a0a980))).map Grid.toRows)
private def box17503_11_gram887_run24 : Option (Grid 11) := box17503_11_gram887_run24Rows.map Grid.ofRows
private theorem box17503_11_gram887_run24_eq : (box17503_11_gram887_run16.bind (run row17503Orientation.signs 8 0x21a77296a28521a4829492a142a1978121a0a980)) = box17503_11_gram887_run24 := by decide +kernel

private def box17503_11_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram887_run24.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_11_gram887_run32 : Option (Grid 11) := box17503_11_gram887_run32Rows.map Grid.ofRows
private theorem box17503_11_gram887_run32_eq : (box17503_11_gram887_run24.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_11_gram887_run32 := by decide +kernel

private theorem box17503_11_gram887_run : box17503_11_gram886_left.bind (run row17503Orientation.signs 34 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a042a021a0a28582a0a28582a087a1a981a25151a8918487a384a1a381a081a371) = box17503_11_gram887_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a042a021a0a28582a0a28582a087a1a981a25151a8918487a384a1a381a081a371 box17503_11_gram887_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a042a021a0a28582a0a28582a087a1a981 box17503_11_gram887_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a0 box17503_11_gram887_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28521a4829492a142a1978121a0a980 box17503_11_gram887_run24_eq (box17503_11_gram887_run32_eq))))

def box17503_11_gram887 : Tree 11 := .close 34 0x21a77296a28521a4829492a142a1978121a0a98042989276a28591a292a172a1904182a042a021a0a28582a0a28582a087a1a981a25151a8918487a384a1a381a081a371
private theorem box17503_11_gram887_checked : box17503_11_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram886_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram887_run (by decide +kernel)

private def box17503_11_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram886_right.bind (run row17503Orientation.signs 8 0x53a8a28582a0a28582a0a28582a054a1a25151a891a451a4a081))).map Grid.toRows)
private def box17503_11_gram888_run0 : Option (Grid 11) := box17503_11_gram888_run0Rows.map Grid.ofRows
private theorem box17503_11_gram888_run0_eq : (box17503_11_gram886_right.bind (run row17503Orientation.signs 8 0x53a8a28582a0a28582a0a28582a054a1a25151a891a451a4a081)) = box17503_11_gram888_run0 := by decide +kernel

private def box17503_11_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram888_run0.bind (run row17503Orientation.signs 5 0x53a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram888_run8 : Option (Grid 11) := box17503_11_gram888_run8Rows.map Grid.ofRows
private theorem box17503_11_gram888_run8_eq : (box17503_11_gram888_run0.bind (run row17503Orientation.signs 5 0x53a8a28582a0a28582a0)) = box17503_11_gram888_run8 := by decide +kernel

private theorem box17503_11_gram888_run : box17503_11_gram886_right.bind (run row17503Orientation.signs 13 0x53a8a28582a0a28582a0a28582a054a1a25151a891a451a4a081) = box17503_11_gram888_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x53a8a28582a0a28582a0a28582a054a1a25151a891a451a4a081 box17503_11_gram888_run0_eq (box17503_11_gram888_run8_eq)

private def box17503_11_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram888_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram888_left : Option (Grid 11) := box17503_11_gram888_leftRows.map Grid.ofRows
private theorem box17503_11_gram888_left_eq : splitChild? row17503Orientation.signs box17503_11_gram888_run8 0 0 1 8 (138831440114157) false = box17503_11_gram888_left := by decide +kernel

private def box17503_11_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram888_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram888_right : Option (Grid 11) := box17503_11_gram888_rightRows.map Grid.ofRows
private theorem box17503_11_gram888_right_eq : splitChild? row17503Orientation.signs box17503_11_gram888_run8 0 0 1 8 (138831440114157) true = box17503_11_gram888_right := by decide +kernel

private def box17503_11_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram888_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a891849083954384a193814381a081))).map Grid.toRows)
private def box17503_11_gram889_run0 : Option (Grid 11) := box17503_11_gram889_run0Rows.map Grid.ofRows
private theorem box17503_11_gram889_run0_eq : (box17503_11_gram888_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a891849083954384a193814381a081)) = box17503_11_gram889_run0 := by decide +kernel

private def box17503_11_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram889_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0))).map Grid.toRows)
private def box17503_11_gram889_run8 : Option (Grid 11) := box17503_11_gram889_run8Rows.map Grid.ofRows
private theorem box17503_11_gram889_run8_eq : (box17503_11_gram889_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0)) = box17503_11_gram889_run8 := by decide +kernel

private theorem box17503_11_gram889_run : box17503_11_gram888_left.bind (run row17503Orientation.signs 15 0x809490a2905292a1a981408121a050a891849083954384a193814381a081) = box17503_11_gram889_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a981408121a050a891849083954384a193814381a081 box17503_11_gram889_run0_eq (box17503_11_gram889_run8_eq)

def box17503_11_gram889 : Tree 11 := .close 15 0x809490a2905292a1a981408121a050a891849083954384a193814381a081
private theorem box17503_11_gram889_checked : box17503_11_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram888_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram889_run (by decide +kernel)

private def box17503_11_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram888_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram890_run0 : Option (Grid 11) := box17503_11_gram890_run0Rows.map Grid.ofRows
private theorem box17503_11_gram890_run0_eq : (box17503_11_gram888_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a050a89184954384a193814381a0818031)) = box17503_11_gram890_run0 := by decide +kernel

private def box17503_11_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram890_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a0))).map Grid.toRows)
private def box17503_11_gram890_run8 : Option (Grid 11) := box17503_11_gram890_run8Rows.map Grid.ofRows
private theorem box17503_11_gram890_run8_eq : (box17503_11_gram890_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9814081903121a0)) = box17503_11_gram890_run8 := by decide +kernel

private theorem box17503_11_gram890_run : box17503_11_gram888_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1a9814081903121a050a89184954384a193814381a0818031) = box17503_11_gram890_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a9814081903121a050a89184954384a193814381a0818031 box17503_11_gram890_run0_eq (box17503_11_gram890_run8_eq)

def box17503_11_gram890 : Tree 11 := .close 16 0x809490a2905292a1a9814081903121a050a89184954384a193814381a0818031
private theorem box17503_11_gram890_checked : box17503_11_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram888_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram890_run (by decide +kernel)

def box17503_11_gram888 : Tree 11 := .split 13 0x53a8a28582a0a28582a0a28582a054a1a25151a891a451a4a081 1 8 (138831440114157) box17503_11_gram889 box17503_11_gram890
private theorem box17503_11_gram888_checked : box17503_11_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram886_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram888_run box17503_11_gram888_left_eq box17503_11_gram888_right_eq box17503_11_gram889_checked box17503_11_gram890_checked

def box17503_11_gram886 : Tree 11 := .split 2 0xa083a381 1 10 (112041907122222) box17503_11_gram887 box17503_11_gram888
private theorem box17503_11_gram886_checked : box17503_11_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram880_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram886_run box17503_11_gram886_left_eq box17503_11_gram886_right_eq box17503_11_gram887_checked box17503_11_gram888_checked

def box17503_11_gram880 : Tree 11 := .split 3 0x408184a18031 8 10 (-112041907122223) box17503_11_gram881 box17503_11_gram886
private theorem box17503_11_gram880_checked : box17503_11_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram872_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram880_run box17503_11_gram880_left_eq box17503_11_gram880_right_eq box17503_11_gram881_checked box17503_11_gram886_checked

def box17503_11_gram872 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram873 box17503_11_gram880
theorem box17503_11_gram872_checked : box17503_11_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram871_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram872_run box17503_11_gram872_left_eq box17503_11_gram872_right_eq box17503_11_gram873_checked box17503_11_gram880_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
