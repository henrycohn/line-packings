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
private theorem box17503_14_gram455_run : box17503_14_gram454_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram454_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram454_left

private def box17503_14_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram454_left 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram455_left : Option (Grid 11) := box17503_14_gram455_leftRows.map Grid.ofRows
private theorem box17503_14_gram455_left_eq : splitChild? row17503Orientation.signs box17503_14_gram454_left 0 0 1 10 (89710961707705) false = box17503_14_gram455_left := by decide +kernel

private def box17503_14_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram454_left 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram455_right : Option (Grid 11) := box17503_14_gram455_rightRows.map Grid.ofRows
private theorem box17503_14_gram455_right_eq : splitChild? row17503Orientation.signs box17503_14_gram454_left 0 0 1 10 (89710961707705) true = box17503_14_gram455_right := by decide +kernel

private theorem box17503_14_gram456_run : box17503_14_gram455_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram455_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram455_left

private def box17503_14_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram455_left 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram456_left : Option (Grid 11) := box17503_14_gram456_leftRows.map Grid.ofRows
private theorem box17503_14_gram456_left_eq : splitChild? row17503Orientation.signs box17503_14_gram455_left 0 0 8 10 (-114367572421611) false = box17503_14_gram456_left := by decide +kernel

private def box17503_14_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram455_left 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram456_right : Option (Grid 11) := box17503_14_gram456_rightRows.map Grid.ofRows
private theorem box17503_14_gram456_right_eq : splitChild? row17503Orientation.signs box17503_14_gram455_left 0 0 8 10 (-114367572421611) true = box17503_14_gram456_right := by decide +kernel

private def box17503_14_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram456_left.bind (run row17503Orientation.signs 3 0xa03153a8a381))).map Grid.toRows)
private def box17503_14_gram457_run0 : Option (Grid 11) := box17503_14_gram457_run0Rows.map Grid.ofRows
private theorem box17503_14_gram457_run0_eq : (box17503_14_gram456_left.bind (run row17503Orientation.signs 3 0xa03153a8a381)) = box17503_14_gram457_run0 := by decide +kernel

private theorem box17503_14_gram457_run : box17503_14_gram456_left.bind (run row17503Orientation.signs 3 0xa03153a8a381) = box17503_14_gram457_run0 :=
  box17503_14_gram457_run0_eq

private def box17503_14_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram457_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram457_left : Option (Grid 11) := box17503_14_gram457_leftRows.map Grid.ofRows
private theorem box17503_14_gram457_left_eq : splitChild? row17503Orientation.signs box17503_14_gram457_run0 0 0 1 8 (164730420639040) false = box17503_14_gram457_left := by decide +kernel

private def box17503_14_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram457_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram457_right : Option (Grid 11) := box17503_14_gram457_rightRows.map Grid.ofRows
private theorem box17503_14_gram457_right_eq : splitChild? row17503Orientation.signs box17503_14_gram457_run0 0 0 1 8 (164730420639040) true = box17503_14_gram457_right := by decide +kernel

private def box17503_14_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram457_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a175a190a1a98143814081a251903151a8918487a3518384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram458_run0 : Option (Grid 11) := box17503_14_gram458_run0Rows.map Grid.ofRows
private theorem box17503_14_gram458_run0_eq : (box17503_14_gram457_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a175a190a1a98143814081a251903151a8918487a3518384a1a3819381a0818031)) = box17503_14_gram458_run0 := by decide +kernel

private def box17503_14_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram458_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a175a190a1a98143814081a251903151a8))).map Grid.toRows)
private def box17503_14_gram458_run8 : Option (Grid 11) := box17503_14_gram458_run8Rows.map Grid.ofRows
private theorem box17503_14_gram458_run8_eq : (box17503_14_gram458_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a175a190a1a98143814081a251903151a8)) = box17503_14_gram458_run8 := by decide +kernel

private def box17503_14_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram458_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a1))).map Grid.toRows)
private def box17503_14_gram458_run16 : Option (Grid 11) := box17503_14_gram458_run16Rows.map Grid.ofRows
private theorem box17503_14_gram458_run16_eq : (box17503_14_gram458_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a1)) = box17503_14_gram458_run16 := by decide +kernel

private def box17503_14_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram458_run16.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251))).map Grid.toRows)
private def box17503_14_gram458_run24 : Option (Grid 11) := box17503_14_gram458_run24Rows.map Grid.ofRows
private theorem box17503_14_gram458_run24_eq : (box17503_14_gram458_run16.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251)) = box17503_14_gram458_run24 := by decide +kernel

private def box17503_14_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram458_run24.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_14_gram458_run32 : Option (Grid 11) := box17503_14_gram458_run32Rows.map Grid.ofRows
private theorem box17503_14_gram458_run32_eq : (box17503_14_gram458_run24.bind (run row17503Orientation.signs 1 0x2198)) = box17503_14_gram458_run32 := by decide +kernel

private theorem box17503_14_gram458_run : box17503_14_gram457_left.bind (run row17503Orientation.signs 33 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a175a190a1a98143814081a251903151a8918487a3518384a1a3819381a0818031) = box17503_14_gram458_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a175a190a1a98143814081a251903151a8918487a3518384a1a3819381a0818031 box17503_14_gram458_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a175a190a1a98143814081a251903151a8 box17503_14_gram458_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a1 box17503_14_gram458_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x219882a721a772969276a28597a192a1a251 box17503_14_gram458_run24_eq (box17503_14_gram458_run32_eq))))

def box17503_14_gram458 : Tree 11 := .close 33 0x219882a721a772969276a28597a192a1a251725182a021a0a98082a59084904387a175a190a1a98143814081a251903151a8918487a3518384a1a3819381a0818031
private theorem box17503_14_gram458_checked : box17503_14_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram457_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram458_run (by decide +kernel)

private def box17503_14_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram457_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a097a175a1a251a98051a8908490a1a9419041512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram459_run0 : Option (Grid 11) := box17503_14_gram459_run0Rows.map Grid.ofRows
private theorem box17503_14_gram459_run0_eq : (box17503_14_gram457_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a097a175a1a251a98051a8908490a1a9419041512050a8918484a140a1a0818031)) = box17503_14_gram459_run0 := by decide +kernel

private def box17503_14_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram459_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a097a175a1a251a98051a8908490a1a941))).map Grid.toRows)
private def box17503_14_gram459_run8 : Option (Grid 11) := box17503_14_gram459_run8Rows.map Grid.ofRows
private theorem box17503_14_gram459_run8_eq : (box17503_14_gram459_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a097a175a1a251a98051a8908490a1a941)) = box17503_14_gram459_run8 := by decide +kernel

private def box17503_14_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram459_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a0))).map Grid.toRows)
private def box17503_14_gram459_run16 : Option (Grid 11) := box17503_14_gram459_run16Rows.map Grid.ofRows
private theorem box17503_14_gram459_run16_eq : (box17503_14_gram459_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a0)) = box17503_14_gram459_run16 := by decide +kernel

private def box17503_14_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram459_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419276a28591a2a251))).map Grid.toRows)
private def box17503_14_gram459_run24 : Option (Grid 11) := box17503_14_gram459_run24Rows.map Grid.ofRows
private theorem box17503_14_gram459_run24_eq : (box17503_14_gram459_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419276a28591a2a251)) = box17503_14_gram459_run24 := by decide +kernel

private def box17503_14_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram459_run24.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_14_gram459_run32 : Option (Grid 11) := box17503_14_gram459_run32Rows.map Grid.ofRows
private theorem box17503_14_gram459_run32_eq : (box17503_14_gram459_run24.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_14_gram459_run32 := by decide +kernel

private theorem box17503_14_gram459_run : box17503_14_gram457_right.bind (run row17503Orientation.signs 34 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a097a175a1a251a98051a8908490a1a9419041512050a8918484a140a1a0818031) = box17503_14_gram459_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a097a175a1a251a98051a8908490a1a9419041512050a8918484a140a1a0818031 box17503_14_gram459_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a097a175a1a251a98051a8908490a1a941 box17503_14_gram459_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a0 box17503_14_gram459_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490a2905292a1a9419276a28591a2a251 box17503_14_gram459_run24_eq (box17503_14_gram459_run32_eq))))

def box17503_14_gram459 : Tree 11 := .close 34 0x4098809490a2905292a1a9419276a28591a2a251725182a021a09276a285725182a021a097a175a1a251a98051a8908490a1a9419041512050a8918484a140a1a0818031
private theorem box17503_14_gram459_checked : box17503_14_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram457_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram459_run (by decide +kernel)

def box17503_14_gram457 : Tree 11 := .split 3 0xa03153a8a381 1 8 (164730420639040) box17503_14_gram458 box17503_14_gram459
private theorem box17503_14_gram457_checked : box17503_14_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram456_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram457_run box17503_14_gram457_left_eq box17503_14_gram457_right_eq box17503_14_gram458_checked box17503_14_gram459_checked

private def box17503_14_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram456_right.bind (run row17503Orientation.signs 7 0x75a1a25151a8518353a8a083a381))).map Grid.toRows)
private def box17503_14_gram460_run0 : Option (Grid 11) := box17503_14_gram460_run0Rows.map Grid.ofRows
private theorem box17503_14_gram460_run0_eq : (box17503_14_gram456_right.bind (run row17503Orientation.signs 7 0x75a1a25151a8518353a8a083a381)) = box17503_14_gram460_run0 := by decide +kernel

private theorem box17503_14_gram460_run : box17503_14_gram456_right.bind (run row17503Orientation.signs 7 0x75a1a25151a8518353a8a083a381) = box17503_14_gram460_run0 :=
  box17503_14_gram460_run0_eq

private def box17503_14_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram460_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram460_left : Option (Grid 11) := box17503_14_gram460_leftRows.map Grid.ofRows
private theorem box17503_14_gram460_left_eq : splitChild? row17503Orientation.signs box17503_14_gram460_run0 0 0 1 8 (164730420639040) false = box17503_14_gram460_left := by decide +kernel

private def box17503_14_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram460_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram460_right : Option (Grid 11) := box17503_14_gram460_rightRows.map Grid.ofRows
private theorem box17503_14_gram460_right_eq : splitChild? row17503Orientation.signs box17503_14_gram460_run0 0 0 1 8 (164730420639040) true = box17503_14_gram460_right := by decide +kernel

private def box17503_14_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram460_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram461_run0 : Option (Grid 11) := box17503_14_gram461_run0Rows.map Grid.ofRows
private theorem box17503_14_gram461_run0_eq : (box17503_14_gram460_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031)) = box17503_14_gram461_run0 := by decide +kernel

private def box17503_14_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram461_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a1a981))).map Grid.toRows)
private def box17503_14_gram461_run8 : Option (Grid 11) := box17503_14_gram461_run8Rows.map Grid.ofRows
private theorem box17503_14_gram461_run8_eq : (box17503_14_gram461_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a1a981)) = box17503_14_gram461_run8 := by decide +kernel

private theorem box17503_14_gram461_run : box17503_14_gram460_left.bind (run row17503Orientation.signs 14 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031) = box17503_14_gram461_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031 box17503_14_gram461_run0_eq (box17503_14_gram461_run8_eq)

def box17503_14_gram461 : Tree 11 := .close 14 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031
private theorem box17503_14_gram461_checked : box17503_14_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram460_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram461_run (by decide +kernel)

private def box17503_14_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram460_right.bind (run row17503Orientation.signs 8 0xa19291729762a94297a192a142a1a25172514251a92121a021a9429872969276a28597a154a192a1a981a251725182a021a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram462_run0 : Option (Grid 11) := box17503_14_gram462_run0Rows.map Grid.ofRows
private theorem box17503_14_gram462_run0_eq : (box17503_14_gram460_right.bind (run row17503Orientation.signs 8 0xa19291729762a94297a192a142a1a25172514251a92121a021a9429872969276a28597a154a192a1a981a251725182a021a051a8918484a1a0818031)) = box17503_14_gram462_run0 := by decide +kernel

private def box17503_14_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram462_run0.bind (run row17503Orientation.signs 8 0xa19291729762a94297a192a142a1a25172514251a92121a021a9429872969276a28597a154a192a1a981a251))).map Grid.toRows)
private def box17503_14_gram462_run8 : Option (Grid 11) := box17503_14_gram462_run8Rows.map Grid.ofRows
private theorem box17503_14_gram462_run8_eq : (box17503_14_gram462_run0.bind (run row17503Orientation.signs 8 0xa19291729762a94297a192a142a1a25172514251a92121a021a9429872969276a28597a154a192a1a981a251)) = box17503_14_gram462_run8 := by decide +kernel

private def box17503_14_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram462_run8.bind (run row17503Orientation.signs 8 0xa19291729762a94297a192a142a1a25172514251a92121a021a94298))).map Grid.toRows)
private def box17503_14_gram462_run16 : Option (Grid 11) := box17503_14_gram462_run16Rows.map Grid.ofRows
private theorem box17503_14_gram462_run16_eq : (box17503_14_gram462_run8.bind (run row17503Orientation.signs 8 0xa19291729762a94297a192a142a1a25172514251a92121a021a94298)) = box17503_14_gram462_run16 := by decide +kernel

private def box17503_14_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram462_run16.bind (run row17503Orientation.signs 6 0xa19291729762a94297a192a1))).map Grid.toRows)
private def box17503_14_gram462_run24 : Option (Grid 11) := box17503_14_gram462_run24Rows.map Grid.ofRows
private theorem box17503_14_gram462_run24_eq : (box17503_14_gram462_run16.bind (run row17503Orientation.signs 6 0xa19291729762a94297a192a1)) = box17503_14_gram462_run24 := by decide +kernel

private theorem box17503_14_gram462_run : box17503_14_gram460_right.bind (run row17503Orientation.signs 30 0xa19291729762a94297a192a142a1a25172514251a92121a021a9429872969276a28597a154a192a1a981a251725182a021a051a8918484a1a0818031) = box17503_14_gram462_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa19291729762a94297a192a142a1a25172514251a92121a021a9429872969276a28597a154a192a1a981a251725182a021a051a8918484a1a0818031 box17503_14_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa19291729762a94297a192a142a1a25172514251a92121a021a9429872969276a28597a154a192a1a981a251 box17503_14_gram462_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa19291729762a94297a192a142a1a25172514251a92121a021a94298 box17503_14_gram462_run16_eq (box17503_14_gram462_run24_eq)))

def box17503_14_gram462 : Tree 11 := .close 30 0xa19291729762a94297a192a142a1a25172514251a92121a021a9429872969276a28597a154a192a1a981a251725182a021a051a8918484a1a0818031
private theorem box17503_14_gram462_checked : box17503_14_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram460_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram462_run (by decide +kernel)

def box17503_14_gram460 : Tree 11 := .split 7 0x75a1a25151a8518353a8a083a381 1 8 (164730420639040) box17503_14_gram461 box17503_14_gram462
private theorem box17503_14_gram460_checked : box17503_14_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram456_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram460_run box17503_14_gram460_left_eq box17503_14_gram460_right_eq box17503_14_gram461_checked box17503_14_gram462_checked

def box17503_14_gram456 : Tree 11 := .split 0 0x0 8 10 (-114367572421611) box17503_14_gram457 box17503_14_gram460
private theorem box17503_14_gram456_checked : box17503_14_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram455_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram456_run box17503_14_gram456_left_eq box17503_14_gram456_right_eq box17503_14_gram457_checked box17503_14_gram460_checked

private def box17503_14_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram455_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram463_run0 : Option (Grid 11) := box17503_14_gram463_run0Rows.map Grid.ofRows
private theorem box17503_14_gram463_run0_eq : (box17503_14_gram455_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram463_run0 := by decide +kernel

private theorem box17503_14_gram463_run : box17503_14_gram455_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram463_run0 :=
  box17503_14_gram463_run0_eq

private def box17503_14_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram463_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram463_left : Option (Grid 11) := box17503_14_gram463_leftRows.map Grid.ofRows
private theorem box17503_14_gram463_left_eq : splitChild? row17503Orientation.signs box17503_14_gram463_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram463_left := by decide +kernel

private def box17503_14_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram463_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram463_right : Option (Grid 11) := box17503_14_gram463_rightRows.map Grid.ofRows
private theorem box17503_14_gram463_right_eq : splitChild? row17503Orientation.signs box17503_14_gram463_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram463_right := by decide +kernel

private def box17503_14_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram463_left.bind (run row17503Orientation.signs 6 0xa04140314381a285918484a1))).map Grid.toRows)
private def box17503_14_gram464_run0 : Option (Grid 11) := box17503_14_gram464_run0Rows.map Grid.ofRows
private theorem box17503_14_gram464_run0_eq : (box17503_14_gram463_left.bind (run row17503Orientation.signs 6 0xa04140314381a285918484a1)) = box17503_14_gram464_run0 := by decide +kernel

private theorem box17503_14_gram464_run : box17503_14_gram463_left.bind (run row17503Orientation.signs 6 0xa04140314381a285918484a1) = box17503_14_gram464_run0 :=
  box17503_14_gram464_run0_eq

private def box17503_14_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram464_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram464_left : Option (Grid 11) := box17503_14_gram464_leftRows.map Grid.ofRows
private theorem box17503_14_gram464_left_eq : splitChild? row17503Orientation.signs box17503_14_gram464_run0 0 0 1 8 (164730420639040) false = box17503_14_gram464_left := by decide +kernel

private def box17503_14_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram464_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram464_right : Option (Grid 11) := box17503_14_gram464_rightRows.map Grid.ofRows
private theorem box17503_14_gram464_right_eq : splitChild? row17503Orientation.signs box17503_14_gram464_run0 0 0 1 8 (164730420639040) true = box17503_14_gram464_right := by decide +kernel

private def box17503_14_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram464_left.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a9809084954354a190a1a9814081a251215053a851a850a89184908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram465_run0 : Option (Grid 11) := box17503_14_gram465_run0Rows.map Grid.ofRows
private theorem box17503_14_gram465_run0_eq : (box17503_14_gram464_left.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a9809084954354a190a1a9814081a251215053a851a850a89184908384a1a3819381a0818031)) = box17503_14_gram465_run0 := by decide +kernel

private def box17503_14_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram465_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a9809084954354a190a1a9814081a251215053a851a8))).map Grid.toRows)
private def box17503_14_gram465_run8 : Option (Grid 11) := box17503_14_gram465_run8Rows.map Grid.ofRows
private theorem box17503_14_gram465_run8_eq : (box17503_14_gram465_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a9809084954354a190a1a9814081a251215053a851a8)) = box17503_14_gram465_run8 := by decide +kernel

private def box17503_14_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram465_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a98090849543))).map Grid.toRows)
private def box17503_14_gram465_run16 : Option (Grid 11) := box17503_14_gram465_run16Rows.map Grid.ofRows
private theorem box17503_14_gram465_run16_eq : (box17503_14_gram465_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a98090849543)) = box17503_14_gram465_run16 := by decide +kernel

private def box17503_14_gram465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram465_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a172a121a0a285))).map Grid.toRows)
private def box17503_14_gram465_run24 : Option (Grid 11) := box17503_14_gram465_run24Rows.map Grid.ofRows
private theorem box17503_14_gram465_run24_eq : (box17503_14_gram465_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a172a121a0a285)) = box17503_14_gram465_run24 := by decide +kernel

private def box17503_14_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram465_run24.bind (run row17503Orientation.signs 5 0x809490a2a941a0419180))).map Grid.toRows)
private def box17503_14_gram465_run32 : Option (Grid 11) := box17503_14_gram465_run32Rows.map Grid.ofRows
private theorem box17503_14_gram465_run32_eq : (box17503_14_gram465_run24.bind (run row17503Orientation.signs 5 0x809490a2a941a0419180)) = box17503_14_gram465_run32 := by decide +kernel

private theorem box17503_14_gram465_run : box17503_14_gram464_left.bind (run row17503Orientation.signs 37 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a9809084954354a190a1a9814081a251215053a851a850a89184908384a1a3819381a0818031) = box17503_14_gram465_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a9809084954354a190a1a9814081a251215053a851a850a89184908384a1a3819381a0818031 box17503_14_gram465_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a9809084954354a190a1a9814081a251215053a851a8 box17503_14_gram465_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a98090849543 box17503_14_gram465_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2a941a04191804098927690a2905292a172a121a0a285 box17503_14_gram465_run24_eq (box17503_14_gram465_run32_eq))))

def box17503_14_gram465 : Tree 11 := .close 37 0x809490a2a941a04191804098927690a2905292a172a121a0a28591a282a021a0a28582a0a9809084954354a190a1a9814081a251215053a851a850a89184908384a1a3819381a0818031
private theorem box17503_14_gram465_checked : box17503_14_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram464_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram465_run (by decide +kernel)

private def box17503_14_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram464_right.bind (run row17503Orientation.signs 6 0x90a1a941904191a8a0818031))).map Grid.toRows)
private def box17503_14_gram466_run0 : Option (Grid 11) := box17503_14_gram466_run0Rows.map Grid.ofRows
private theorem box17503_14_gram466_run0_eq : (box17503_14_gram464_right.bind (run row17503Orientation.signs 6 0x90a1a941904191a8a0818031)) = box17503_14_gram466_run0 := by decide +kernel

private theorem box17503_14_gram466_run : box17503_14_gram464_right.bind (run row17503Orientation.signs 6 0x90a1a941904191a8a0818031) = box17503_14_gram466_run0 :=
  box17503_14_gram466_run0_eq

private def box17503_14_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram466_run0 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram466_left : Option (Grid 11) := box17503_14_gram466_leftRows.map Grid.ofRows
private theorem box17503_14_gram466_left_eq : splitChild? row17503Orientation.signs box17503_14_gram466_run0 0 0 1 10 (95875114386181) false = box17503_14_gram466_left := by decide +kernel

private def box17503_14_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram466_run0 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram466_right : Option (Grid 11) := box17503_14_gram466_rightRows.map Grid.ofRows
private theorem box17503_14_gram466_right_eq : splitChild? row17503Orientation.signs box17503_14_gram466_run0 0 0 1 10 (95875114386181) true = box17503_14_gram466_right := by decide +kernel

private def box17503_14_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram466_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276a251725121a097a175a1a251a94121a051a850a89184908484a140a1a081))).map Grid.toRows)
private def box17503_14_gram467_run0 : Option (Grid 11) := box17503_14_gram467_run0Rows.map Grid.ofRows
private theorem box17503_14_gram467_run0_eq : (box17503_14_gram466_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276a251725121a097a175a1a251a94121a051a850a89184908484a140a1a081)) = box17503_14_gram467_run0 := by decide +kernel

private def box17503_14_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram467_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276a251725121a097a175a1a251a941))).map Grid.toRows)
private def box17503_14_gram467_run8 : Option (Grid 11) := box17503_14_gram467_run8Rows.map Grid.ofRows
private theorem box17503_14_gram467_run8_eq : (box17503_14_gram467_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276a251725121a097a175a1a251a941)) = box17503_14_gram467_run8 := by decide +kernel

private def box17503_14_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram467_run8.bind (run row17503Orientation.signs 7 0x809490a2a092905292a1a25121a0))).map Grid.toRows)
private def box17503_14_gram467_run16 : Option (Grid 11) := box17503_14_gram467_run16Rows.map Grid.ofRows
private theorem box17503_14_gram467_run16_eq : (box17503_14_gram467_run8.bind (run row17503Orientation.signs 7 0x809490a2a092905292a1a25121a0)) = box17503_14_gram467_run16 := by decide +kernel

private theorem box17503_14_gram467_run : box17503_14_gram466_left.bind (run row17503Orientation.signs 23 0x809490a2a092905292a1a25121a09276a251725121a097a175a1a251a94121a051a850a89184908484a140a1a081) = box17503_14_gram467_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2a092905292a1a25121a09276a251725121a097a175a1a251a94121a051a850a89184908484a140a1a081 box17503_14_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2a092905292a1a25121a09276a251725121a097a175a1a251a941 box17503_14_gram467_run8_eq (box17503_14_gram467_run16_eq))

def box17503_14_gram467 : Tree 11 := .close 23 0x809490a2a092905292a1a25121a09276a251725121a097a175a1a251a94121a051a850a89184908484a140a1a081
private theorem box17503_14_gram467_checked : box17503_14_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram466_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram467_run (by decide +kernel)

private def box17503_14_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram466_right.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a0a25121a087a575a1a25151a8a94121a0512050a891a4a081))).map Grid.toRows)
private def box17503_14_gram468_run0 : Option (Grid 11) := box17503_14_gram468_run0Rows.map Grid.ofRows
private theorem box17503_14_gram468_run0_eq : (box17503_14_gram466_right.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a0a25121a087a575a1a25151a8a94121a0512050a891a4a081)) = box17503_14_gram468_run0 := by decide +kernel

private def box17503_14_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram468_run0.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a0a25121a087a575a1))).map Grid.toRows)
private def box17503_14_gram468_run8 : Option (Grid 11) := box17503_14_gram468_run8Rows.map Grid.ofRows
private theorem box17503_14_gram468_run8_eq : (box17503_14_gram468_run0.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a25121a0a25121a087a575a1)) = box17503_14_gram468_run8 := by decide +kernel

private def box17503_14_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram468_run8.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a2858231))).map Grid.toRows)
private def box17503_14_gram468_run16 : Option (Grid 11) := box17503_14_gram468_run16Rows.map Grid.ofRows
private theorem box17503_14_gram468_run16_eq : (box17503_14_gram468_run8.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a2858231)) = box17503_14_gram468_run16 := by decide +kernel

private def box17503_14_gram468_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram468_run16.bind (run row17503Orientation.signs 2 0xa2858231))).map Grid.toRows)
private def box17503_14_gram468_run24 : Option (Grid 11) := box17503_14_gram468_run24Rows.map Grid.ofRows
private theorem box17503_14_gram468_run24_eq : (box17503_14_gram468_run16.bind (run row17503Orientation.signs 2 0xa2858231)) = box17503_14_gram468_run24 := by decide +kernel

private theorem box17503_14_gram468_run : box17503_14_gram466_right.bind (run row17503Orientation.signs 26 0xa2858231321021a0a285823121a03210a285823121a03210a25121a0a25121a087a575a1a25151a8a94121a0512050a891a4a081) = box17503_14_gram468_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa2858231321021a0a285823121a03210a285823121a03210a25121a0a25121a087a575a1a25151a8a94121a0512050a891a4a081 box17503_14_gram468_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa2858231321021a0a285823121a03210a285823121a03210a25121a0a25121a087a575a1 box17503_14_gram468_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa2858231321021a0a285823121a03210a2858231 box17503_14_gram468_run16_eq (box17503_14_gram468_run24_eq)))

private def box17503_14_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram468_run24 0 0 8 10 (-120531725100088) false).map Grid.toRows)
private def box17503_14_gram468_left : Option (Grid 11) := box17503_14_gram468_leftRows.map Grid.ofRows
private theorem box17503_14_gram468_left_eq : splitChild? row17503Orientation.signs box17503_14_gram468_run24 0 0 8 10 (-120531725100088) false = box17503_14_gram468_left := by decide +kernel

private def box17503_14_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram468_run24 0 0 8 10 (-120531725100088) true).map Grid.toRows)
private def box17503_14_gram468_right : Option (Grid 11) := box17503_14_gram468_rightRows.map Grid.ofRows
private theorem box17503_14_gram468_right_eq : splitChild? row17503Orientation.signs box17503_14_gram468_run24 0 0 8 10 (-120531725100088) true = box17503_14_gram468_right := by decide +kernel

private def box17503_14_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram468_left.bind (run row17503Orientation.signs 8 0x219882a721a7a29772969276a2857183976297a187a192a1a2517251a941823121a0321091a851a8729682a5a285718387a192a1a081823121a0))).map Grid.toRows)
private def box17503_14_gram469_run0 : Option (Grid 11) := box17503_14_gram469_run0Rows.map Grid.ofRows
private theorem box17503_14_gram469_run0_eq : (box17503_14_gram468_left.bind (run row17503Orientation.signs 8 0x219882a721a7a29772969276a2857183976297a187a192a1a2517251a941823121a0321091a851a8729682a5a285718387a192a1a081823121a0)) = box17503_14_gram469_run0 := by decide +kernel

private def box17503_14_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram469_run0.bind (run row17503Orientation.signs 8 0x219882a721a7a29772969276a2857183976297a187a192a1a2517251a941823121a0321091a851a87296))).map Grid.toRows)
private def box17503_14_gram469_run8 : Option (Grid 11) := box17503_14_gram469_run8Rows.map Grid.ofRows
private theorem box17503_14_gram469_run8_eq : (box17503_14_gram469_run0.bind (run row17503Orientation.signs 8 0x219882a721a7a29772969276a2857183976297a187a192a1a2517251a941823121a0321091a851a87296)) = box17503_14_gram469_run8 := by decide +kernel

private def box17503_14_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram469_run8.bind (run row17503Orientation.signs 8 0x219882a721a7a29772969276a2857183976297a187a192a1a251))).map Grid.toRows)
private def box17503_14_gram469_run16 : Option (Grid 11) := box17503_14_gram469_run16Rows.map Grid.ofRows
private theorem box17503_14_gram469_run16_eq : (box17503_14_gram469_run8.bind (run row17503Orientation.signs 8 0x219882a721a7a29772969276a2857183976297a187a192a1a251)) = box17503_14_gram469_run16 := by decide +kernel

private def box17503_14_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram469_run16.bind (run row17503Orientation.signs 5 0x219882a721a7a2977296))).map Grid.toRows)
private def box17503_14_gram469_run24 : Option (Grid 11) := box17503_14_gram469_run24Rows.map Grid.ofRows
private theorem box17503_14_gram469_run24_eq : (box17503_14_gram469_run16.bind (run row17503Orientation.signs 5 0x219882a721a7a2977296)) = box17503_14_gram469_run24 := by decide +kernel

private theorem box17503_14_gram469_run : box17503_14_gram468_left.bind (run row17503Orientation.signs 29 0x219882a721a7a29772969276a2857183976297a187a192a1a2517251a941823121a0321091a851a8729682a5a285718387a192a1a081823121a0) = box17503_14_gram469_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x219882a721a7a29772969276a2857183976297a187a192a1a2517251a941823121a0321091a851a8729682a5a285718387a192a1a081823121a0 box17503_14_gram469_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x219882a721a7a29772969276a2857183976297a187a192a1a2517251a941823121a0321091a851a87296 box17503_14_gram469_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x219882a721a7a29772969276a2857183976297a187a192a1a251 box17503_14_gram469_run16_eq (box17503_14_gram469_run24_eq)))

def box17503_14_gram469 : Tree 11 := .close 29 0x219882a721a7a29772969276a2857183976297a187a192a1a2517251a941823121a0321091a851a8729682a5a285718387a192a1a081823121a0
private theorem box17503_14_gram469_checked : box17503_14_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram468_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram469_run (by decide +kernel)

private def box17503_14_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram468_right.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a051a89184718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram470_run0 : Option (Grid 11) := box17503_14_gram470_run0Rows.map Grid.ofRows
private theorem box17503_14_gram470_run0_eq : (box17503_14_gram468_right.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a051a89184718387a184a1a081)) = box17503_14_gram470_run0 := by decide +kernel

private def box17503_14_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram470_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a251))).map Grid.toRows)
private def box17503_14_gram470_run8 : Option (Grid 11) := box17503_14_gram470_run8Rows.map Grid.ofRows
private theorem box17503_14_gram470_run8_eq : (box17503_14_gram470_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a251)) = box17503_14_gram470_run8 := by decide +kernel

private theorem box17503_14_gram470_run : box17503_14_gram468_right.bind (run row17503Orientation.signs 12 0x927697a192a1a251725121a051a89184718387a184a1a081) = box17503_14_gram470_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a251725121a051a89184718387a184a1a081 box17503_14_gram470_run0_eq (box17503_14_gram470_run8_eq)

def box17503_14_gram470 : Tree 11 := .close 12 0x927697a192a1a251725121a051a89184718387a184a1a081
private theorem box17503_14_gram470_checked : box17503_14_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram468_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram470_run (by decide +kernel)

def box17503_14_gram468 : Tree 11 := .split 26 0xa2858231321021a0a285823121a03210a285823121a03210a25121a0a25121a087a575a1a25151a8a94121a0512050a891a4a081 8 10 (-120531725100088) box17503_14_gram469 box17503_14_gram470
private theorem box17503_14_gram468_checked : box17503_14_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram466_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram468_run box17503_14_gram468_left_eq box17503_14_gram468_right_eq box17503_14_gram469_checked box17503_14_gram470_checked

def box17503_14_gram466 : Tree 11 := .split 6 0x90a1a941904191a8a0818031 1 10 (95875114386181) box17503_14_gram467 box17503_14_gram468
private theorem box17503_14_gram466_checked : box17503_14_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram464_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram466_run box17503_14_gram466_left_eq box17503_14_gram466_right_eq box17503_14_gram467_checked box17503_14_gram468_checked

def box17503_14_gram464 : Tree 11 := .split 6 0xa04140314381a285918484a1 1 8 (164730420639040) box17503_14_gram465 box17503_14_gram466
private theorem box17503_14_gram464_checked : box17503_14_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram463_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram464_run box17503_14_gram464_left_eq box17503_14_gram464_right_eq box17503_14_gram465_checked box17503_14_gram466_checked

private def box17503_14_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram463_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_14_gram471_run0 : Option (Grid 11) := box17503_14_gram471_run0Rows.map Grid.ofRows
private theorem box17503_14_gram471_run0_eq : (box17503_14_gram463_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_14_gram471_run0 := by decide +kernel

private theorem box17503_14_gram471_run : box17503_14_gram463_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_14_gram471_run0 :=
  box17503_14_gram471_run0_eq

private def box17503_14_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram471_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram471_left : Option (Grid 11) := box17503_14_gram471_leftRows.map Grid.ofRows
private theorem box17503_14_gram471_left_eq : splitChild? row17503Orientation.signs box17503_14_gram471_run0 0 0 1 8 (164730420639040) false = box17503_14_gram471_left := by decide +kernel

private def box17503_14_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram471_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram471_right : Option (Grid 11) := box17503_14_gram471_rightRows.map Grid.ofRows
private theorem box17503_14_gram471_right_eq : splitChild? row17503Orientation.signs box17503_14_gram471_run0 0 0 1 8 (164730420639040) true = box17503_14_gram471_right := by decide +kernel

private def box17503_14_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram471_left.bind (run row17503Orientation.signs 8 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084904375a1938143814081a2519031215051a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_14_gram472_run0 : Option (Grid 11) := box17503_14_gram472_run0Rows.map Grid.ofRows
private theorem box17503_14_gram472_run0_eq : (box17503_14_gram471_left.bind (run row17503Orientation.signs 8 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084904375a1938143814081a2519031215051a850a89384918484a14381a0818031)) = box17503_14_gram472_run0 := by decide +kernel

private def box17503_14_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram472_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084904375a1938143814081a25190312150))).map Grid.toRows)
private def box17503_14_gram472_run8 : Option (Grid 11) := box17503_14_gram472_run8Rows.map Grid.ofRows
private theorem box17503_14_gram472_run8_eq : (box17503_14_gram472_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084904375a1938143814081a25190312150)) = box17503_14_gram472_run8 := by decide +kernel

private def box17503_14_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram472_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084))).map Grid.toRows)
private def box17503_14_gram472_run16 : Option (Grid 11) := box17503_14_gram472_run16Rows.map Grid.ofRows
private theorem box17503_14_gram472_run16_eq : (box17503_14_gram472_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084)) = box17503_14_gram472_run16 := by decide +kernel

private def box17503_14_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram472_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a251a92142a021a05120321021a942989276))).map Grid.toRows)
private def box17503_14_gram472_run24 : Option (Grid 11) := box17503_14_gram472_run24Rows.map Grid.ofRows
private theorem box17503_14_gram472_run24_eq : (box17503_14_gram472_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a251a92142a021a05120321021a942989276)) = box17503_14_gram472_run24 := by decide +kernel

private def box17503_14_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram472_run24.bind (run row17503Orientation.signs 4 0x943292a142a1a251))).map Grid.toRows)
private def box17503_14_gram472_run32 : Option (Grid 11) := box17503_14_gram472_run32Rows.map Grid.ofRows
private theorem box17503_14_gram472_run32_eq : (box17503_14_gram472_run24.bind (run row17503Orientation.signs 4 0x943292a142a1a251)) = box17503_14_gram472_run32 := by decide +kernel

private theorem box17503_14_gram472_run : box17503_14_gram471_left.bind (run row17503Orientation.signs 36 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084904375a1938143814081a2519031215051a850a89384918484a14381a0818031) = box17503_14_gram472_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084904375a1938143814081a2519031215051a850a89384918484a14381a0818031 box17503_14_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084904375a1938143814081a25190312150 box17503_14_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084 box17503_14_gram472_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x943292a142a1a251a92142a021a05120321021a942989276 box17503_14_gram472_run24_eq (box17503_14_gram472_run32_eq))))

def box17503_14_gram472 : Tree 11 := .close 36 0x943292a142a1a251a92142a021a05120321021a942989276a28597a192a1725182a021a0a9809084904375a1938143814081a2519031215051a850a89384918484a14381a0818031
private theorem box17503_14_gram472_checked : box17503_14_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram471_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram472_run (by decide +kernel)

private def box17503_14_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram471_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a980908475a190a1a251a941903191a851a8918487a384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram473_run0 : Option (Grid 11) := box17503_14_gram473_run0Rows.map Grid.ofRows
private theorem box17503_14_gram473_run0_eq : (box17503_14_gram471_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a980908475a190a1a251a941903191a851a8918487a384a140a1a3819381a0818031)) = box17503_14_gram473_run0 := by decide +kernel

private def box17503_14_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram473_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a980908475a190a1a251a941903191a851a8))).map Grid.toRows)
private def box17503_14_gram473_run8 : Option (Grid 11) := box17503_14_gram473_run8Rows.map Grid.ofRows
private theorem box17503_14_gram473_run8_eq : (box17503_14_gram473_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a980908475a190a1a251a941903191a851a8)) = box17503_14_gram473_run8 := by decide +kernel

private def box17503_14_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram473_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a980))).map Grid.toRows)
private def box17503_14_gram473_run16 : Option (Grid 11) := box17503_14_gram473_run16Rows.map Grid.ofRows
private theorem box17503_14_gram473_run16_eq : (box17503_14_gram473_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a980)) = box17503_14_gram473_run16 := by decide +kernel

private theorem box17503_14_gram473_run : box17503_14_gram471_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a042a0a980908475a190a1a251a941903191a851a8918487a384a140a1a3819381a0818031) = box17503_14_gram473_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a042a0a980908475a190a1a251a941903191a851a8918487a384a140a1a3819381a0818031 box17503_14_gram473_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a042a0a980908475a190a1a251a941903191a851a8 box17503_14_gram473_run8_eq (box17503_14_gram473_run16_eq))

private def box17503_14_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram473_run16 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram473_left : Option (Grid 11) := box17503_14_gram473_leftRows.map Grid.ofRows
private theorem box17503_14_gram473_left_eq : splitChild? row17503Orientation.signs box17503_14_gram473_run16 0 0 1 10 (95875114386181) false = box17503_14_gram473_left := by decide +kernel

private def box17503_14_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram473_run16 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram473_right : Option (Grid 11) := box17503_14_gram473_rightRows.map Grid.ofRows
private theorem box17503_14_gram473_right_eq : splitChild? row17503Orientation.signs box17503_14_gram473_run16 0 0 1 10 (95875114386181) true = box17503_14_gram473_right := by decide +kernel

private def box17503_14_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram473_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a92121a051a872969276918497a175a184a192a172a1a08121a0))).map Grid.toRows)
private def box17503_14_gram474_run0 : Option (Grid 11) := box17503_14_gram474_run0Rows.map Grid.ofRows
private theorem box17503_14_gram474_run0_eq : (box17503_14_gram473_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a92121a051a872969276918497a175a184a192a172a1a08121a0)) = box17503_14_gram474_run0 := by decide +kernel

private def box17503_14_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram474_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a92121a051a872969276))).map Grid.toRows)
private def box17503_14_gram474_run8 : Option (Grid 11) := box17503_14_gram474_run8Rows.map Grid.ofRows
private theorem box17503_14_gram474_run8_eq : (box17503_14_gram474_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a92121a051a872969276)) = box17503_14_gram474_run8 := by decide +kernel

private def box17503_14_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram474_run8.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_14_gram474_run16 : Option (Grid 11) := box17503_14_gram474_run16Rows.map Grid.ofRows
private theorem box17503_14_gram474_run16_eq : (box17503_14_gram474_run8.bind (run row17503Orientation.signs 1 0x9762)) = box17503_14_gram474_run16 := by decide +kernel

private theorem box17503_14_gram474_run : box17503_14_gram473_left.bind (run row17503Orientation.signs 17 0x976297a192a17251a92121a051a872969276918497a175a184a192a172a1a08121a0) = box17503_14_gram474_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x976297a192a17251a92121a051a872969276918497a175a184a192a172a1a08121a0 box17503_14_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a17251a92121a051a872969276 box17503_14_gram474_run8_eq (box17503_14_gram474_run16_eq))

def box17503_14_gram474 : Tree 11 := .close 17 0x976297a192a17251a92121a051a872969276918497a175a184a192a172a1a08121a0
private theorem box17503_14_gram474_checked : box17503_14_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram473_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram474_run (by decide +kernel)

private def box17503_14_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram473_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a17251a94121a091a8918487a184a1))).map Grid.toRows)
private def box17503_14_gram475_run0 : Option (Grid 11) := box17503_14_gram475_run0Rows.map Grid.ofRows
private theorem box17503_14_gram475_run0_eq : (box17503_14_gram473_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a142a17251a94121a091a8918487a184a1)) = box17503_14_gram475_run0 := by decide +kernel

private def box17503_14_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram475_run0.bind (run row17503Orientation.signs 6 0x429882a77296927697a192a1))).map Grid.toRows)
private def box17503_14_gram475_run8 : Option (Grid 11) := box17503_14_gram475_run8Rows.map Grid.ofRows
private theorem box17503_14_gram475_run8_eq : (box17503_14_gram475_run0.bind (run row17503Orientation.signs 6 0x429882a77296927697a192a1)) = box17503_14_gram475_run8 := by decide +kernel

private theorem box17503_14_gram475_run : box17503_14_gram473_right.bind (run row17503Orientation.signs 14 0x429882a77296927697a192a142a17251a94121a091a8918487a184a1) = box17503_14_gram475_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x429882a77296927697a192a142a17251a94121a091a8918487a184a1 box17503_14_gram475_run0_eq (box17503_14_gram475_run8_eq)

def box17503_14_gram475 : Tree 11 := .close 14 0x429882a77296927697a192a142a17251a94121a091a8918487a184a1
private theorem box17503_14_gram475_checked : box17503_14_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram473_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram475_run (by decide +kernel)

def box17503_14_gram473 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a042a0a980908475a190a1a251a941903191a851a8918487a384a140a1a3819381a0818031 1 10 (95875114386181) box17503_14_gram474 box17503_14_gram475
private theorem box17503_14_gram473_checked : box17503_14_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram471_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram473_run box17503_14_gram473_left_eq box17503_14_gram473_right_eq box17503_14_gram474_checked box17503_14_gram475_checked

def box17503_14_gram471 : Tree 11 := .split 2 0xa031a381 1 8 (164730420639040) box17503_14_gram472 box17503_14_gram473
private theorem box17503_14_gram471_checked : box17503_14_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram463_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram471_run box17503_14_gram471_left_eq box17503_14_gram471_right_eq box17503_14_gram472_checked box17503_14_gram473_checked

def box17503_14_gram463 : Tree 11 := .split 1 0x51a4 8 10 (-114367572421611) box17503_14_gram464 box17503_14_gram471
private theorem box17503_14_gram463_checked : box17503_14_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram455_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram463_run box17503_14_gram463_left_eq box17503_14_gram463_right_eq box17503_14_gram464_checked box17503_14_gram471_checked

def box17503_14_gram455 : Tree 11 := .split 0 0x0 1 10 (89710961707705) box17503_14_gram456 box17503_14_gram463
theorem box17503_14_gram455_checked : box17503_14_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram454_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram455_run box17503_14_gram455_left_eq box17503_14_gram455_right_eq box17503_14_gram456_checked box17503_14_gram463_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
