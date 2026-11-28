module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram498_run : box17503_5_gram497_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram497_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram497_left

private def box17503_5_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram497_left 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram498_left : Option (Grid 11) := box17503_5_gram498_leftRows.map Grid.ofRows
private theorem box17503_5_gram498_left_eq : splitChild? row17503Orientation.signs box17503_5_gram497_left 0 0 8 10 (-120189499548354) false = box17503_5_gram498_left := by decide +kernel

private def box17503_5_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram497_left 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram498_right : Option (Grid 11) := box17503_5_gram498_rightRows.map Grid.ofRows
private theorem box17503_5_gram498_right_eq : splitChild? row17503Orientation.signs box17503_5_gram497_left 0 0 8 10 (-120189499548354) true = box17503_5_gram498_right := by decide +kernel

private def box17503_5_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram498_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_5_gram499_run0 : Option (Grid 11) := box17503_5_gram499_run0Rows.map Grid.ofRows
private theorem box17503_5_gram499_run0_eq : (box17503_5_gram498_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_5_gram499_run0 := by decide +kernel

private theorem box17503_5_gram499_run : box17503_5_gram498_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_5_gram499_run0 :=
  box17503_5_gram499_run0_eq

private def box17503_5_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram499_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram499_left : Option (Grid 11) := box17503_5_gram499_leftRows.map Grid.ofRows
private theorem box17503_5_gram499_left_eq : splitChild? row17503Orientation.signs box17503_5_gram499_run0 0 0 1 8 (122614586246532) false = box17503_5_gram499_left := by decide +kernel

private def box17503_5_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram499_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram499_right : Option (Grid 11) := box17503_5_gram499_rightRows.map Grid.ofRows
private theorem box17503_5_gram499_right_eq : splitChild? row17503Orientation.signs box17503_5_gram499_run0 0 0 1 8 (122614586246532) true = box17503_5_gram499_right := by decide +kernel

private def box17503_5_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram499_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031))).map Grid.toRows)
private def box17503_5_gram500_run0 : Option (Grid 11) := box17503_5_gram500_run0Rows.map Grid.ofRows
private theorem box17503_5_gram500_run0_eq : (box17503_5_gram499_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031)) = box17503_5_gram500_run0 := by decide +kernel

private theorem box17503_5_gram500_run : box17503_5_gram499_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031) = box17503_5_gram500_run0 :=
  box17503_5_gram500_run0_eq

private def box17503_5_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram500_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram500_left : Option (Grid 11) := box17503_5_gram500_leftRows.map Grid.ofRows
private theorem box17503_5_gram500_left_eq : splitChild? row17503Orientation.signs box17503_5_gram500_run0 0 0 1 10 (107421595418691) false = box17503_5_gram500_left := by decide +kernel

private def box17503_5_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram500_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram500_right : Option (Grid 11) := box17503_5_gram500_rightRows.map Grid.ofRows
private theorem box17503_5_gram500_right_eq : splitChild? row17503Orientation.signs box17503_5_gram500_run0 0 0 1 10 (107421595418691) true = box17503_5_gram500_right := by decide +kernel

private def box17503_5_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram500_left.bind (run row17503Orientation.signs 8 0x92769781725190415187918475a1873184a05187718387a175a1408175a851a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_5_gram501_run0 : Option (Grid 11) := box17503_5_gram501_run0Rows.map Grid.ofRows
private theorem box17503_5_gram501_run0_eq : (box17503_5_gram500_left.bind (run row17503Orientation.signs 8 0x92769781725190415187918475a1873184a05187718387a175a1408175a851a887a384a1a381a081a371)) = box17503_5_gram501_run0 := by decide +kernel

private def box17503_5_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram501_run0.bind (run row17503Orientation.signs 8 0x92769781725190415187918475a1873184a05187718387a175a1))).map Grid.toRows)
private def box17503_5_gram501_run8 : Option (Grid 11) := box17503_5_gram501_run8Rows.map Grid.ofRows
private theorem box17503_5_gram501_run8_eq : (box17503_5_gram501_run0.bind (run row17503Orientation.signs 8 0x92769781725190415187918475a1873184a05187718387a175a1)) = box17503_5_gram501_run8 := by decide +kernel

private def box17503_5_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram501_run8.bind (run row17503Orientation.signs 5 0x92769781725190415187))).map Grid.toRows)
private def box17503_5_gram501_run16 : Option (Grid 11) := box17503_5_gram501_run16Rows.map Grid.ofRows
private theorem box17503_5_gram501_run16_eq : (box17503_5_gram501_run8.bind (run row17503Orientation.signs 5 0x92769781725190415187)) = box17503_5_gram501_run16 := by decide +kernel

private theorem box17503_5_gram501_run : box17503_5_gram500_left.bind (run row17503Orientation.signs 21 0x92769781725190415187918475a1873184a05187718387a175a1408175a851a887a384a1a381a081a371) = box17503_5_gram501_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x92769781725190415187918475a1873184a05187718387a175a1408175a851a887a384a1a381a081a371 box17503_5_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x92769781725190415187918475a1873184a05187718387a175a1 box17503_5_gram501_run8_eq (box17503_5_gram501_run16_eq))

private def box17503_5_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram501_run16 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram501_left : Option (Grid 11) := box17503_5_gram501_leftRows.map Grid.ofRows
private theorem box17503_5_gram501_left_eq : splitChild? row17503Orientation.signs box17503_5_gram501_run16 0 0 8 10 (-132957403678016) false = box17503_5_gram501_left := by decide +kernel

private def box17503_5_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram501_run16 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram501_right : Option (Grid 11) := box17503_5_gram501_rightRows.map Grid.ofRows
private theorem box17503_5_gram501_right_eq : splitChild? row17503Orientation.signs box17503_5_gram501_run16 0 0 8 10 (-132957403678016) true = box17503_5_gram501_right := by decide +kernel

private def box17503_5_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram501_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a28140818271a251a980218051a850a882a59184a08184a0))).map Grid.toRows)
private def box17503_5_gram502_run0 : Option (Grid 11) := box17503_5_gram502_run0Rows.map Grid.ofRows
private theorem box17503_5_gram502_run0_eq : (box17503_5_gram501_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a28140818271a251a980218051a850a882a59184a08184a0)) = box17503_5_gram502_run0 := by decide +kernel

private def box17503_5_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram502_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a28140818271a251))).map Grid.toRows)
private def box17503_5_gram502_run8 : Option (Grid 11) := box17503_5_gram502_run8Rows.map Grid.ofRows
private theorem box17503_5_gram502_run8_eq : (box17503_5_gram502_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a28140818271a251)) = box17503_5_gram502_run8 := by decide +kernel

private def box17503_5_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram502_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_5_gram502_run16 : Option (Grid 11) := box17503_5_gram502_run16Rows.map Grid.ofRows
private theorem box17503_5_gram502_run16_eq : (box17503_5_gram502_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_5_gram502_run16 := by decide +kernel

private theorem box17503_5_gram502_run : box17503_5_gram501_left.bind (run row17503Orientation.signs 18 0x809490a2a082905292a182a1a28140818271a251a980218051a850a882a59184a08184a0) = box17503_5_gram502_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2a082905292a182a1a28140818271a251a980218051a850a882a59184a08184a0 box17503_5_gram502_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2a082905292a182a1a28140818271a251 box17503_5_gram502_run8_eq (box17503_5_gram502_run16_eq))

def box17503_5_gram502 : Tree 11 := .close 18 0x809490a2a082905292a182a1a28140818271a251a980218051a850a882a59184a08184a0
private theorem box17503_5_gram502_checked : box17503_5_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram501_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram502_run (by decide +kernel)

private def box17503_5_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram501_right.bind (run row17503Orientation.signs 8 0x21a7a28721877296a285728575a192a182a1a9819781a251215051a850a85187a0879184718350a287a184a1a081))).map Grid.toRows)
private def box17503_5_gram503_run0 : Option (Grid 11) := box17503_5_gram503_run0Rows.map Grid.ofRows
private theorem box17503_5_gram503_run0_eq : (box17503_5_gram501_right.bind (run row17503Orientation.signs 8 0x21a7a28721877296a285728575a192a182a1a9819781a251215051a850a85187a0879184718350a287a184a1a081)) = box17503_5_gram503_run0 := by decide +kernel

private def box17503_5_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram503_run0.bind (run row17503Orientation.signs 8 0x21a7a28721877296a285728575a192a182a1a9819781a251215051a850a8))).map Grid.toRows)
private def box17503_5_gram503_run8 : Option (Grid 11) := box17503_5_gram503_run8Rows.map Grid.ofRows
private theorem box17503_5_gram503_run8_eq : (box17503_5_gram503_run0.bind (run row17503Orientation.signs 8 0x21a7a28721877296a285728575a192a182a1a9819781a251215051a850a8)) = box17503_5_gram503_run8 := by decide +kernel

private def box17503_5_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram503_run8.bind (run row17503Orientation.signs 7 0x21a7a28721877296a285728575a1))).map Grid.toRows)
private def box17503_5_gram503_run16 : Option (Grid 11) := box17503_5_gram503_run16Rows.map Grid.ofRows
private theorem box17503_5_gram503_run16_eq : (box17503_5_gram503_run8.bind (run row17503Orientation.signs 7 0x21a7a28721877296a285728575a1)) = box17503_5_gram503_run16 := by decide +kernel

private theorem box17503_5_gram503_run : box17503_5_gram501_right.bind (run row17503Orientation.signs 23 0x21a7a28721877296a285728575a192a182a1a9819781a251215051a850a85187a0879184718350a287a184a1a081) = box17503_5_gram503_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7a28721877296a285728575a192a182a1a9819781a251215051a850a85187a0879184718350a287a184a1a081 box17503_5_gram503_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7a28721877296a285728575a192a182a1a9819781a251215051a850a8 box17503_5_gram503_run8_eq (box17503_5_gram503_run16_eq))

def box17503_5_gram503 : Tree 11 := .close 23 0x21a7a28721877296a285728575a192a182a1a9819781a251215051a850a85187a0879184718350a287a184a1a081
private theorem box17503_5_gram503_checked : box17503_5_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram501_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram503_run (by decide +kernel)

def box17503_5_gram501 : Tree 11 := .split 21 0x92769781725190415187918475a1873184a05187718387a175a1408175a851a887a384a1a381a081a371 8 10 (-132957403678016) box17503_5_gram502 box17503_5_gram503
private theorem box17503_5_gram501_checked : box17503_5_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram500_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram501_run box17503_5_gram501_left_eq box17503_5_gram501_right_eq box17503_5_gram502_checked box17503_5_gram503_checked

private def box17503_5_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram500_right.bind (run row17503Orientation.signs 4 0x9041408151a484a1))).map Grid.toRows)
private def box17503_5_gram504_run0 : Option (Grid 11) := box17503_5_gram504_run0Rows.map Grid.ofRows
private theorem box17503_5_gram504_run0_eq : (box17503_5_gram500_right.bind (run row17503Orientation.signs 4 0x9041408151a484a1)) = box17503_5_gram504_run0 := by decide +kernel

private theorem box17503_5_gram504_run : box17503_5_gram500_right.bind (run row17503Orientation.signs 4 0x9041408151a484a1) = box17503_5_gram504_run0 :=
  box17503_5_gram504_run0_eq

private def box17503_5_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram504_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram504_left : Option (Grid 11) := box17503_5_gram504_leftRows.map Grid.ofRows
private theorem box17503_5_gram504_left_eq : splitChild? row17503Orientation.signs box17503_5_gram504_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram504_left := by decide +kernel

private def box17503_5_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram504_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram504_right : Option (Grid 11) := box17503_5_gram504_rightRows.map Grid.ofRows
private theorem box17503_5_gram504_right_eq : splitChild? row17503Orientation.signs box17503_5_gram504_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram504_right := by decide +kernel

private def box17503_5_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram504_left.bind (run row17503Orientation.signs 8 0x4296927672a5a2859781928182a0648042809184605287a175a192a142a14081a25184a042a0a980218075a851a850a882a5a28587a3a381a081))).map Grid.toRows)
private def box17503_5_gram505_run0 : Option (Grid 11) := box17503_5_gram505_run0Rows.map Grid.ofRows
private theorem box17503_5_gram505_run0_eq : (box17503_5_gram504_left.bind (run row17503Orientation.signs 8 0x4296927672a5a2859781928182a0648042809184605287a175a192a142a14081a25184a042a0a980218075a851a850a882a5a28587a3a381a081)) = box17503_5_gram505_run0 := by decide +kernel

private def box17503_5_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram505_run0.bind (run row17503Orientation.signs 8 0x4296927672a5a2859781928182a0648042809184605287a175a192a142a14081a25184a042a0a9802180))).map Grid.toRows)
private def box17503_5_gram505_run8 : Option (Grid 11) := box17503_5_gram505_run8Rows.map Grid.ofRows
private theorem box17503_5_gram505_run8_eq : (box17503_5_gram505_run0.bind (run row17503Orientation.signs 8 0x4296927672a5a2859781928182a0648042809184605287a175a192a142a14081a25184a042a0a9802180)) = box17503_5_gram505_run8 := by decide +kernel

private def box17503_5_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram505_run8.bind (run row17503Orientation.signs 8 0x4296927672a5a2859781928182a0648042809184605287a175a1))).map Grid.toRows)
private def box17503_5_gram505_run16 : Option (Grid 11) := box17503_5_gram505_run16Rows.map Grid.ofRows
private theorem box17503_5_gram505_run16_eq : (box17503_5_gram505_run8.bind (run row17503Orientation.signs 8 0x4296927672a5a2859781928182a0648042809184605287a175a1)) = box17503_5_gram505_run16 := by decide +kernel

private def box17503_5_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram505_run16.bind (run row17503Orientation.signs 5 0x4296927672a5a2859781))).map Grid.toRows)
private def box17503_5_gram505_run24 : Option (Grid 11) := box17503_5_gram505_run24Rows.map Grid.ofRows
private theorem box17503_5_gram505_run24_eq : (box17503_5_gram505_run16.bind (run row17503Orientation.signs 5 0x4296927672a5a2859781)) = box17503_5_gram505_run24 := by decide +kernel

private theorem box17503_5_gram505_run : box17503_5_gram504_left.bind (run row17503Orientation.signs 29 0x4296927672a5a2859781928182a0648042809184605287a175a192a142a14081a25184a042a0a980218075a851a850a882a5a28587a3a381a081) = box17503_5_gram505_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4296927672a5a2859781928182a0648042809184605287a175a192a142a14081a25184a042a0a980218075a851a850a882a5a28587a3a381a081 box17503_5_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4296927672a5a2859781928182a0648042809184605287a175a192a142a14081a25184a042a0a9802180 box17503_5_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4296927672a5a2859781928182a0648042809184605287a175a1 box17503_5_gram505_run16_eq (box17503_5_gram505_run24_eq)))

def box17503_5_gram505 : Tree 11 := .close 29 0x4296927672a5a2859781928182a0648042809184605287a175a192a142a14081a25184a042a0a980218075a851a850a882a5a28587a3a381a081
private theorem box17503_5_gram505_checked : box17503_5_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram504_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram505_run (by decide +kernel)

private def box17503_5_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram504_right.bind (run row17503Orientation.signs 8 0x321021a932a89276a285728575a1a981978182a09184718387a1a25184a0215075a851a850a887a3a381a081))).map Grid.toRows)
private def box17503_5_gram506_run0 : Option (Grid 11) := box17503_5_gram506_run0Rows.map Grid.ofRows
private theorem box17503_5_gram506_run0_eq : (box17503_5_gram504_right.bind (run row17503Orientation.signs 8 0x321021a932a89276a285728575a1a981978182a09184718387a1a25184a0215075a851a850a887a3a381a081)) = box17503_5_gram506_run0 := by decide +kernel

private def box17503_5_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram506_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a285728575a1a981978182a09184718387a1a251))).map Grid.toRows)
private def box17503_5_gram506_run8 : Option (Grid 11) := box17503_5_gram506_run8Rows.map Grid.ofRows
private theorem box17503_5_gram506_run8_eq : (box17503_5_gram506_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a285728575a1a981978182a09184718387a1a251)) = box17503_5_gram506_run8 := by decide +kernel

private def box17503_5_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram506_run8.bind (run row17503Orientation.signs 6 0x321021a932a89276a2857285))).map Grid.toRows)
private def box17503_5_gram506_run16 : Option (Grid 11) := box17503_5_gram506_run16Rows.map Grid.ofRows
private theorem box17503_5_gram506_run16_eq : (box17503_5_gram506_run8.bind (run row17503Orientation.signs 6 0x321021a932a89276a2857285)) = box17503_5_gram506_run16 := by decide +kernel

private theorem box17503_5_gram506_run : box17503_5_gram504_right.bind (run row17503Orientation.signs 22 0x321021a932a89276a285728575a1a981978182a09184718387a1a25184a0215075a851a850a887a3a381a081) = box17503_5_gram506_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321021a932a89276a285728575a1a981978182a09184718387a1a25184a0215075a851a850a887a3a381a081 box17503_5_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a932a89276a285728575a1a981978182a09184718387a1a251 box17503_5_gram506_run8_eq (box17503_5_gram506_run16_eq))

def box17503_5_gram506 : Tree 11 := .close 22 0x321021a932a89276a285728575a1a981978182a09184718387a1a25184a0215075a851a850a887a3a381a081
private theorem box17503_5_gram506_checked : box17503_5_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram504_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram506_run (by decide +kernel)

def box17503_5_gram504 : Tree 11 := .split 4 0x9041408151a484a1 8 10 (-132957403678016) box17503_5_gram505 box17503_5_gram506
private theorem box17503_5_gram504_checked : box17503_5_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram500_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram504_run box17503_5_gram504_left_eq box17503_5_gram504_right_eq box17503_5_gram505_checked box17503_5_gram506_checked

def box17503_5_gram500 : Tree 11 := .split 5 0x518353a8a083a3818031 1 10 (107421595418691) box17503_5_gram501 box17503_5_gram504
private theorem box17503_5_gram500_checked : box17503_5_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram499_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram500_run box17503_5_gram500_left_eq box17503_5_gram500_right_eq box17503_5_gram501_checked box17503_5_gram504_checked

private def box17503_5_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram499_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram507_run0 : Option (Grid 11) := box17503_5_gram507_run0Rows.map Grid.ofRows
private theorem box17503_5_gram507_run0_eq : (box17503_5_gram499_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram507_run0 := by decide +kernel

private theorem box17503_5_gram507_run : box17503_5_gram499_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram507_run0 :=
  box17503_5_gram507_run0_eq

private def box17503_5_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram507_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram507_left : Option (Grid 11) := box17503_5_gram507_leftRows.map Grid.ofRows
private theorem box17503_5_gram507_left_eq : splitChild? row17503Orientation.signs box17503_5_gram507_run0 0 0 1 10 (107421595418691) false = box17503_5_gram507_left := by decide +kernel

private def box17503_5_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram507_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram507_right : Option (Grid 11) := box17503_5_gram507_rightRows.map Grid.ofRows
private theorem box17503_5_gram507_right_eq : splitChild? row17503Orientation.signs box17503_5_gram507_run0 0 0 1 10 (107421595418691) true = box17503_5_gram507_right := by decide +kernel

private def box17503_5_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram507_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_5_gram508_run0 : Option (Grid 11) := box17503_5_gram508_run0Rows.map Grid.ofRows
private theorem box17503_5_gram508_run0_eq : (box17503_5_gram507_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_5_gram508_run0 := by decide +kernel

private theorem box17503_5_gram508_run : box17503_5_gram507_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_5_gram508_run0 :=
  box17503_5_gram508_run0_eq

private def box17503_5_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram508_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram508_left : Option (Grid 11) := box17503_5_gram508_leftRows.map Grid.ofRows
private theorem box17503_5_gram508_left_eq : splitChild? row17503Orientation.signs box17503_5_gram508_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram508_left := by decide +kernel

private def box17503_5_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram508_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram508_right : Option (Grid 11) := box17503_5_gram508_rightRows.map Grid.ofRows
private theorem box17503_5_gram508_right_eq : splitChild? row17503Orientation.signs box17503_5_gram508_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram508_right := by decide +kernel

private def box17503_5_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram508_left.bind (run row17503Orientation.signs 7 0x90839381512091a850a882a5a081))).map Grid.toRows)
private def box17503_5_gram509_run0 : Option (Grid 11) := box17503_5_gram509_run0Rows.map Grid.ofRows
private theorem box17503_5_gram509_run0_eq : (box17503_5_gram508_left.bind (run row17503Orientation.signs 7 0x90839381512091a850a882a5a081)) = box17503_5_gram509_run0 := by decide +kernel

private theorem box17503_5_gram509_run : box17503_5_gram508_left.bind (run row17503Orientation.signs 7 0x90839381512091a850a882a5a081) = box17503_5_gram509_run0 :=
  box17503_5_gram509_run0_eq

private def box17503_5_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram509_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram509_left : Option (Grid 11) := box17503_5_gram509_leftRows.map Grid.ofRows
private theorem box17503_5_gram509_left_eq : splitChild? row17503Orientation.signs box17503_5_gram509_run0 0 0 1 8 (134978309259830) false = box17503_5_gram509_left := by decide +kernel

private def box17503_5_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram509_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram509_right : Option (Grid 11) := box17503_5_gram509_rightRows.map Grid.ofRows
private theorem box17503_5_gram509_right_eq : splitChild? row17503Orientation.signs box17503_5_gram509_run0 0 0 1 8 (134978309259830) true = box17503_5_gram509_right := by decide +kernel

private def box17503_5_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram509_left.bind (run row17503Orientation.signs 8 0x927692a172a19781a251a9802180215051a89184908487a184a190a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram510_run0 : Option (Grid 11) := box17503_5_gram510_run0Rows.map Grid.ofRows
private theorem box17503_5_gram510_run0_eq : (box17503_5_gram509_left.bind (run row17503Orientation.signs 8 0x927692a172a19781a251a9802180215051a89184908487a184a190a1a981a0818031)) = box17503_5_gram510_run0 := by decide +kernel

private def box17503_5_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram510_run0.bind (run row17503Orientation.signs 8 0x927692a172a19781a251a9802180215051a8))).map Grid.toRows)
private def box17503_5_gram510_run8 : Option (Grid 11) := box17503_5_gram510_run8Rows.map Grid.ofRows
private theorem box17503_5_gram510_run8_eq : (box17503_5_gram510_run0.bind (run row17503Orientation.signs 8 0x927692a172a19781a251a9802180215051a8)) = box17503_5_gram510_run8 := by decide +kernel

private def box17503_5_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram510_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_5_gram510_run16 : Option (Grid 11) := box17503_5_gram510_run16Rows.map Grid.ofRows
private theorem box17503_5_gram510_run16_eq : (box17503_5_gram510_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_5_gram510_run16 := by decide +kernel

private theorem box17503_5_gram510_run : box17503_5_gram509_left.bind (run row17503Orientation.signs 17 0x927692a172a19781a251a9802180215051a89184908487a184a190a1a981a0818031) = box17503_5_gram510_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927692a172a19781a251a9802180215051a89184908487a184a190a1a981a0818031 box17503_5_gram510_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927692a172a19781a251a9802180215051a8 box17503_5_gram510_run8_eq (box17503_5_gram510_run16_eq))

def box17503_5_gram510 : Tree 11 := .close 17 0x927692a172a19781a251a9802180215051a89184908487a184a190a1a981a0818031
private theorem box17503_5_gram510_checked : box17503_5_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram509_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram510_run (by decide +kernel)

private def box17503_5_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram509_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215091a851a850a890a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram511_run0 : Option (Grid 11) := box17503_5_gram511_run0Rows.map Grid.ofRows
private theorem box17503_5_gram511_run0_eq : (box17503_5_gram509_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215091a851a850a890a1a981a0818031)) = box17503_5_gram511_run0 := by decide +kernel

private def box17503_5_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram511_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180))).map Grid.toRows)
private def box17503_5_gram511_run8 : Option (Grid 11) := box17503_5_gram511_run8Rows.map Grid.ofRows
private theorem box17503_5_gram511_run8_eq : (box17503_5_gram511_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180)) = box17503_5_gram511_run8 := by decide +kernel

private def box17503_5_gram511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram511_run8.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_5_gram511_run16 : Option (Grid 11) := box17503_5_gram511_run16Rows.map Grid.ofRows
private theorem box17503_5_gram511_run16_eq : (box17503_5_gram511_run8.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_5_gram511_run16 := by decide +kernel

private theorem box17503_5_gram511_run : box17503_5_gram509_right.bind (run row17503Orientation.signs 19 0x21a772969276a28597a192a172a1a25182a0a9802180215091a851a850a890a1a981a0818031) = box17503_5_gram511_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a772969276a28597a192a172a1a25182a0a9802180215091a851a850a890a1a981a0818031 box17503_5_gram511_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a772969276a28597a192a172a1a25182a0a9802180 box17503_5_gram511_run8_eq (box17503_5_gram511_run16_eq))

def box17503_5_gram511 : Tree 11 := .close 19 0x21a772969276a28597a192a172a1a25182a0a9802180215091a851a850a890a1a981a0818031
private theorem box17503_5_gram511_checked : box17503_5_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram509_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram511_run (by decide +kernel)

def box17503_5_gram509 : Tree 11 := .split 7 0x90839381512091a850a882a5a081 1 8 (134978309259830) box17503_5_gram510 box17503_5_gram511
private theorem box17503_5_gram509_checked : box17503_5_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram508_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram509_run box17503_5_gram509_left_eq box17503_5_gram509_right_eq box17503_5_gram510_checked box17503_5_gram511_checked

private def box17503_5_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram508_right.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a0a9802180213032a8a28597a474a1904182a0745375a154a14381a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_5_gram512_run0 : Option (Grid 11) := box17503_5_gram512_run0Rows.map Grid.ofRows
private theorem box17503_5_gram512_run0_eq : (box17503_5_gram508_right.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a0a9802180213032a8a28597a474a1904182a0745375a154a14381a25153a851a884a1a381a081)) = box17503_5_gram512_run0 := by decide +kernel

private def box17503_5_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram512_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a0a9802180213032a8a28597a474a1904182a0745375a1))).map Grid.toRows)
private def box17503_5_gram512_run8 : Option (Grid 11) := box17503_5_gram512_run8Rows.map Grid.ofRows
private theorem box17503_5_gram512_run8_eq : (box17503_5_gram512_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a0a9802180213032a8a28597a474a1904182a0745375a1)) = box17503_5_gram512_run8 := by decide +kernel

private def box17503_5_gram512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram512_run8.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a0a98021802130))).map Grid.toRows)
private def box17503_5_gram512_run16 : Option (Grid 11) := box17503_5_gram512_run16Rows.map Grid.ofRows
private theorem box17503_5_gram512_run16_eq : (box17503_5_gram512_run8.bind (run row17503Orientation.signs 8 0x4298927692a172a142a182a042a0a98021802130)) = box17503_5_gram512_run16 := by decide +kernel

private def box17503_5_gram512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram512_run16.bind (run row17503Orientation.signs 2 0x42989276))).map Grid.toRows)
private def box17503_5_gram512_run24 : Option (Grid 11) := box17503_5_gram512_run24Rows.map Grid.ofRows
private theorem box17503_5_gram512_run24_eq : (box17503_5_gram512_run16.bind (run row17503Orientation.signs 2 0x42989276)) = box17503_5_gram512_run24 := by decide +kernel

private theorem box17503_5_gram512_run : box17503_5_gram508_right.bind (run row17503Orientation.signs 26 0x4298927692a172a142a182a042a0a9802180213032a8a28597a474a1904182a0745375a154a14381a25153a851a884a1a381a081) = box17503_5_gram512_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4298927692a172a142a182a042a0a9802180213032a8a28597a474a1904182a0745375a154a14381a25153a851a884a1a381a081 box17503_5_gram512_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4298927692a172a142a182a042a0a9802180213032a8a28597a474a1904182a0745375a1 box17503_5_gram512_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4298927692a172a142a182a042a0a98021802130 box17503_5_gram512_run16_eq (box17503_5_gram512_run24_eq)))

def box17503_5_gram512 : Tree 11 := .close 26 0x4298927692a172a142a182a042a0a9802180213032a8a28597a474a1904182a0745375a154a14381a25153a851a884a1a381a081
private theorem box17503_5_gram512_checked : box17503_5_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram508_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram512_run (by decide +kernel)

def box17503_5_gram508 : Tree 11 := .split 3 0xa041408184a1 8 10 (-132957403678016) box17503_5_gram509 box17503_5_gram512
private theorem box17503_5_gram508_checked : box17503_5_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram507_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram508_run box17503_5_gram508_left_eq box17503_5_gram508_right_eq box17503_5_gram509_checked box17503_5_gram512_checked

private def box17503_5_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram507_right.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_5_gram513_run0 : Option (Grid 11) := box17503_5_gram513_run0Rows.map Grid.ofRows
private theorem box17503_5_gram513_run0_eq : (box17503_5_gram507_right.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_5_gram513_run0 := by decide +kernel

private theorem box17503_5_gram513_run : box17503_5_gram507_right.bind (run row17503Orientation.signs 3 0x938191a451a4) = box17503_5_gram513_run0 :=
  box17503_5_gram513_run0_eq

private def box17503_5_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram513_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram513_left : Option (Grid 11) := box17503_5_gram513_leftRows.map Grid.ofRows
private theorem box17503_5_gram513_left_eq : splitChild? row17503Orientation.signs box17503_5_gram513_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram513_left := by decide +kernel

private def box17503_5_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram513_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram513_right : Option (Grid 11) := box17503_5_gram513_rightRows.map Grid.ofRows
private theorem box17503_5_gram513_right_eq : splitChild? row17503Orientation.signs box17503_5_gram513_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram513_right := by decide +kernel

private def box17503_5_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram513_left.bind (run row17503Orientation.signs 4 0x903191a882a584a1))).map Grid.toRows)
private def box17503_5_gram514_run0 : Option (Grid 11) := box17503_5_gram514_run0Rows.map Grid.ofRows
private theorem box17503_5_gram514_run0_eq : (box17503_5_gram513_left.bind (run row17503Orientation.signs 4 0x903191a882a584a1)) = box17503_5_gram514_run0 := by decide +kernel

private theorem box17503_5_gram514_run : box17503_5_gram513_left.bind (run row17503Orientation.signs 4 0x903191a882a584a1) = box17503_5_gram514_run0 :=
  box17503_5_gram514_run0_eq

private def box17503_5_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram514_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram514_left : Option (Grid 11) := box17503_5_gram514_leftRows.map Grid.ofRows
private theorem box17503_5_gram514_left_eq : splitChild? row17503Orientation.signs box17503_5_gram514_run0 0 0 1 8 (134978309259830) false = box17503_5_gram514_left := by decide +kernel

private def box17503_5_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram514_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram514_right : Option (Grid 11) := box17503_5_gram514_rightRows.map Grid.ofRows
private theorem box17503_5_gram514_right_eq : splitChild? row17503Orientation.signs box17503_5_gram514_run0 0 0 1 8 (134978309259830) true = box17503_5_gram514_right := by decide +kernel

private def box17503_5_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram514_left.bind (run row17503Orientation.signs 8 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a871a4908487a3a083904384a174a190a1a9817481a38193814381a08140818031))).map Grid.toRows)
private def box17503_5_gram515_run0 : Option (Grid 11) := box17503_5_gram515_run0Rows.map Grid.ofRows
private theorem box17503_5_gram515_run0_eq : (box17503_5_gram514_left.bind (run row17503Orientation.signs 8 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a871a4908487a3a083904384a174a190a1a9817481a38193814381a08140818031)) = box17503_5_gram515_run0 := by decide +kernel

private def box17503_5_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram515_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a871a4908487a3a083904384a174a190a1))).map Grid.toRows)
private def box17503_5_gram515_run8 : Option (Grid 11) := box17503_5_gram515_run8Rows.map Grid.ofRows
private theorem box17503_5_gram515_run8_eq : (box17503_5_gram515_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a871a4908487a3a083904384a174a190a1)) = box17503_5_gram515_run8 := by decide +kernel

private def box17503_5_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram515_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a8))).map Grid.toRows)
private def box17503_5_gram515_run16 : Option (Grid 11) := box17503_5_gram515_run16Rows.map Grid.ofRows
private theorem box17503_5_gram515_run16_eq : (box17503_5_gram515_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a8)) = box17503_5_gram515_run16 := by decide +kernel

private def box17503_5_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram515_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a721a772969276a28597a187a192a1))).map Grid.toRows)
private def box17503_5_gram515_run24 : Option (Grid 11) := box17503_5_gram515_run24Rows.map Grid.ofRows
private theorem box17503_5_gram515_run24_eq : (box17503_5_gram515_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a721a772969276a28597a187a192a1)) = box17503_5_gram515_run24 := by decide +kernel

private def box17503_5_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram515_run24.bind (run row17503Orientation.signs 3 0x321032a82198))).map Grid.toRows)
private def box17503_5_gram515_run32 : Option (Grid 11) := box17503_5_gram515_run32Rows.map Grid.ofRows
private theorem box17503_5_gram515_run32_eq : (box17503_5_gram515_run24.bind (run row17503Orientation.signs 3 0x321032a82198)) = box17503_5_gram515_run32 := by decide +kernel

private theorem box17503_5_gram515_run : box17503_5_gram514_left.bind (run row17503Orientation.signs 35 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a871a4908487a3a083904384a174a190a1a9817481a38193814381a08140818031) = box17503_5_gram515_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a871a4908487a3a083904384a174a190a1a9817481a38193814381a08140818031 box17503_5_gram515_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a871a4908487a3a083904384a174a190a1 box17503_5_gram515_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a8 box17503_5_gram515_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a8219882a721a772969276a28597a187a192a1 box17503_5_gram515_run24_eq (box17503_5_gram515_run32_eq))))

def box17503_5_gram515 : Tree 11 := .close 35 0x321032a8219882a721a772969276a28597a187a192a182a172a1a251a9802180215051a850a871a4908487a3a083904384a174a190a1a9817481a38193814381a08140818031
private theorem box17503_5_gram515_checked : box17503_5_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram514_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram515_run (by decide +kernel)

private def box17503_5_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram514_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a154a193819081408153a891a851a87483718387a184a190a1a9814381a0818031))).map Grid.toRows)
private def box17503_5_gram516_run0 : Option (Grid 11) := box17503_5_gram516_run0Rows.map Grid.ofRows
private theorem box17503_5_gram516_run0_eq : (box17503_5_gram514_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a154a193819081408153a891a851a87483718387a184a190a1a9814381a0818031)) = box17503_5_gram516_run0 := by decide +kernel

private def box17503_5_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram516_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a154a193819081408153a891a851a87483))).map Grid.toRows)
private def box17503_5_gram516_run8 : Option (Grid 11) := box17503_5_gram516_run8Rows.map Grid.ofRows
private theorem box17503_5_gram516_run8_eq : (box17503_5_gram516_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a154a193819081408153a891a851a87483)) = box17503_5_gram516_run8 := by decide +kernel

private def box17503_5_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram516_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a1))).map Grid.toRows)
private def box17503_5_gram516_run16 : Option (Grid 11) := box17503_5_gram516_run16Rows.map Grid.ofRows
private theorem box17503_5_gram516_run16_eq : (box17503_5_gram516_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a1)) = box17503_5_gram516_run16 := by decide +kernel

private def box17503_5_gram516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram516_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251))).map Grid.toRows)
private def box17503_5_gram516_run24 : Option (Grid 11) := box17503_5_gram516_run24Rows.map Grid.ofRows
private theorem box17503_5_gram516_run24_eq : (box17503_5_gram516_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251)) = box17503_5_gram516_run24 := by decide +kernel

private def box17503_5_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram516_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a0))).map Grid.toRows)
private def box17503_5_gram516_run32 : Option (Grid 11) := box17503_5_gram516_run32Rows.map Grid.ofRows
private theorem box17503_5_gram516_run32_eq : (box17503_5_gram516_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a251725182a0)) = box17503_5_gram516_run32 := by decide +kernel

private def box17503_5_gram516_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram516_run32.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_5_gram516_run40 : Option (Grid 11) := box17503_5_gram516_run40Rows.map Grid.ofRows
private theorem box17503_5_gram516_run40_eq : (box17503_5_gram516_run32.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_5_gram516_run40 := by decide +kernel

private theorem box17503_5_gram516_run : box17503_5_gram514_right.bind (run row17503Orientation.signs 43 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a154a193819081408153a891a851a87483718387a184a190a1a9814381a0818031) = box17503_5_gram516_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a154a193819081408153a891a851a87483718387a184a190a1a9814381a0818031 box17503_5_gram516_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a154a193819081408153a891a851a87483 box17503_5_gram516_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a1 box17503_5_gram516_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251 box17503_5_gram516_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285976297a192a1a251725182a0 box17503_5_gram516_run32_eq (box17503_5_gram516_run40_eq)))))

def box17503_5_gram516 : Tree 11 := .close 43 0x21a7219772969276a285976297a192a1a251725182a021a07296718387a175a192a1a081a251a041a98051a8519871a4954397a174a154a193819081408153a891a851a87483718387a184a190a1a9814381a0818031
private theorem box17503_5_gram516_checked : box17503_5_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram514_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram516_run (by decide +kernel)

def box17503_5_gram514 : Tree 11 := .split 4 0x903191a882a584a1 1 8 (134978309259830) box17503_5_gram515 box17503_5_gram516
private theorem box17503_5_gram514_checked : box17503_5_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram513_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram514_run box17503_5_gram514_left_eq box17503_5_gram514_right_eq box17503_5_gram515_checked box17503_5_gram516_checked

private def box17503_5_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram513_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381))).map Grid.toRows)
private def box17503_5_gram517_run0 : Option (Grid 11) := box17503_5_gram517_run0Rows.map Grid.ofRows
private theorem box17503_5_gram517_run0_eq : (box17503_5_gram513_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381)) = box17503_5_gram517_run0 := by decide +kernel

private theorem box17503_5_gram517_run : box17503_5_gram513_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381) = box17503_5_gram517_run0 :=
  box17503_5_gram517_run0_eq

private def box17503_5_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram517_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram517_left : Option (Grid 11) := box17503_5_gram517_leftRows.map Grid.ofRows
private theorem box17503_5_gram517_left_eq : splitChild? row17503Orientation.signs box17503_5_gram517_run0 0 0 1 8 (134978309259830) false = box17503_5_gram517_left := by decide +kernel

private def box17503_5_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram517_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram517_right : Option (Grid 11) := box17503_5_gram517_rightRows.map Grid.ofRows
private theorem box17503_5_gram517_right_eq : splitChild? row17503Orientation.signs box17503_5_gram517_run0 0 0 1 8 (134978309259830) true = box17503_5_gram517_right := by decide +kernel

private def box17503_5_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram517_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram518_run0 : Option (Grid 11) := box17503_5_gram518_run0Rows.map Grid.ofRows
private theorem box17503_5_gram518_run0_eq : (box17503_5_gram517_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031)) = box17503_5_gram518_run0 := by decide +kernel

private def box17503_5_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram518_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a98021802150))).map Grid.toRows)
private def box17503_5_gram518_run8 : Option (Grid 11) := box17503_5_gram518_run8Rows.map Grid.ofRows
private theorem box17503_5_gram518_run8_eq : (box17503_5_gram518_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a98021802150)) = box17503_5_gram518_run8 := by decide +kernel

private def box17503_5_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram518_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_5_gram518_run16 : Option (Grid 11) := box17503_5_gram518_run16Rows.map Grid.ofRows
private theorem box17503_5_gram518_run16_eq : (box17503_5_gram518_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_5_gram518_run16 := by decide +kernel

private theorem box17503_5_gram518_run : box17503_5_gram517_left.bind (run row17503Orientation.signs 18 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031) = box17503_5_gram518_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031 box17503_5_gram518_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28597a192a1a25182a0a98021802150 box17503_5_gram518_run8_eq (box17503_5_gram518_run16_eq))

def box17503_5_gram518 : Tree 11 := .close 18 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031
private theorem box17503_5_gram518_checked : box17503_5_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram517_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram518_run (by decide +kernel)

private def box17503_5_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram517_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a25182a0a9809580215053a891a851a850a8908484a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram519_run0 : Option (Grid 11) := box17503_5_gram519_run0Rows.map Grid.ofRows
private theorem box17503_5_gram519_run0_eq : (box17503_5_gram517_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a25182a0a9809580215053a891a851a850a8908484a190a140a1a981a381a0818031)) = box17503_5_gram519_run0 := by decide +kernel

private def box17503_5_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram519_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a25182a0a9809580215053a891a851a850a8))).map Grid.toRows)
private def box17503_5_gram519_run8 : Option (Grid 11) := box17503_5_gram519_run8Rows.map Grid.ofRows
private theorem box17503_5_gram519_run8_eq : (box17503_5_gram519_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a25182a0a9809580215053a891a851a850a8)) = box17503_5_gram519_run8 := by decide +kernel

private def box17503_5_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram519_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a251))).map Grid.toRows)
private def box17503_5_gram519_run16 : Option (Grid 11) := box17503_5_gram519_run16Rows.map Grid.ofRows
private theorem box17503_5_gram519_run16_eq : (box17503_5_gram519_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a251)) = box17503_5_gram519_run16 := by decide +kernel

private def box17503_5_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram519_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121306120321032a8))).map Grid.toRows)
private def box17503_5_gram519_run24 : Option (Grid 11) := box17503_5_gram519_run24Rows.map Grid.ofRows
private theorem box17503_5_gram519_run24_eq : (box17503_5_gram519_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121306120321032a8)) = box17503_5_gram519_run24 := by decide +kernel

private def box17503_5_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram519_run24.bind (run row17503Orientation.signs 4 0x21766194645391a2))).map Grid.toRows)
private def box17503_5_gram519_run32 : Option (Grid 11) := box17503_5_gram519_run32Rows.map Grid.ofRows
private theorem box17503_5_gram519_run32_eq : (box17503_5_gram519_run24.bind (run row17503Orientation.signs 4 0x21766194645391a2)) = box17503_5_gram519_run32 := by decide +kernel

private theorem box17503_5_gram519_run : box17503_5_gram517_right.bind (run row17503Orientation.signs 36 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a25182a0a9809580215053a891a851a850a8908484a190a140a1a981a381a0818031) = box17503_5_gram519_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a25182a0a9809580215053a891a851a850a8908484a190a140a1a981a381a0818031 box17503_5_gram519_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a25182a0a9809580215053a891a851a850a8 box17503_5_gram519_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a251 box17503_5_gram519_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194645391a26592637292a172a121306120321032a8 box17503_5_gram519_run24_eq (box17503_5_gram519_run32_eq))))

def box17503_5_gram519 : Tree 11 := .close 36 0x21766194645391a26592637292a172a121306120321032a87296a285605297a154a192a14381a25182a0a9809580215053a891a851a850a8908484a190a140a1a981a381a0818031
private theorem box17503_5_gram519_checked : box17503_5_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram517_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram519_run (by decide +kernel)

def box17503_5_gram517 : Tree 11 := .split 4 0xa031903191a8a381 1 8 (134978309259830) box17503_5_gram518 box17503_5_gram519
private theorem box17503_5_gram517_checked : box17503_5_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram513_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram517_run box17503_5_gram517_left_eq box17503_5_gram517_right_eq box17503_5_gram518_checked box17503_5_gram519_checked

def box17503_5_gram513 : Tree 11 := .split 3 0x938191a451a4 8 10 (-132957403678016) box17503_5_gram514 box17503_5_gram517
private theorem box17503_5_gram513_checked : box17503_5_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram507_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram513_run box17503_5_gram513_left_eq box17503_5_gram513_right_eq box17503_5_gram514_checked box17503_5_gram517_checked

def box17503_5_gram507 : Tree 11 := .split 1 0x8031 1 10 (107421595418691) box17503_5_gram508 box17503_5_gram513
private theorem box17503_5_gram507_checked : box17503_5_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram499_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram507_run box17503_5_gram507_left_eq box17503_5_gram507_right_eq box17503_5_gram508_checked box17503_5_gram513_checked

def box17503_5_gram499 : Tree 11 := .split 2 0x82a5a285 1 8 (122614586246532) box17503_5_gram500 box17503_5_gram507
private theorem box17503_5_gram499_checked : box17503_5_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram498_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram499_run box17503_5_gram499_left_eq box17503_5_gram499_right_eq box17503_5_gram500_checked box17503_5_gram507_checked

private theorem box17503_5_gram520_run : box17503_5_gram498_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram498_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram498_right

private def box17503_5_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram498_right 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram520_left : Option (Grid 11) := box17503_5_gram520_leftRows.map Grid.ofRows
private theorem box17503_5_gram520_left_eq : splitChild? row17503Orientation.signs box17503_5_gram498_right 0 0 1 8 (122614586246532) false = box17503_5_gram520_left := by decide +kernel

private def box17503_5_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram498_right 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram520_right : Option (Grid 11) := box17503_5_gram520_rightRows.map Grid.ofRows
private theorem box17503_5_gram520_right_eq : splitChild? row17503Orientation.signs box17503_5_gram498_right 0 0 1 8 (122614586246532) true = box17503_5_gram520_right := by decide +kernel

private def box17503_5_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram520_left.bind (run row17503Orientation.signs 8 0x9041918484a051a050a8a0814081a08384a1a38187318031))).map Grid.toRows)
private def box17503_5_gram521_run0 : Option (Grid 11) := box17503_5_gram521_run0Rows.map Grid.ofRows
private theorem box17503_5_gram521_run0_eq : (box17503_5_gram520_left.bind (run row17503Orientation.signs 8 0x9041918484a051a050a8a0814081a08384a1a38187318031)) = box17503_5_gram521_run0 := by decide +kernel

private def box17503_5_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram521_run0.bind (run row17503Orientation.signs 4 0x9041918484a051a0))).map Grid.toRows)
private def box17503_5_gram521_run8 : Option (Grid 11) := box17503_5_gram521_run8Rows.map Grid.ofRows
private theorem box17503_5_gram521_run8_eq : (box17503_5_gram521_run0.bind (run row17503Orientation.signs 4 0x9041918484a051a0)) = box17503_5_gram521_run8 := by decide +kernel

private theorem box17503_5_gram521_run : box17503_5_gram520_left.bind (run row17503Orientation.signs 12 0x9041918484a051a050a8a0814081a08384a1a38187318031) = box17503_5_gram521_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9041918484a051a050a8a0814081a08384a1a38187318031 box17503_5_gram521_run0_eq (box17503_5_gram521_run8_eq)

private def box17503_5_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram521_run8 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram521_left : Option (Grid 11) := box17503_5_gram521_leftRows.map Grid.ofRows
private theorem box17503_5_gram521_left_eq : splitChild? row17503Orientation.signs box17503_5_gram521_run8 0 0 8 10 (-107421595418692) false = box17503_5_gram521_left := by decide +kernel

private def box17503_5_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram521_run8 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram521_right : Option (Grid 11) := box17503_5_gram521_rightRows.map Grid.ofRows
private theorem box17503_5_gram521_right_eq : splitChild? row17503Orientation.signs box17503_5_gram521_run8 0 0 8 10 (-107421595418692) true = box17503_5_gram521_right := by decide +kernel

private def box17503_5_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram521_left.bind (run row17503Orientation.signs 8 0x905292319580324042969276938491849084978143814081725184a042a075a850a8a08791847183708387a14081a25184a051a887a3a381a0814081))).map Grid.toRows)
private def box17503_5_gram522_run0 : Option (Grid 11) := box17503_5_gram522_run0Rows.map Grid.ofRows
private theorem box17503_5_gram522_run0_eq : (box17503_5_gram521_left.bind (run row17503Orientation.signs 8 0x905292319580324042969276938491849084978143814081725184a042a075a850a8a08791847183708387a14081a25184a051a887a3a381a0814081)) = box17503_5_gram522_run0 := by decide +kernel

private def box17503_5_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram522_run0.bind (run row17503Orientation.signs 8 0x905292319580324042969276938491849084978143814081725184a042a075a850a8a08791847183708387a1))).map Grid.toRows)
private def box17503_5_gram522_run8 : Option (Grid 11) := box17503_5_gram522_run8Rows.map Grid.ofRows
private theorem box17503_5_gram522_run8_eq : (box17503_5_gram522_run0.bind (run row17503Orientation.signs 8 0x905292319580324042969276938491849084978143814081725184a042a075a850a8a08791847183708387a1)) = box17503_5_gram522_run8 := by decide +kernel

private def box17503_5_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram522_run8.bind (run row17503Orientation.signs 8 0x905292319580324042969276938491849084978143814081725184a0))).map Grid.toRows)
private def box17503_5_gram522_run16 : Option (Grid 11) := box17503_5_gram522_run16Rows.map Grid.ofRows
private theorem box17503_5_gram522_run16_eq : (box17503_5_gram522_run8.bind (run row17503Orientation.signs 8 0x905292319580324042969276938491849084978143814081725184a0)) = box17503_5_gram522_run16 := by decide +kernel

private def box17503_5_gram522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram522_run16.bind (run row17503Orientation.signs 6 0x905292319580324042969276))).map Grid.toRows)
private def box17503_5_gram522_run24 : Option (Grid 11) := box17503_5_gram522_run24Rows.map Grid.ofRows
private theorem box17503_5_gram522_run24_eq : (box17503_5_gram522_run16.bind (run row17503Orientation.signs 6 0x905292319580324042969276)) = box17503_5_gram522_run24 := by decide +kernel

private theorem box17503_5_gram522_run : box17503_5_gram521_left.bind (run row17503Orientation.signs 30 0x905292319580324042969276938491849084978143814081725184a042a075a850a8a08791847183708387a14081a25184a051a887a3a381a0814081) = box17503_5_gram522_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x905292319580324042969276938491849084978143814081725184a042a075a850a8a08791847183708387a14081a25184a051a887a3a381a0814081 box17503_5_gram522_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x905292319580324042969276938491849084978143814081725184a042a075a850a8a08791847183708387a1 box17503_5_gram522_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x905292319580324042969276938491849084978143814081725184a0 box17503_5_gram522_run16_eq (box17503_5_gram522_run24_eq)))

def box17503_5_gram522 : Tree 11 := .close 30 0x905292319580324042969276938491849084978143814081725184a042a075a850a8a08791847183708387a14081a25184a051a887a3a381a0814081
private theorem box17503_5_gram522_checked : box17503_5_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram521_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram522_run (by decide +kernel)

private def box17503_5_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram521_right.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a285908487a182a14081a25184a051a887a3a381))).map Grid.toRows)
private def box17503_5_gram523_run0 : Option (Grid 11) := box17503_5_gram523_run0Rows.map Grid.ofRows
private theorem box17503_5_gram523_run0_eq : (box17503_5_gram521_right.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a285908487a182a14081a25184a051a887a3a381)) = box17503_5_gram523_run0 := by decide +kernel

private def box17503_5_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram523_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a2859084))).map Grid.toRows)
private def box17503_5_gram523_run8 : Option (Grid 11) := box17503_5_gram523_run8Rows.map Grid.ofRows
private theorem box17503_5_gram523_run8_eq : (box17503_5_gram523_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a2859084)) = box17503_5_gram523_run8 := by decide +kernel

private def box17503_5_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram523_run8.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_5_gram523_run16 : Option (Grid 11) := box17503_5_gram523_run16Rows.map Grid.ofRows
private theorem box17503_5_gram523_run16_eq : (box17503_5_gram523_run8.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_5_gram523_run16 := by decide +kernel

private theorem box17503_5_gram523_run : box17503_5_gram521_right.bind (run row17503Orientation.signs 19 0x927692857285978182a0958075a850a8a087a285908487a182a14081a25184a051a887a3a381) = box17503_5_gram523_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927692857285978182a0958075a850a8a087a285908487a182a14081a25184a051a887a3a381 box17503_5_gram523_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927692857285978182a0958075a850a8a087a2859084 box17503_5_gram523_run8_eq (box17503_5_gram523_run16_eq))

def box17503_5_gram523 : Tree 11 := .close 19 0x927692857285978182a0958075a850a8a087a285908487a182a14081a25184a051a887a3a381
private theorem box17503_5_gram523_checked : box17503_5_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram521_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram523_run (by decide +kernel)

def box17503_5_gram521 : Tree 11 := .split 12 0x9041918484a051a050a8a0814081a08384a1a38187318031 8 10 (-107421595418692) box17503_5_gram522 box17503_5_gram523
private theorem box17503_5_gram521_checked : box17503_5_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram520_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram521_run box17503_5_gram521_left_eq box17503_5_gram521_right_eq box17503_5_gram522_checked box17503_5_gram523_checked

private def box17503_5_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram520_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_5_gram524_run0 : Option (Grid 11) := box17503_5_gram524_run0Rows.map Grid.ofRows
private theorem box17503_5_gram524_run0_eq : (box17503_5_gram520_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_5_gram524_run0 := by decide +kernel

private theorem box17503_5_gram524_run : box17503_5_gram520_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_5_gram524_run0 :=
  box17503_5_gram524_run0_eq

private def box17503_5_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram524_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram524_left : Option (Grid 11) := box17503_5_gram524_leftRows.map Grid.ofRows
private theorem box17503_5_gram524_left_eq : splitChild? row17503Orientation.signs box17503_5_gram524_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram524_left := by decide +kernel

private def box17503_5_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram524_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram524_right : Option (Grid 11) := box17503_5_gram524_rightRows.map Grid.ofRows
private theorem box17503_5_gram524_right_eq : splitChild? row17503Orientation.signs box17503_5_gram524_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram524_right := by decide +kernel

private theorem box17503_5_gram525_run : box17503_5_gram524_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram524_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram524_left

private def box17503_5_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram524_left 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram525_left : Option (Grid 11) := box17503_5_gram525_leftRows.map Grid.ofRows
private theorem box17503_5_gram525_left_eq : splitChild? row17503Orientation.signs box17503_5_gram524_left 0 0 1 10 (107421595418691) false = box17503_5_gram525_left := by decide +kernel

private def box17503_5_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram524_left 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram525_right : Option (Grid 11) := box17503_5_gram525_rightRows.map Grid.ofRows
private theorem box17503_5_gram525_right_eq : splitChild? row17503Orientation.signs box17503_5_gram524_left 0 0 1 10 (107421595418691) true = box17503_5_gram525_right := by decide +kernel

private def box17503_5_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram525_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728575a1a981978182a082a587a1a25151a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_5_gram526_run0 : Option (Grid 11) := box17503_5_gram526_run0Rows.map Grid.ofRows
private theorem box17503_5_gram526_run0_eq : (box17503_5_gram525_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728575a1a981978182a082a587a1a25151a8918487a384a1a381a081a371)) = box17503_5_gram526_run0 := by decide +kernel

private def box17503_5_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram526_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728575a1a981978182a082a587a1))).map Grid.toRows)
private def box17503_5_gram526_run8 : Option (Grid 11) := box17503_5_gram526_run8Rows.map Grid.ofRows
private theorem box17503_5_gram526_run8_eq : (box17503_5_gram526_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728575a1a981978182a082a587a1)) = box17503_5_gram526_run8 := by decide +kernel

private def box17503_5_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram526_run8.bind (run row17503Orientation.signs 4 0x312021a932a89276))).map Grid.toRows)
private def box17503_5_gram526_run16 : Option (Grid 11) := box17503_5_gram526_run16Rows.map Grid.ofRows
private theorem box17503_5_gram526_run16_eq : (box17503_5_gram526_run8.bind (run row17503Orientation.signs 4 0x312021a932a89276)) = box17503_5_gram526_run16 := by decide +kernel

private theorem box17503_5_gram526_run : box17503_5_gram525_left.bind (run row17503Orientation.signs 20 0x312021a932a89276a285728575a1a981978182a082a587a1a25151a8918487a384a1a381a081a371) = box17503_5_gram526_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312021a932a89276a285728575a1a981978182a082a587a1a25151a8918487a384a1a381a081a371 box17503_5_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a89276a285728575a1a981978182a082a587a1 box17503_5_gram526_run8_eq (box17503_5_gram526_run16_eq))

def box17503_5_gram526 : Tree 11 := .close 20 0x312021a932a89276a285728575a1a981978182a082a587a1a25151a8918487a384a1a381a081a371
private theorem box17503_5_gram526_checked : box17503_5_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram525_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram526_run (by decide +kernel)

private def box17503_5_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram525_right.bind (run row17503Orientation.signs 8 0xa142218082404298927692a172a142a121a0a285a08282a0a28582a042a082a5a9814081a25151a851a484a1a081))).map Grid.toRows)
private def box17503_5_gram527_run0 : Option (Grid 11) := box17503_5_gram527_run0Rows.map Grid.ofRows
private theorem box17503_5_gram527_run0_eq : (box17503_5_gram525_right.bind (run row17503Orientation.signs 8 0xa142218082404298927692a172a142a121a0a285a08282a0a28582a042a082a5a9814081a25151a851a484a1a081)) = box17503_5_gram527_run0 := by decide +kernel

private def box17503_5_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram527_run0.bind (run row17503Orientation.signs 8 0xa142218082404298927692a172a142a121a0a285a08282a0a28582a042a0))).map Grid.toRows)
private def box17503_5_gram527_run8 : Option (Grid 11) := box17503_5_gram527_run8Rows.map Grid.ofRows
private theorem box17503_5_gram527_run8_eq : (box17503_5_gram527_run0.bind (run row17503Orientation.signs 8 0xa142218082404298927692a172a142a121a0a285a08282a0a28582a042a0)) = box17503_5_gram527_run8 := by decide +kernel

private def box17503_5_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram527_run8.bind (run row17503Orientation.signs 7 0xa142218082404298927692a172a1))).map Grid.toRows)
private def box17503_5_gram527_run16 : Option (Grid 11) := box17503_5_gram527_run16Rows.map Grid.ofRows
private theorem box17503_5_gram527_run16_eq : (box17503_5_gram527_run8.bind (run row17503Orientation.signs 7 0xa142218082404298927692a172a1)) = box17503_5_gram527_run16 := by decide +kernel

private theorem box17503_5_gram527_run : box17503_5_gram525_right.bind (run row17503Orientation.signs 23 0xa142218082404298927692a172a142a121a0a285a08282a0a28582a042a082a5a9814081a25151a851a484a1a081) = box17503_5_gram527_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa142218082404298927692a172a142a121a0a285a08282a0a28582a042a082a5a9814081a25151a851a484a1a081 box17503_5_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa142218082404298927692a172a142a121a0a285a08282a0a28582a042a0 box17503_5_gram527_run8_eq (box17503_5_gram527_run16_eq))

def box17503_5_gram527 : Tree 11 := .close 23 0xa142218082404298927692a172a142a121a0a285a08282a0a28582a042a082a5a9814081a25151a851a484a1a081
private theorem box17503_5_gram527_checked : box17503_5_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram525_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram527_run (by decide +kernel)

def box17503_5_gram525 : Tree 11 := .split 0 0x0 1 10 (107421595418691) box17503_5_gram526 box17503_5_gram527
private theorem box17503_5_gram525_checked : box17503_5_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram524_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram525_run box17503_5_gram525_left_eq box17503_5_gram525_right_eq box17503_5_gram526_checked box17503_5_gram527_checked

private def box17503_5_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram524_right.bind (run row17503Orientation.signs 8 0x87a14081745187a575a154a151a8518375a853a884a1))).map Grid.toRows)
private def box17503_5_gram528_run0 : Option (Grid 11) := box17503_5_gram528_run0Rows.map Grid.ofRows
private theorem box17503_5_gram528_run0_eq : (box17503_5_gram524_right.bind (run row17503Orientation.signs 8 0x87a14081745187a575a154a151a8518375a853a884a1)) = box17503_5_gram528_run0 := by decide +kernel

private def box17503_5_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram528_run0.bind (run row17503Orientation.signs 3 0x87a140817451))).map Grid.toRows)
private def box17503_5_gram528_run8 : Option (Grid 11) := box17503_5_gram528_run8Rows.map Grid.ofRows
private theorem box17503_5_gram528_run8_eq : (box17503_5_gram528_run0.bind (run row17503Orientation.signs 3 0x87a140817451)) = box17503_5_gram528_run8 := by decide +kernel

private theorem box17503_5_gram528_run : box17503_5_gram524_right.bind (run row17503Orientation.signs 11 0x87a14081745187a575a154a151a8518375a853a884a1) = box17503_5_gram528_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x87a14081745187a575a154a151a8518375a853a884a1 box17503_5_gram528_run0_eq (box17503_5_gram528_run8_eq)

private def box17503_5_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram528_run8 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram528_left : Option (Grid 11) := box17503_5_gram528_leftRows.map Grid.ofRows
private theorem box17503_5_gram528_left_eq : splitChild? row17503Orientation.signs box17503_5_gram528_run8 0 0 1 10 (107421595418691) false = box17503_5_gram528_left := by decide +kernel

private def box17503_5_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram528_run8 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram528_right : Option (Grid 11) := box17503_5_gram528_rightRows.map Grid.ofRows
private theorem box17503_5_gram528_right_eq : splitChild? row17503Orientation.signs box17503_5_gram528_run8 0 0 1 10 (107421595418691) true = box17503_5_gram528_right := by decide +kernel

private def box17503_5_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram528_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a053a851a85187a0879184718387a175a184a1a081a371a251))).map Grid.toRows)
private def box17503_5_gram529_run0 : Option (Grid 11) := box17503_5_gram529_run0Rows.map Grid.ofRows
private theorem box17503_5_gram529_run0_eq : (box17503_5_gram528_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a053a851a85187a0879184718387a175a184a1a081a371a251)) = box17503_5_gram529_run0 := by decide +kernel

private def box17503_5_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram529_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a053a851a85187a087))).map Grid.toRows)
private def box17503_5_gram529_run8 : Option (Grid 11) := box17503_5_gram529_run8Rows.map Grid.ofRows
private theorem box17503_5_gram529_run8_eq : (box17503_5_gram529_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a053a851a85187a087)) = box17503_5_gram529_run8 := by decide +kernel

private def box17503_5_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram529_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a19781))).map Grid.toRows)
private def box17503_5_gram529_run16 : Option (Grid 11) := box17503_5_gram529_run16Rows.map Grid.ofRows
private theorem box17503_5_gram529_run16_eq : (box17503_5_gram529_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a19781)) = box17503_5_gram529_run16 := by decide +kernel

private def box17503_5_gram529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram529_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_5_gram529_run24 : Option (Grid 11) := box17503_5_gram529_run24Rows.map Grid.ofRows
private theorem box17503_5_gram529_run24_eq : (box17503_5_gram529_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_5_gram529_run24 := by decide +kernel

private theorem box17503_5_gram529_run : box17503_5_gram528_left.bind (run row17503Orientation.signs 27 0x21a7219772969276a285928572859184954354a197819381438184a082a053a851a85187a0879184718387a175a184a1a081a371a251) = box17503_5_gram529_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a285928572859184954354a197819381438184a082a053a851a85187a0879184718387a175a184a1a081a371a251 box17503_5_gram529_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285928572859184954354a197819381438184a082a053a851a85187a087 box17503_5_gram529_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285928572859184954354a19781 box17503_5_gram529_run16_eq (box17503_5_gram529_run24_eq)))

def box17503_5_gram529 : Tree 11 := .close 27 0x21a7219772969276a285928572859184954354a197819381438184a082a053a851a85187a0879184718387a175a184a1a081a371a251
private theorem box17503_5_gram529_checked : box17503_5_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram528_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram529_run (by decide +kernel)

private def box17503_5_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram528_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276a2857285918475a154a197814081a37184a082a051a871a484a174a1a081a251))).map Grid.toRows)
private def box17503_5_gram530_run0 : Option (Grid 11) := box17503_5_gram530_run0Rows.map Grid.ofRows
private theorem box17503_5_gram530_run0_eq : (box17503_5_gram528_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276a2857285918475a154a197814081a37184a082a051a871a484a174a1a081a251)) = box17503_5_gram530_run0 := by decide +kernel

private def box17503_5_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram530_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276a2857285918475a154a197814081a371))).map Grid.toRows)
private def box17503_5_gram530_run8 : Option (Grid 11) := box17503_5_gram530_run8Rows.map Grid.ofRows
private theorem box17503_5_gram530_run8_eq : (box17503_5_gram530_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276a2857285918475a154a197814081a371)) = box17503_5_gram530_run8 := by decide +kernel

private def box17503_5_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram530_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276))).map Grid.toRows)
private def box17503_5_gram530_run16 : Option (Grid 11) := box17503_5_gram530_run16Rows.map Grid.ofRows
private theorem box17503_5_gram530_run16_eq : (box17503_5_gram530_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276)) = box17503_5_gram530_run16 := by decide +kernel

private def box17503_5_gram530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram530_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a172a1a981))).map Grid.toRows)
private def box17503_5_gram530_run24 : Option (Grid 11) := box17503_5_gram530_run24Rows.map Grid.ofRows
private theorem box17503_5_gram530_run24_eq : (box17503_5_gram530_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a172a1a981)) = box17503_5_gram530_run24 := by decide +kernel

private def box17503_5_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram530_run24.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_5_gram530_run32 : Option (Grid 11) := box17503_5_gram530_run32Rows.map Grid.ofRows
private theorem box17503_5_gram530_run32_eq : (box17503_5_gram530_run24.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_5_gram530_run32 := by decide +kernel

private theorem box17503_5_gram530_run : box17503_5_gram528_right.bind (run row17503Orientation.signs 35 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276a2857285918475a154a197814081a37184a082a051a871a484a174a1a081a251) = box17503_5_gram530_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276a2857285918475a154a197814081a37184a082a051a871a484a174a1a081a251 box17503_5_gram530_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276a2857285918475a154a197814081a371 box17503_5_gram530_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276 box17503_5_gram530_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a28592859543976292a172a1a981 box17503_5_gram530_run24_eq (box17503_5_gram530_run32_eq))))

def box17503_5_gram530 : Tree 11 := .close 35 0x21a7219772969276a28592859543976292a172a1a98197819381438184a082a021a053a89276a2857285918475a154a197814081a37184a082a051a871a484a174a1a081a251
private theorem box17503_5_gram530_checked : box17503_5_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram528_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram530_run (by decide +kernel)

def box17503_5_gram528 : Tree 11 := .split 11 0x87a14081745187a575a154a151a8518375a853a884a1 1 10 (107421595418691) box17503_5_gram529 box17503_5_gram530
private theorem box17503_5_gram528_checked : box17503_5_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram524_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram528_run box17503_5_gram528_left_eq box17503_5_gram528_right_eq box17503_5_gram529_checked box17503_5_gram530_checked

def box17503_5_gram524 : Tree 11 := .split 3 0xa083a3818031 8 10 (-107421595418692) box17503_5_gram525 box17503_5_gram528
private theorem box17503_5_gram524_checked : box17503_5_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram520_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram524_run box17503_5_gram524_left_eq box17503_5_gram524_right_eq box17503_5_gram525_checked box17503_5_gram528_checked

def box17503_5_gram520 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram521 box17503_5_gram524
private theorem box17503_5_gram520_checked : box17503_5_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram498_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram520_run box17503_5_gram520_left_eq box17503_5_gram520_right_eq box17503_5_gram521_checked box17503_5_gram524_checked

def box17503_5_gram498 : Tree 11 := .split 0 0x0 8 10 (-120189499548354) box17503_5_gram499 box17503_5_gram520
theorem box17503_5_gram498_checked : box17503_5_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram497_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram498_run box17503_5_gram498_left_eq box17503_5_gram498_right_eq box17503_5_gram499_checked box17503_5_gram520_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
