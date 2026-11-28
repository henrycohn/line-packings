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
private theorem box17503_11_gram817_run : box17503_11_gram816_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram816_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram816_left

private def box17503_11_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram816_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram817_left : Option (Grid 11) := box17503_11_gram817_leftRows.map Grid.ofRows
private theorem box17503_11_gram817_left_eq : splitChild? row17503Orientation.signs box17503_11_gram816_left 0 0 1 8 (126722505192529) false = box17503_11_gram817_left := by decide +kernel

private def box17503_11_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram816_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram817_right : Option (Grid 11) := box17503_11_gram817_rightRows.map Grid.ofRows
private theorem box17503_11_gram817_right_eq : splitChild? row17503Orientation.signs box17503_11_gram816_left 0 0 1 8 (126722505192529) true = box17503_11_gram817_right := by decide +kernel

private def box17503_11_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram817_left.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_11_gram818_run0 : Option (Grid 11) := box17503_11_gram818_run0Rows.map Grid.ofRows
private theorem box17503_11_gram818_run0_eq : (box17503_11_gram817_left.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_11_gram818_run0 := by decide +kernel

private theorem box17503_11_gram818_run : box17503_11_gram817_left.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_11_gram818_run0 :=
  box17503_11_gram818_run0_eq

private def box17503_11_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram818_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram818_left : Option (Grid 11) := box17503_11_gram818_leftRows.map Grid.ofRows
private theorem box17503_11_gram818_left_eq : splitChild? row17503Orientation.signs box17503_11_gram818_run0 0 0 1 10 (112041907122222) false = box17503_11_gram818_left := by decide +kernel

private def box17503_11_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram818_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram818_right : Option (Grid 11) := box17503_11_gram818_rightRows.map Grid.ofRows
private theorem box17503_11_gram818_right_eq : splitChild? row17503Orientation.signs box17503_11_gram818_run0 0 0 1 10 (112041907122222) true = box17503_11_gram818_right := by decide +kernel

private def box17503_11_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram818_left.bind (run row17503Orientation.signs 6 0x90415183408153a884a1a381))).map Grid.toRows)
private def box17503_11_gram819_run0 : Option (Grid 11) := box17503_11_gram819_run0Rows.map Grid.ofRows
private theorem box17503_11_gram819_run0_eq : (box17503_11_gram818_left.bind (run row17503Orientation.signs 6 0x90415183408153a884a1a381)) = box17503_11_gram819_run0 := by decide +kernel

private theorem box17503_11_gram819_run : box17503_11_gram818_left.bind (run row17503Orientation.signs 6 0x90415183408153a884a1a381) = box17503_11_gram819_run0 :=
  box17503_11_gram819_run0_eq

private def box17503_11_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram819_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram819_left : Option (Grid 11) := box17503_11_gram819_leftRows.map Grid.ofRows
private theorem box17503_11_gram819_left_eq : splitChild? row17503Orientation.signs box17503_11_gram819_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram819_left := by decide +kernel

private def box17503_11_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram819_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram819_right : Option (Grid 11) := box17503_11_gram819_rightRows.map Grid.ofRows
private theorem box17503_11_gram819_right_eq : splitChild? row17503Orientation.signs box17503_11_gram819_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram819_right := by decide +kernel

private def box17503_11_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram819_left.bind (run row17503Orientation.signs 8 0x9184a25184a0a98075a851a882a5a081))).map Grid.toRows)
private def box17503_11_gram820_run0 : Option (Grid 11) := box17503_11_gram820_run0Rows.map Grid.ofRows
private theorem box17503_11_gram820_run0_eq : (box17503_11_gram819_left.bind (run row17503Orientation.signs 8 0x9184a25184a0a98075a851a882a5a081)) = box17503_11_gram820_run0 := by decide +kernel

private theorem box17503_11_gram820_run : box17503_11_gram819_left.bind (run row17503Orientation.signs 8 0x9184a25184a0a98075a851a882a5a081) = box17503_11_gram820_run0 :=
  box17503_11_gram820_run0_eq

private def box17503_11_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram820_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram820_left : Option (Grid 11) := box17503_11_gram820_leftRows.map Grid.ofRows
private theorem box17503_11_gram820_left_eq : splitChild? row17503Orientation.signs box17503_11_gram820_run0 0 0 1 8 (114613570270901) false = box17503_11_gram820_left := by decide +kernel

private def box17503_11_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram820_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram820_right : Option (Grid 11) := box17503_11_gram820_rightRows.map Grid.ofRows
private theorem box17503_11_gram820_right_eq : splitChild? row17503Orientation.signs box17503_11_gram820_run0 0 0 1 8 (114613570270901) true = box17503_11_gram820_right := by decide +kernel

private def box17503_11_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram820_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a28591849084a08284a182a190a1a081a25180312180))).map Grid.toRows)
private def box17503_11_gram821_run0 : Option (Grid 11) := box17503_11_gram821_run0Rows.map Grid.ofRows
private theorem box17503_11_gram821_run0_eq : (box17503_11_gram820_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a28591849084a08284a182a190a1a081a25180312180)) = box17503_11_gram821_run0 := by decide +kernel

private def box17503_11_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram821_run0.bind (run row17503Orientation.signs 6 0xa92121a0a980a28591849084))).map Grid.toRows)
private def box17503_11_gram821_run8 : Option (Grid 11) := box17503_11_gram821_run8Rows.map Grid.ofRows
private theorem box17503_11_gram821_run8_eq : (box17503_11_gram821_run0.bind (run row17503Orientation.signs 6 0xa92121a0a980a28591849084)) = box17503_11_gram821_run8 := by decide +kernel

private theorem box17503_11_gram821_run : box17503_11_gram820_left.bind (run row17503Orientation.signs 14 0xa92121a0a980a28591849084a08284a182a190a1a081a25180312180) = box17503_11_gram821_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa92121a0a980a28591849084a08284a182a190a1a081a25180312180 box17503_11_gram821_run0_eq (box17503_11_gram821_run8_eq)

def box17503_11_gram821 : Tree 11 := .close 14 0xa92121a0a980a28591849084a08284a182a190a1a081a25180312180
private theorem box17503_11_gram821_checked : box17503_11_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram820_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram821_run (by decide +kernel)

private def box17503_11_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram820_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908487a184a190a1a0818031))).map Grid.toRows)
private def box17503_11_gram822_run0 : Option (Grid 11) := box17503_11_gram822_run0Rows.map Grid.ofRows
private theorem box17503_11_gram822_run0_eq : (box17503_11_gram820_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908487a184a190a1a0818031)) = box17503_11_gram822_run0 := by decide +kernel

private def box17503_11_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram822_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a28597a175a192a1a25182a0a9802180215051a8))).map Grid.toRows)
private def box17503_11_gram822_run8 : Option (Grid 11) := box17503_11_gram822_run8Rows.map Grid.ofRows
private theorem box17503_11_gram822_run8_eq : (box17503_11_gram822_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a28597a175a192a1a25182a0a9802180215051a8)) = box17503_11_gram822_run8 := by decide +kernel

private def box17503_11_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram822_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a28597a1))).map Grid.toRows)
private def box17503_11_gram822_run16 : Option (Grid 11) := box17503_11_gram822_run16Rows.map Grid.ofRows
private theorem box17503_11_gram822_run16_eq : (box17503_11_gram822_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a28597a1)) = box17503_11_gram822_run16 := by decide +kernel

private theorem box17503_11_gram822_run : box17503_11_gram820_right.bind (run row17503Orientation.signs 24 0x219882a721a77296927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908487a184a190a1a0818031) = box17503_11_gram822_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x219882a721a77296927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908487a184a190a1a0818031 box17503_11_gram822_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x219882a721a77296927672a5a28597a175a192a1a25182a0a9802180215051a8 box17503_11_gram822_run8_eq (box17503_11_gram822_run16_eq))

def box17503_11_gram822 : Tree 11 := .close 24 0x219882a721a77296927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908487a184a190a1a0818031
private theorem box17503_11_gram822_checked : box17503_11_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram820_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram822_run (by decide +kernel)

def box17503_11_gram820 : Tree 11 := .split 8 0x9184a25184a0a98075a851a882a5a081 1 8 (114613570270901) box17503_11_gram821 box17503_11_gram822
private theorem box17503_11_gram820_checked : box17503_11_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram819_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram820_run box17503_11_gram820_left_eq box17503_11_gram820_right_eq box17503_11_gram821_checked box17503_11_gram822_checked

private def box17503_11_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram819_right.bind (run row17503Orientation.signs 8 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a19781904182a0a980918475a14081a251873184a075a851a850a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram823_run0 : Option (Grid 11) := box17503_11_gram823_run0Rows.map Grid.ofRows
private theorem box17503_11_gram823_run0_eq : (box17503_11_gram819_right.bind (run row17503Orientation.signs 8 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a19781904182a0a980918475a14081a251873184a075a851a850a8718387a184a1a381a081)) = box17503_11_gram823_run0 := by decide +kernel

private def box17503_11_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram823_run0.bind (run row17503Orientation.signs 8 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a19781904182a0a980918475a14081a251873184a0))).map Grid.toRows)
private def box17503_11_gram823_run8 : Option (Grid 11) := box17503_11_gram823_run8Rows.map Grid.ofRows
private theorem box17503_11_gram823_run8_eq : (box17503_11_gram823_run0.bind (run row17503Orientation.signs 8 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a19781904182a0a980918475a14081a251873184a0)) = box17503_11_gram823_run8 := by decide +kernel

private def box17503_11_gram823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram823_run8.bind (run row17503Orientation.signs 8 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a197819041))).map Grid.toRows)
private def box17503_11_gram823_run16 : Option (Grid 11) := box17503_11_gram823_run16Rows.map Grid.ofRows
private theorem box17503_11_gram823_run16_eq : (box17503_11_gram823_run8.bind (run row17503Orientation.signs 8 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a197819041)) = box17503_11_gram823_run16 := by decide +kernel

private def box17503_11_gram823_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram823_run16.bind (run row17503Orientation.signs 8 0x108380a2a092a082905292a1a98021802130))).map Grid.toRows)
private def box17503_11_gram823_run24 : Option (Grid 11) := box17503_11_gram823_run24Rows.map Grid.ofRows
private theorem box17503_11_gram823_run24_eq : (box17503_11_gram823_run16.bind (run row17503Orientation.signs 8 0x108380a2a092a082905292a1a98021802130)) = box17503_11_gram823_run24 := by decide +kernel

private def box17503_11_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram823_run24.bind (run row17503Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17503_11_gram823_run32 : Option (Grid 11) := box17503_11_gram823_run32Rows.map Grid.ofRows
private theorem box17503_11_gram823_run32_eq : (box17503_11_gram823_run24.bind (run row17503Orientation.signs 1 0x1083)) = box17503_11_gram823_run32 := by decide +kernel

private theorem box17503_11_gram823_run : box17503_11_gram819_right.bind (run row17503Orientation.signs 33 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a19781904182a0a980918475a14081a251873184a075a851a850a8718387a184a1a381a081) = box17503_11_gram823_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a19781904182a0a980918475a14081a251873184a075a851a850a8718387a184a1a381a081 box17503_11_gram823_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a19781904182a0a980918475a14081a251873184a0 box17503_11_gram823_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a197819041 box17503_11_gram823_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x108380a2a092a082905292a1a98021802130 box17503_11_gram823_run24_eq (box17503_11_gram823_run32_eq))))

def box17503_11_gram823 : Tree 11 := .close 33 0x108380a2a092a082905292a1a9802180213032a89276a2857285908490a19781904182a0a980918475a14081a251873184a075a851a850a8718387a184a1a381a081
private theorem box17503_11_gram823_checked : box17503_11_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram819_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram823_run (by decide +kernel)

def box17503_11_gram819 : Tree 11 := .split 6 0x90415183408153a884a1a381 8 10 (-136994537865101) box17503_11_gram820 box17503_11_gram823
private theorem box17503_11_gram819_checked : box17503_11_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram818_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram819_run box17503_11_gram819_left_eq box17503_11_gram819_right_eq box17503_11_gram820_checked box17503_11_gram823_checked

private def box17503_11_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram818_right.bind (run row17503Orientation.signs 3 0x904191a451a4))).map Grid.toRows)
private def box17503_11_gram824_run0 : Option (Grid 11) := box17503_11_gram824_run0Rows.map Grid.ofRows
private theorem box17503_11_gram824_run0_eq : (box17503_11_gram818_right.bind (run row17503Orientation.signs 3 0x904191a451a4)) = box17503_11_gram824_run0 := by decide +kernel

private theorem box17503_11_gram824_run : box17503_11_gram818_right.bind (run row17503Orientation.signs 3 0x904191a451a4) = box17503_11_gram824_run0 :=
  box17503_11_gram824_run0_eq

private def box17503_11_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram824_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram824_left : Option (Grid 11) := box17503_11_gram824_leftRows.map Grid.ofRows
private theorem box17503_11_gram824_left_eq : splitChild? row17503Orientation.signs box17503_11_gram824_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram824_left := by decide +kernel

private def box17503_11_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram824_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram824_right : Option (Grid 11) := box17503_11_gram824_rightRows.map Grid.ofRows
private theorem box17503_11_gram824_right_eq : splitChild? row17503Orientation.signs box17503_11_gram824_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram824_right := by decide +kernel

private def box17503_11_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram824_left.bind (run row17503Orientation.signs 8 0x51a8518390a1a98053a891a882a5a285a381a081))).map Grid.toRows)
private def box17503_11_gram825_run0 : Option (Grid 11) := box17503_11_gram825_run0Rows.map Grid.ofRows
private theorem box17503_11_gram825_run0_eq : (box17503_11_gram824_left.bind (run row17503Orientation.signs 8 0x51a8518390a1a98053a891a882a5a285a381a081)) = box17503_11_gram825_run0 := by decide +kernel

private def box17503_11_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram825_run0.bind (run row17503Orientation.signs 2 0x51a85183))).map Grid.toRows)
private def box17503_11_gram825_run8 : Option (Grid 11) := box17503_11_gram825_run8Rows.map Grid.ofRows
private theorem box17503_11_gram825_run8_eq : (box17503_11_gram825_run0.bind (run row17503Orientation.signs 2 0x51a85183)) = box17503_11_gram825_run8 := by decide +kernel

private theorem box17503_11_gram825_run : box17503_11_gram824_left.bind (run row17503Orientation.signs 10 0x51a8518390a1a98053a891a882a5a285a381a081) = box17503_11_gram825_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a8518390a1a98053a891a882a5a285a381a081 box17503_11_gram825_run0_eq (box17503_11_gram825_run8_eq)

private def box17503_11_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram825_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram825_left : Option (Grid 11) := box17503_11_gram825_leftRows.map Grid.ofRows
private theorem box17503_11_gram825_left_eq : splitChild? row17503Orientation.signs box17503_11_gram825_run8 0 0 1 8 (114613570270901) false = box17503_11_gram825_left := by decide +kernel

private def box17503_11_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram825_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram825_right : Option (Grid 11) := box17503_11_gram825_rightRows.map Grid.ofRows
private theorem box17503_11_gram825_right_eq : splitChild? row17503Orientation.signs box17503_11_gram825_run8 0 0 1 8 (114613570270901) true = box17503_11_gram825_right := by decide +kernel

private def box17503_11_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram825_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a980958050a8a28584a182a19081a25180312180))).map Grid.toRows)
private def box17503_11_gram826_run0 : Option (Grid 11) := box17503_11_gram826_run0Rows.map Grid.ofRows
private theorem box17503_11_gram826_run0_eq : (box17503_11_gram825_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a980958050a8a28584a182a19081a25180312180)) = box17503_11_gram826_run0 := by decide +kernel

private def box17503_11_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram826_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a9809580))).map Grid.toRows)
private def box17503_11_gram826_run8 : Option (Grid 11) := box17503_11_gram826_run8Rows.map Grid.ofRows
private theorem box17503_11_gram826_run8_eq : (box17503_11_gram826_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a9809580)) = box17503_11_gram826_run8 := by decide +kernel

private theorem box17503_11_gram826_run : box17503_11_gram825_left.bind (run row17503Orientation.signs 16 0x809490a2a082905292a14081a980958050a8a28584a182a19081a25180312180) = box17503_11_gram826_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2a082905292a14081a980958050a8a28584a182a19081a25180312180 box17503_11_gram826_run0_eq (box17503_11_gram826_run8_eq)

def box17503_11_gram826 : Tree 11 := .close 16 0x809490a2a082905292a14081a980958050a8a28584a182a19081a25180312180
private theorem box17503_11_gram826_checked : box17503_11_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram825_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram826_run (by decide +kernel)

private def box17503_11_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram825_right.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2905292a172a142a1a980648021802130612032a8a2859543605254a193814381408182a042a050a884a1a08190818031))).map Grid.toRows)
private def box17503_11_gram827_run0 : Option (Grid 11) := box17503_11_gram827_run0Rows.map Grid.ofRows
private theorem box17503_11_gram827_run0_eq : (box17503_11_gram825_right.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2905292a172a142a1a980648021802130612032a8a2859543605254a193814381408182a042a050a884a1a08190818031)) = box17503_11_gram827_run0 := by decide +kernel

private def box17503_11_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram827_run0.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2905292a172a142a1a980648021802130612032a8a2859543605254a193814381))).map Grid.toRows)
private def box17503_11_gram827_run8 : Option (Grid 11) := box17503_11_gram827_run8Rows.map Grid.ofRows
private theorem box17503_11_gram827_run8_eq : (box17503_11_gram827_run0.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2905292a172a142a1a980648021802130612032a8a2859543605254a193814381)) = box17503_11_gram827_run8 := by decide +kernel

private def box17503_11_gram827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram827_run8.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2905292a172a142a1a980648021802130))).map Grid.toRows)
private def box17503_11_gram827_run16 : Option (Grid 11) := box17503_11_gram827_run16Rows.map Grid.ofRows
private theorem box17503_11_gram827_run16_eq : (box17503_11_gram827_run8.bind (run row17503Orientation.signs 8 0x421040982176619491a290a2905292a172a142a1a980648021802130)) = box17503_11_gram827_run16 := by decide +kernel

private def box17503_11_gram827_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram827_run16.bind (run row17503Orientation.signs 6 0x421040982176619491a290a2))).map Grid.toRows)
private def box17503_11_gram827_run24 : Option (Grid 11) := box17503_11_gram827_run24Rows.map Grid.ofRows
private theorem box17503_11_gram827_run24_eq : (box17503_11_gram827_run16.bind (run row17503Orientation.signs 6 0x421040982176619491a290a2)) = box17503_11_gram827_run24 := by decide +kernel

private theorem box17503_11_gram827_run : box17503_11_gram825_right.bind (run row17503Orientation.signs 30 0x421040982176619491a290a2905292a172a142a1a980648021802130612032a8a2859543605254a193814381408182a042a050a884a1a08190818031) = box17503_11_gram827_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x421040982176619491a290a2905292a172a142a1a980648021802130612032a8a2859543605254a193814381408182a042a050a884a1a08190818031 box17503_11_gram827_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x421040982176619491a290a2905292a172a142a1a980648021802130612032a8a2859543605254a193814381 box17503_11_gram827_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x421040982176619491a290a2905292a172a142a1a980648021802130 box17503_11_gram827_run16_eq (box17503_11_gram827_run24_eq)))

def box17503_11_gram827 : Tree 11 := .close 30 0x421040982176619491a290a2905292a172a142a1a980648021802130612032a8a2859543605254a193814381408182a042a050a884a1a08190818031
private theorem box17503_11_gram827_checked : box17503_11_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram825_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram827_run (by decide +kernel)

def box17503_11_gram825 : Tree 11 := .split 10 0x51a8518390a1a98053a891a882a5a285a381a081 1 8 (114613570270901) box17503_11_gram826 box17503_11_gram827
private theorem box17503_11_gram825_checked : box17503_11_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram824_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram825_run box17503_11_gram825_left_eq box17503_11_gram825_right_eq box17503_11_gram826_checked box17503_11_gram827_checked

private def box17503_11_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram824_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a9802180213032a8a2854381904182a054a193814081a25184a053a851a8a381a081))).map Grid.toRows)
private def box17503_11_gram828_run0 : Option (Grid 11) := box17503_11_gram828_run0Rows.map Grid.ofRows
private theorem box17503_11_gram828_run0_eq : (box17503_11_gram824_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a9802180213032a8a2854381904182a054a193814081a25184a053a851a8a381a081)) = box17503_11_gram828_run0 := by decide +kernel

private def box17503_11_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram828_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a9802180213032a8a2854381904182a054a1))).map Grid.toRows)
private def box17503_11_gram828_run8 : Option (Grid 11) := box17503_11_gram828_run8Rows.map Grid.ofRows
private theorem box17503_11_gram828_run8_eq : (box17503_11_gram828_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a9802180213032a8a2854381904182a054a1)) = box17503_11_gram828_run8 := by decide +kernel

private def box17503_11_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram828_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a980))).map Grid.toRows)
private def box17503_11_gram828_run16 : Option (Grid 11) := box17503_11_gram828_run16Rows.map Grid.ofRows
private theorem box17503_11_gram828_run16_eq : (box17503_11_gram828_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a980)) = box17503_11_gram828_run16 := by decide +kernel

private def box17503_11_gram828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram828_run16.bind (run row17503Orientation.signs 7 0x4098809490a2905292a1408184a0))).map Grid.toRows)
private def box17503_11_gram828_run24 : Option (Grid 11) := box17503_11_gram828_run24Rows.map Grid.ofRows
private theorem box17503_11_gram828_run24_eq : (box17503_11_gram828_run16.bind (run row17503Orientation.signs 7 0x4098809490a2905292a1408184a0)) = box17503_11_gram828_run24 := by decide +kernel

private theorem box17503_11_gram828_run : box17503_11_gram824_right.bind (run row17503Orientation.signs 31 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a9802180213032a8a2854381904182a054a193814081a25184a053a851a8a381a081) = box17503_11_gram828_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a9802180213032a8a2854381904182a054a193814081a25184a053a851a8a381a081 box17503_11_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a9802180213032a8a2854381904182a054a1 box17503_11_gram828_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a980 box17503_11_gram828_run16_eq (box17503_11_gram828_run24_eq)))

def box17503_11_gram828 : Tree 11 := .close 31 0x4098809490a2905292a1408184a0218050a8a285954391a2a08282a0a9802180213032a8a2854381904182a054a193814081a25184a053a851a8a381a081
private theorem box17503_11_gram828_checked : box17503_11_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram824_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram828_run (by decide +kernel)

def box17503_11_gram824 : Tree 11 := .split 3 0x904191a451a4 8 10 (-136994537865101) box17503_11_gram825 box17503_11_gram828
private theorem box17503_11_gram824_checked : box17503_11_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram818_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram824_run box17503_11_gram824_left_eq box17503_11_gram824_right_eq box17503_11_gram825_checked box17503_11_gram828_checked

def box17503_11_gram818 : Tree 11 := .split 4 0xa041408184a18031 1 10 (112041907122222) box17503_11_gram819 box17503_11_gram824
private theorem box17503_11_gram818_checked : box17503_11_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram817_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram818_run box17503_11_gram818_left_eq box17503_11_gram818_right_eq box17503_11_gram819_checked box17503_11_gram824_checked

private theorem box17503_11_gram829_run : box17503_11_gram817_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram817_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram817_right

private def box17503_11_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram817_right 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram829_left : Option (Grid 11) := box17503_11_gram829_leftRows.map Grid.ofRows
private theorem box17503_11_gram829_left_eq : splitChild? row17503Orientation.signs box17503_11_gram817_right 0 0 1 10 (112041907122222) false = box17503_11_gram829_left := by decide +kernel

private def box17503_11_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram817_right 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram829_right : Option (Grid 11) := box17503_11_gram829_rightRows.map Grid.ofRows
private theorem box17503_11_gram829_right_eq : splitChild? row17503Orientation.signs box17503_11_gram817_right 0 0 1 10 (112041907122222) true = box17503_11_gram829_right := by decide +kernel

private theorem box17503_11_gram830_run : box17503_11_gram829_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram829_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram829_left

private def box17503_11_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram829_left 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram830_left : Option (Grid 11) := box17503_11_gram830_leftRows.map Grid.ofRows
private theorem box17503_11_gram830_left_eq : splitChild? row17503Orientation.signs box17503_11_gram829_left 0 0 8 10 (-136994537865101) false = box17503_11_gram830_left := by decide +kernel

private def box17503_11_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram829_left 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram830_right : Option (Grid 11) := box17503_11_gram830_rightRows.map Grid.ofRows
private theorem box17503_11_gram830_right_eq : splitChild? row17503Orientation.signs box17503_11_gram829_left 0 0 8 10 (-136994537865101) true = box17503_11_gram830_right := by decide +kernel

private def box17503_11_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram830_left.bind (run row17503Orientation.signs 4 0x82a5a285918484a1))).map Grid.toRows)
private def box17503_11_gram831_run0 : Option (Grid 11) := box17503_11_gram831_run0Rows.map Grid.ofRows
private theorem box17503_11_gram831_run0_eq : (box17503_11_gram830_left.bind (run row17503Orientation.signs 4 0x82a5a285918484a1)) = box17503_11_gram831_run0 := by decide +kernel

private theorem box17503_11_gram831_run : box17503_11_gram830_left.bind (run row17503Orientation.signs 4 0x82a5a285918484a1) = box17503_11_gram831_run0 :=
  box17503_11_gram831_run0_eq

private def box17503_11_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram831_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram831_left : Option (Grid 11) := box17503_11_gram831_leftRows.map Grid.ofRows
private theorem box17503_11_gram831_left_eq : splitChild? row17503Orientation.signs box17503_11_gram831_run0 0 0 1 8 (138831440114157) false = box17503_11_gram831_left := by decide +kernel

private def box17503_11_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram831_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram831_right : Option (Grid 11) := box17503_11_gram831_rightRows.map Grid.ofRows
private theorem box17503_11_gram831_right_eq : splitChild? row17503Orientation.signs box17503_11_gram831_run0 0 0 1 8 (138831440114157) true = box17503_11_gram831_right := by decide +kernel

private def box17503_11_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram831_left.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a850a89084518374a190a17481a0814081a03153a8908384a1a981a38193818031))).map Grid.toRows)
private def box17503_11_gram832_run0 : Option (Grid 11) := box17503_11_gram832_run0Rows.map Grid.ofRows
private theorem box17503_11_gram832_run0_eq : (box17503_11_gram831_left.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a850a89084518374a190a17481a0814081a03153a8908384a1a981a38193818031)) = box17503_11_gram832_run0 := by decide +kernel

private def box17503_11_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram832_run0.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a850a89084518374a190a17481a0814081))).map Grid.toRows)
private def box17503_11_gram832_run8 : Option (Grid 11) := box17503_11_gram832_run8Rows.map Grid.ofRows
private theorem box17503_11_gram832_run8_eq : (box17503_11_gram832_run0.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a850a89084518374a190a17481a0814081)) = box17503_11_gram832_run8 := by decide +kernel

private def box17503_11_gram832_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram832_run8.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a8))).map Grid.toRows)
private def box17503_11_gram832_run16 : Option (Grid 11) := box17503_11_gram832_run16Rows.map Grid.ofRows
private theorem box17503_11_gram832_run16_eq : (box17503_11_gram832_run8.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a8)) = box17503_11_gram832_run16 := by decide +kernel

private def box17503_11_gram832_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram832_run16.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a1))).map Grid.toRows)
private def box17503_11_gram832_run24 : Option (Grid 11) := box17503_11_gram832_run24Rows.map Grid.ofRows
private theorem box17503_11_gram832_run24_eq : (box17503_11_gram832_run16.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a1)) = box17503_11_gram832_run24 := by decide +kernel

private def box17503_11_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram832_run24.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a0))).map Grid.toRows)
private def box17503_11_gram832_run32 : Option (Grid 11) := box17503_11_gram832_run32Rows.map Grid.ofRows
private theorem box17503_11_gram832_run32_eq : (box17503_11_gram832_run24.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a0)) = box17503_11_gram832_run32 := by decide +kernel

private def box17503_11_gram832_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram832_run32.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276))).map Grid.toRows)
private def box17503_11_gram832_run40 : Option (Grid 11) := box17503_11_gram832_run40Rows.map Grid.ofRows
private theorem box17503_11_gram832_run40_eq : (box17503_11_gram832_run32.bind (run row17503Orientation.signs 8 0x6472746272a142a172616480218082404276)) = box17503_11_gram832_run40 := by decide +kernel

private def box17503_11_gram832_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram832_run40.bind (run row17503Orientation.signs 1 0x6472))).map Grid.toRows)
private def box17503_11_gram832_run48 : Option (Grid 11) := box17503_11_gram832_run48Rows.map Grid.ofRows
private theorem box17503_11_gram832_run48_eq : (box17503_11_gram832_run40.bind (run row17503Orientation.signs 1 0x6472)) = box17503_11_gram832_run48 := by decide +kernel

private theorem box17503_11_gram832_run : box17503_11_gram831_left.bind (run row17503Orientation.signs 49 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a850a89084518374a190a17481a0814081a03153a8908384a1a981a38193818031) = box17503_11_gram832_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a850a89084518374a190a17481a0814081a03153a8908384a1a981a38193818031 box17503_11_gram832_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a850a89084518374a190a17481a0814081 box17503_11_gram832_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a8 box17503_11_gram832_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a1 box17503_11_gram832_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a0 box17503_11_gram832_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x6472746272a142a172616480218082404276 box17503_11_gram832_run40_eq (box17503_11_gram832_run48_eq))))))

def box17503_11_gram832 : Tree 11 := .close 49 0x6472746272a142a172616480218082404276a285619491a2869292a172a142a182a021a0a980648061207296a285605292a19081a25182a042a0a9802180215051a850a89084518374a190a17481a0814081a03153a8908384a1a981a38193818031
private theorem box17503_11_gram832_checked : box17503_11_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram831_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram832_run (by decide +kernel)

private def box17503_11_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram831_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0512050a897a193814381a081a941a03175a853a891a851a8718387a1a3818031))).map Grid.toRows)
private def box17503_11_gram833_run0 : Option (Grid 11) := box17503_11_gram833_run0Rows.map Grid.ofRows
private theorem box17503_11_gram833_run0_eq : (box17503_11_gram831_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0512050a897a193814381a081a941a03175a853a891a851a8718387a1a3818031)) = box17503_11_gram833_run0 := by decide +kernel

private def box17503_11_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram833_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0512050a897a193814381a081a941a031))).map Grid.toRows)
private def box17503_11_gram833_run8 : Option (Grid 11) := box17503_11_gram833_run8Rows.map Grid.ofRows
private theorem box17503_11_gram833_run8_eq : (box17503_11_gram833_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0512050a897a193814381a081a941a031)) = box17503_11_gram833_run8 := by decide +kernel

private def box17503_11_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram833_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0))).map Grid.toRows)
private def box17503_11_gram833_run16 : Option (Grid 11) := box17503_11_gram833_run16Rows.map Grid.ofRows
private theorem box17503_11_gram833_run16_eq : (box17503_11_gram833_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0)) = box17503_11_gram833_run16 := by decide +kernel

private def box17503_11_gram833_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram833_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a0))).map Grid.toRows)
private def box17503_11_gram833_run24 : Option (Grid 11) := box17503_11_gram833_run24Rows.map Grid.ofRows
private theorem box17503_11_gram833_run24_eq : (box17503_11_gram833_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a0)) = box17503_11_gram833_run24 := by decide +kernel

private def box17503_11_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram833_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180))).map Grid.toRows)
private def box17503_11_gram833_run32 : Option (Grid 11) := box17503_11_gram833_run32Rows.map Grid.ofRows
private theorem box17503_11_gram833_run32_eq : (box17503_11_gram833_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182312180)) = box17503_11_gram833_run32 := by decide +kernel

private def box17503_11_gram833_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram833_run32.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_11_gram833_run40 : Option (Grid 11) := box17503_11_gram833_run40Rows.map Grid.ofRows
private theorem box17503_11_gram833_run40_eq : (box17503_11_gram833_run32.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_11_gram833_run40 := by decide +kernel

private theorem box17503_11_gram833_run : box17503_11_gram831_right.bind (run row17503Orientation.signs 42 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0512050a897a193814381a081a941a03175a853a891a851a8718387a1a3818031) = box17503_11_gram833_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0512050a897a193814381a081a941a03175a853a891a851a8718387a1a3818031 box17503_11_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0512050a897a193814381a081a941a031 box17503_11_gram833_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0 box17503_11_gram833_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a0 box17503_11_gram833_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a285976292a1725182312180 box17503_11_gram833_run32_eq (box17503_11_gram833_run40_eq)))))

def box17503_11_gram833 : Tree 11 := .close 42 0x21a7219772969276a285976292a1725182312180321072969276a28575a192a1725182a021a051a85198a285954375a154a182a0512050a897a193814381a081a941a03175a853a891a851a8718387a1a3818031
private theorem box17503_11_gram833_checked : box17503_11_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram831_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram833_run (by decide +kernel)

def box17503_11_gram831 : Tree 11 := .split 4 0x82a5a285918484a1 1 8 (138831440114157) box17503_11_gram832 box17503_11_gram833
private theorem box17503_11_gram831_checked : box17503_11_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram830_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram831_run box17503_11_gram831_left_eq box17503_11_gram831_right_eq box17503_11_gram832_checked box17503_11_gram833_checked

private def box17503_11_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram830_right.bind (run row17503Orientation.signs 6 0x90414081a03191a884a1a381))).map Grid.toRows)
private def box17503_11_gram834_run0 : Option (Grid 11) := box17503_11_gram834_run0Rows.map Grid.ofRows
private theorem box17503_11_gram834_run0_eq : (box17503_11_gram830_right.bind (run row17503Orientation.signs 6 0x90414081a03191a884a1a381)) = box17503_11_gram834_run0 := by decide +kernel

private theorem box17503_11_gram834_run : box17503_11_gram830_right.bind (run row17503Orientation.signs 6 0x90414081a03191a884a1a381) = box17503_11_gram834_run0 :=
  box17503_11_gram834_run0_eq

private def box17503_11_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram834_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram834_left : Option (Grid 11) := box17503_11_gram834_leftRows.map Grid.ofRows
private theorem box17503_11_gram834_left_eq : splitChild? row17503Orientation.signs box17503_11_gram834_run0 0 0 1 8 (138831440114157) false = box17503_11_gram834_left := by decide +kernel

private def box17503_11_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram834_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram834_right : Option (Grid 11) := box17503_11_gram834_rightRows.map Grid.ofRows
private theorem box17503_11_gram834_right_eq : splitChild? row17503Orientation.signs box17503_11_gram834_run0 0 0 1 8 (138831440114157) true = box17503_11_gram834_right := by decide +kernel

private def box17503_11_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram834_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a285a98182a0918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram835_run0 : Option (Grid 11) := box17503_11_gram835_run0Rows.map Grid.ofRows
private theorem box17503_11_gram835_run0_eq : (box17503_11_gram834_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a285a98182a0918484a1a0818031)) = box17503_11_gram835_run0 := by decide +kernel

private def box17503_11_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram835_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a0))).map Grid.toRows)
private def box17503_11_gram835_run8 : Option (Grid 11) := box17503_11_gram835_run8Rows.map Grid.ofRows
private theorem box17503_11_gram835_run8_eq : (box17503_11_gram835_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a0)) = box17503_11_gram835_run8 := by decide +kernel

private theorem box17503_11_gram835_run : box17503_11_gram834_left.bind (run row17503Orientation.signs 14 0x21a77296a28597a192a182a021a0a285a98182a0918484a1a0818031) = box17503_11_gram835_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a182a021a0a285a98182a0918484a1a0818031 box17503_11_gram835_run0_eq (box17503_11_gram835_run8_eq)

def box17503_11_gram835 : Tree 11 := .close 14 0x21a77296a28597a192a182a021a0a285a98182a0918484a1a0818031
private theorem box17503_11_gram835_checked : box17503_11_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram834_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram835_run (by decide +kernel)

private def box17503_11_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram834_right.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098927690a2905292a172a121a0a28582a0a251a9809580215051a850a8908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram836_run0 : Option (Grid 11) := box17503_11_gram836_run0Rows.map Grid.ofRows
private theorem box17503_11_gram836_run0_eq : (box17503_11_gram834_right.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098927690a2905292a172a121a0a28582a0a251a9809580215051a850a8908484a190a140a1a981a0818031)) = box17503_11_gram836_run0 := by decide +kernel

private def box17503_11_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram836_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098927690a2905292a172a121a0a28582a0a251a9809580215051a8))).map Grid.toRows)
private def box17503_11_gram836_run8 : Option (Grid 11) := box17503_11_gram836_run8Rows.map Grid.ofRows
private theorem box17503_11_gram836_run8_eq : (box17503_11_gram836_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098927690a2905292a172a121a0a28582a0a251a9809580215051a8)) = box17503_11_gram836_run8 := by decide +kernel

private def box17503_11_gram836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram836_run8.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098927690a2905292a172a1))).map Grid.toRows)
private def box17503_11_gram836_run16 : Option (Grid 11) := box17503_11_gram836_run16Rows.map Grid.ofRows
private theorem box17503_11_gram836_run16_eq : (box17503_11_gram836_run8.bind (run row17503Orientation.signs 8 0x908490a2a941a041849091804098927690a2905292a172a1)) = box17503_11_gram836_run16 := by decide +kernel

private def box17503_11_gram836_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram836_run16.bind (run row17503Orientation.signs 4 0x908490a2a941a041))).map Grid.toRows)
private def box17503_11_gram836_run24 : Option (Grid 11) := box17503_11_gram836_run24Rows.map Grid.ofRows
private theorem box17503_11_gram836_run24_eq : (box17503_11_gram836_run16.bind (run row17503Orientation.signs 4 0x908490a2a941a041)) = box17503_11_gram836_run24 := by decide +kernel

private theorem box17503_11_gram836_run : box17503_11_gram834_right.bind (run row17503Orientation.signs 28 0x908490a2a941a041849091804098927690a2905292a172a121a0a28582a0a251a9809580215051a850a8908484a190a140a1a981a0818031) = box17503_11_gram836_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x908490a2a941a041849091804098927690a2905292a172a121a0a28582a0a251a9809580215051a850a8908484a190a140a1a981a0818031 box17503_11_gram836_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x908490a2a941a041849091804098927690a2905292a172a121a0a28582a0a251a9809580215051a8 box17503_11_gram836_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a2a941a041849091804098927690a2905292a172a1 box17503_11_gram836_run16_eq (box17503_11_gram836_run24_eq)))

def box17503_11_gram836 : Tree 11 := .close 28 0x908490a2a941a041849091804098927690a2905292a172a121a0a28582a0a251a9809580215051a850a8908484a190a140a1a981a0818031
private theorem box17503_11_gram836_checked : box17503_11_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram834_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram836_run (by decide +kernel)

def box17503_11_gram834 : Tree 11 := .split 6 0x90414081a03191a884a1a381 1 8 (138831440114157) box17503_11_gram835 box17503_11_gram836
private theorem box17503_11_gram834_checked : box17503_11_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram830_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram834_run box17503_11_gram834_left_eq box17503_11_gram834_right_eq box17503_11_gram835_checked box17503_11_gram836_checked

def box17503_11_gram830 : Tree 11 := .split 0 0x0 8 10 (-136994537865101) box17503_11_gram831 box17503_11_gram834
private theorem box17503_11_gram830_checked : box17503_11_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram829_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram830_run box17503_11_gram830_left_eq box17503_11_gram830_right_eq box17503_11_gram831_checked box17503_11_gram834_checked

private def box17503_11_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram829_right.bind (run row17503Orientation.signs 5 0x9031938191a891a451a4))).map Grid.toRows)
private def box17503_11_gram837_run0 : Option (Grid 11) := box17503_11_gram837_run0Rows.map Grid.ofRows
private theorem box17503_11_gram837_run0_eq : (box17503_11_gram829_right.bind (run row17503Orientation.signs 5 0x9031938191a891a451a4)) = box17503_11_gram837_run0 := by decide +kernel

private theorem box17503_11_gram837_run : box17503_11_gram829_right.bind (run row17503Orientation.signs 5 0x9031938191a891a451a4) = box17503_11_gram837_run0 :=
  box17503_11_gram837_run0_eq

private def box17503_11_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram837_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram837_left : Option (Grid 11) := box17503_11_gram837_leftRows.map Grid.ofRows
private theorem box17503_11_gram837_left_eq : splitChild? row17503Orientation.signs box17503_11_gram837_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram837_left := by decide +kernel

private def box17503_11_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram837_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram837_right : Option (Grid 11) := box17503_11_gram837_rightRows.map Grid.ofRows
private theorem box17503_11_gram837_right_eq : splitChild? row17503Orientation.signs box17503_11_gram837_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram837_right := by decide +kernel

private def box17503_11_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram837_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_11_gram838_run0 : Option (Grid 11) := box17503_11_gram838_run0Rows.map Grid.ofRows
private theorem box17503_11_gram838_run0_eq : (box17503_11_gram837_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1)) = box17503_11_gram838_run0 := by decide +kernel

private theorem box17503_11_gram838_run : box17503_11_gram837_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1) = box17503_11_gram838_run0 :=
  box17503_11_gram838_run0_eq

private def box17503_11_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram838_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram838_left : Option (Grid 11) := box17503_11_gram838_leftRows.map Grid.ofRows
private theorem box17503_11_gram838_left_eq : splitChild? row17503Orientation.signs box17503_11_gram838_run0 0 0 1 8 (138831440114157) false = box17503_11_gram838_left := by decide +kernel

private def box17503_11_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram838_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram838_right : Option (Grid 11) := box17503_11_gram838_rightRows.map Grid.ofRows
private theorem box17503_11_gram838_right_eq : splitChild? row17503Orientation.signs box17503_11_gram838_run0 0 0 1 8 (138831440114157) true = box17503_11_gram838_right := by decide +kernel

private def box17503_11_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram838_left.bind (run row17503Orientation.signs 8 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a154a14381a0814081a031a98053a851a8718387a184a1a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram839_run0 : Option (Grid 11) := box17503_11_gram839_run0Rows.map Grid.ofRows
private theorem box17503_11_gram839_run0_eq : (box17503_11_gram838_left.bind (run row17503Orientation.signs 8 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a154a14381a0814081a031a98053a851a8718387a184a1a3819381a08190818031)) = box17503_11_gram839_run0 := by decide +kernel

private def box17503_11_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram839_run0.bind (run row17503Orientation.signs 8 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a154a14381a0814081a031a98053a851a8))).map Grid.toRows)
private def box17503_11_gram839_run8 : Option (Grid 11) := box17503_11_gram839_run8Rows.map Grid.ofRows
private theorem box17503_11_gram839_run8_eq : (box17503_11_gram839_run0.bind (run row17503Orientation.signs 8 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a154a14381a0814081a031a98053a851a8)) = box17503_11_gram839_run8 := by decide +kernel

private def box17503_11_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram839_run8.bind (run row17503Orientation.signs 8 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a1))).map Grid.toRows)
private def box17503_11_gram839_run16 : Option (Grid 11) := box17503_11_gram839_run16Rows.map Grid.ofRows
private theorem box17503_11_gram839_run16_eq : (box17503_11_gram839_run8.bind (run row17503Orientation.signs 8 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a1)) = box17503_11_gram839_run16 := by decide +kernel

private def box17503_11_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram839_run16.bind (run row17503Orientation.signs 8 0x80212180824021a942969276a28592a17251425182a0648021806052))).map Grid.toRows)
private def box17503_11_gram839_run24 : Option (Grid 11) := box17503_11_gram839_run24Rows.map Grid.ofRows
private theorem box17503_11_gram839_run24_eq : (box17503_11_gram839_run16.bind (run row17503Orientation.signs 8 0x80212180824021a942969276a28592a17251425182a0648021806052)) = box17503_11_gram839_run24 := by decide +kernel

private def box17503_11_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram839_run24.bind (run row17503Orientation.signs 6 0x80212180824021a942969276))).map Grid.toRows)
private def box17503_11_gram839_run32 : Option (Grid 11) := box17503_11_gram839_run32Rows.map Grid.ofRows
private theorem box17503_11_gram839_run32_eq : (box17503_11_gram839_run24.bind (run row17503Orientation.signs 6 0x80212180824021a942969276)) = box17503_11_gram839_run32 := by decide +kernel

private theorem box17503_11_gram839_run : box17503_11_gram838_left.bind (run row17503Orientation.signs 38 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a154a14381a0814081a031a98053a851a8718387a184a1a3819381a08190818031) = box17503_11_gram839_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a154a14381a0814081a031a98053a851a8718387a184a1a3819381a08190818031 box17503_11_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a154a14381a0814081a031a98053a851a8 box17503_11_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a1 box17503_11_gram839_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80212180824021a942969276a28592a17251425182a0648021806052 box17503_11_gram839_run24_eq (box17503_11_gram839_run32_eq))))

def box17503_11_gram839 : Tree 11 := .close 38 0x80212180824021a942969276a28592a17251425182a064802180605275a1a25121a051a850a85198954397a154a14381a0814081a031a98053a851a8718387a184a1a3819381a08190818031
private theorem box17503_11_gram839_checked : box17503_11_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram838_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram839_run (by decide +kernel)

private def box17503_11_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram838_right.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941703153a891a851a850a8a0987183504387a184a1a3814381a081908140818031))).map Grid.toRows)
private def box17503_11_gram840_run0 : Option (Grid 11) := box17503_11_gram840_run0Rows.map Grid.ofRows
private theorem box17503_11_gram840_run0_eq : (box17503_11_gram838_right.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941703153a891a851a850a8a0987183504387a184a1a3814381a081908140818031)) = box17503_11_gram840_run0 := by decide +kernel

private def box17503_11_gram840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram840_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941703153a891a851a850a8a09871835043))).map Grid.toRows)
private def box17503_11_gram840_run8 : Option (Grid 11) := box17503_11_gram840_run8Rows.map Grid.ofRows
private theorem box17503_11_gram840_run8_eq : (box17503_11_gram840_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941703153a891a851a850a8a09871835043)) = box17503_11_gram840_run8 := by decide +kernel

private def box17503_11_gram840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram840_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941))).map Grid.toRows)
private def box17503_11_gram840_run16 : Option (Grid 11) := box17503_11_gram840_run16Rows.map Grid.ofRows
private theorem box17503_11_gram840_run16_eq : (box17503_11_gram840_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941)) = box17503_11_gram840_run16 := by decide +kernel

private def box17503_11_gram840_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram840_run16.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a1))).map Grid.toRows)
private def box17503_11_gram840_run24 : Option (Grid 11) := box17503_11_gram840_run24Rows.map Grid.ofRows
private theorem box17503_11_gram840_run24_eq : (box17503_11_gram840_run16.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a1)) = box17503_11_gram840_run24 := by decide +kernel

private def box17503_11_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram840_run24.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a1))).map Grid.toRows)
private def box17503_11_gram840_run32 : Option (Grid 11) := box17503_11_gram840_run32Rows.map Grid.ofRows
private theorem box17503_11_gram840_run32_eq : (box17503_11_gram840_run24.bind (run row17503Orientation.signs 8 0x80646052657186906480612050989076605275a1)) = box17503_11_gram840_run32 := by decide +kernel

private def box17503_11_gram840_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram840_run32.bind (run row17503Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box17503_11_gram840_run40 : Option (Grid 11) := box17503_11_gram840_run40Rows.map Grid.ofRows
private theorem box17503_11_gram840_run40_eq : (box17503_11_gram840_run32.bind (run row17503Orientation.signs 2 0x80646052)) = box17503_11_gram840_run40 := by decide +kernel

private theorem box17503_11_gram840_run : box17503_11_gram838_right.bind (run row17503Orientation.signs 42 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941703153a891a851a850a8a0987183504387a184a1a3814381a081908140818031) = box17503_11_gram840_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941703153a891a851a850a8a0987183504387a184a1a3814381a081908140818031 box17503_11_gram840_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941703153a891a851a850a8a09871835043 box17503_11_gram840_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941 box17503_11_gram840_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a1 box17503_11_gram840_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x80646052657186906480612050989076605275a1 box17503_11_gram840_run32_eq (box17503_11_gram840_run40_eq)))))

def box17503_11_gram840 : Tree 11 := .close 42 0x80646052657186906480612050989076605275a16571403195a851986194954375a154a164a961a9519895a397a193814381a941703153a891a851a850a8a0987183504387a184a1a3814381a081908140818031
private theorem box17503_11_gram840_checked : box17503_11_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram838_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram840_run (by decide +kernel)

def box17503_11_gram838 : Tree 11 := .split 7 0x54a153a891a851a882a5a28584a1 1 8 (138831440114157) box17503_11_gram839 box17503_11_gram840
private theorem box17503_11_gram838_checked : box17503_11_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram837_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram838_run box17503_11_gram838_left_eq box17503_11_gram838_right_eq box17503_11_gram839_checked box17503_11_gram840_checked

private def box17503_11_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram837_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_11_gram841_run0 : Option (Grid 11) := box17503_11_gram841_run0Rows.map Grid.ofRows
private theorem box17503_11_gram841_run0_eq : (box17503_11_gram837_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_11_gram841_run0 := by decide +kernel

private theorem box17503_11_gram841_run : box17503_11_gram837_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_11_gram841_run0 :=
  box17503_11_gram841_run0_eq

private def box17503_11_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram841_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram841_left : Option (Grid 11) := box17503_11_gram841_leftRows.map Grid.ofRows
private theorem box17503_11_gram841_left_eq : splitChild? row17503Orientation.signs box17503_11_gram841_run0 0 0 1 8 (138831440114157) false = box17503_11_gram841_left := by decide +kernel

private def box17503_11_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram841_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram841_right : Option (Grid 11) := box17503_11_gram841_rightRows.map Grid.ofRows
private theorem box17503_11_gram841_right_eq : splitChild? row17503Orientation.signs box17503_11_gram841_run0 0 0 1 8 (138831440114157) true = box17503_11_gram841_right := by decide +kernel

private def box17503_11_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram841_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a285869292a182a021a0a980a28560529081408182a050a884a190a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram842_run0 : Option (Grid 11) := box17503_11_gram842_run0Rows.map Grid.ofRows
private theorem box17503_11_gram842_run0_eq : (box17503_11_gram841_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a285869292a182a021a0a980a28560529081408182a050a884a190a1a981a0818031)) = box17503_11_gram842_run0 := by decide +kernel

private def box17503_11_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram842_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a285869292a182a021a0a980a28560529081))).map Grid.toRows)
private def box17503_11_gram842_run8 : Option (Grid 11) := box17503_11_gram842_run8Rows.map Grid.ofRows
private theorem box17503_11_gram842_run8_eq : (box17503_11_gram842_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a285869292a182a021a0a980a28560529081)) = box17503_11_gram842_run8 := by decide +kernel

private def box17503_11_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram842_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a285))).map Grid.toRows)
private def box17503_11_gram842_run16 : Option (Grid 11) := box17503_11_gram842_run16Rows.map Grid.ofRows
private theorem box17503_11_gram842_run16_eq : (box17503_11_gram842_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021806120a285)) = box17503_11_gram842_run16 := by decide +kernel

private theorem box17503_11_gram842_run : box17503_11_gram841_left.bind (run row17503Orientation.signs 24 0x2176619491a272a1648021806120a285869292a182a021a0a980a28560529081408182a050a884a190a1a981a0818031) = box17503_11_gram842_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x2176619491a272a1648021806120a285869292a182a021a0a980a28560529081408182a050a884a190a1a981a0818031 box17503_11_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619491a272a1648021806120a285869292a182a021a0a980a28560529081 box17503_11_gram842_run8_eq (box17503_11_gram842_run16_eq))

def box17503_11_gram842 : Tree 11 := .close 24 0x2176619491a272a1648021806120a285869292a182a021a0a980a28560529081408182a050a884a190a1a981a0818031
private theorem box17503_11_gram842_checked : box17503_11_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram842_run (by decide +kernel)

private def box17503_11_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram841_right.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a85198954397a154a193814381a0819081a941a03153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_11_gram843_run0 : Option (Grid 11) := box17503_11_gram843_run0Rows.map Grid.ofRows
private theorem box17503_11_gram843_run0_eq : (box17503_11_gram841_right.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a85198954397a154a193814381a0819081a941a03153a891a851a8718387a184a1a3818031)) = box17503_11_gram843_run0 := by decide +kernel

private def box17503_11_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram843_run0.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a85198954397a154a193814381a0819081a941a031))).map Grid.toRows)
private def box17503_11_gram843_run8 : Option (Grid 11) := box17503_11_gram843_run8Rows.map Grid.ofRows
private theorem box17503_11_gram843_run8_eq : (box17503_11_gram843_run0.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a85198954397a154a193814381a0819081a941a031)) = box17503_11_gram843_run8 := by decide +kernel

private def box17503_11_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram843_run8.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a851989543))).map Grid.toRows)
private def box17503_11_gram843_run16 : Option (Grid 11) := box17503_11_gram843_run16Rows.map Grid.ofRows
private theorem box17503_11_gram843_run16_eq : (box17503_11_gram843_run8.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a851989543)) = box17503_11_gram843_run16 := by decide +kernel

private def box17503_11_gram843_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram843_run16.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a0))).map Grid.toRows)
private def box17503_11_gram843_run24 : Option (Grid 11) := box17503_11_gram843_run24Rows.map Grid.ofRows
private theorem box17503_11_gram843_run24_eq : (box17503_11_gram843_run16.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a0)) = box17503_11_gram843_run24 := by decide +kernel

private def box17503_11_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram843_run24.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1))).map Grid.toRows)
private def box17503_11_gram843_run32 : Option (Grid 11) := box17503_11_gram843_run32Rows.map Grid.ofRows
private theorem box17503_11_gram843_run32_eq : (box17503_11_gram843_run24.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1)) = box17503_11_gram843_run32 := by decide +kernel

private def box17503_11_gram843_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram843_run32.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a9418231))).map Grid.toRows)
private def box17503_11_gram843_run40 : Option (Grid 11) := box17503_11_gram843_run40Rows.map Grid.ofRows
private theorem box17503_11_gram843_run40_eq : (box17503_11_gram843_run32.bind (run row17503Orientation.signs 8 0xa21021a9a285a092905292a1a271a9418231)) = box17503_11_gram843_run40 := by decide +kernel

private def box17503_11_gram843_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram843_run40.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_11_gram843_run48 : Option (Grid 11) := box17503_11_gram843_run48Rows.map Grid.ofRows
private theorem box17503_11_gram843_run48_eq : (box17503_11_gram843_run40.bind (run row17503Orientation.signs 1 0xa210)) = box17503_11_gram843_run48 := by decide +kernel

private theorem box17503_11_gram843_run : box17503_11_gram841_right.bind (run row17503Orientation.signs 49 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a85198954397a154a193814381a0819081a941a03153a891a851a8718387a184a1a3818031) = box17503_11_gram843_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a85198954397a154a193814381a0819081a941a03153a891a851a8718387a184a1a3818031 box17503_11_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a85198954397a154a193814381a0819081a941a031 box17503_11_gram843_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a851989543 box17503_11_gram843_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a0 box17503_11_gram843_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1 box17503_11_gram843_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9a285a092905292a1a271a9418231 box17503_11_gram843_run40_eq (box17503_11_gram843_run48_eq))))))

def box17503_11_gram843 : Tree 11 := .close 49 0xa21021a9a285a092905292a1a271a94182319180321021a972969276905297a192a1725121a09276a2857183725182a021a087a575a1a25121a051a850a85198954397a154a193814381a0819081a941a03153a891a851a8718387a184a1a3818031
private theorem box17503_11_gram843_checked : box17503_11_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram841_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram843_run (by decide +kernel)

def box17503_11_gram841 : Tree 11 := .split 2 0xa031a381 1 8 (138831440114157) box17503_11_gram842 box17503_11_gram843
private theorem box17503_11_gram841_checked : box17503_11_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram837_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram841_run box17503_11_gram841_left_eq box17503_11_gram841_right_eq box17503_11_gram842_checked box17503_11_gram843_checked

def box17503_11_gram837 : Tree 11 := .split 5 0x9031938191a891a451a4 8 10 (-136994537865101) box17503_11_gram838 box17503_11_gram841
private theorem box17503_11_gram837_checked : box17503_11_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram829_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram837_run box17503_11_gram837_left_eq box17503_11_gram837_right_eq box17503_11_gram838_checked box17503_11_gram841_checked

def box17503_11_gram829 : Tree 11 := .split 0 0x0 1 10 (112041907122222) box17503_11_gram830 box17503_11_gram837
private theorem box17503_11_gram829_checked : box17503_11_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram817_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram829_run box17503_11_gram829_left_eq box17503_11_gram829_right_eq box17503_11_gram830_checked box17503_11_gram837_checked

def box17503_11_gram817 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram818 box17503_11_gram829
theorem box17503_11_gram817_checked : box17503_11_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram816_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram817_run box17503_11_gram817_left_eq box17503_11_gram817_right_eq box17503_11_gram818_checked box17503_11_gram829_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
