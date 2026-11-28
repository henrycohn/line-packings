module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram653_run : box17503_10_gram652_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram652_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram652_left

private def box17503_10_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram652_left 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram653_left : Option (Grid 11) := box17503_10_gram653_leftRows.map Grid.ofRows
private theorem box17503_10_gram653_left_eq : splitChild? row17503Orientation.signs box17503_10_gram652_left 0 0 8 10 (-123794306852361) false = box17503_10_gram653_left := by decide +kernel

private def box17503_10_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram652_left 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram653_right : Option (Grid 11) := box17503_10_gram653_rightRows.map Grid.ofRows
private theorem box17503_10_gram653_right_eq : splitChild? row17503Orientation.signs box17503_10_gram652_left 0 0 8 10 (-123794306852361) true = box17503_10_gram653_right := by decide +kernel

private def box17503_10_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram653_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1))).map Grid.toRows)
private def box17503_10_gram654_run0 : Option (Grid 11) := box17503_10_gram654_run0Rows.map Grid.ofRows
private theorem box17503_10_gram654_run0_eq : (box17503_10_gram653_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1)) = box17503_10_gram654_run0 := by decide +kernel

private theorem box17503_10_gram654_run : box17503_10_gram653_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1) = box17503_10_gram654_run0 :=
  box17503_10_gram654_run0_eq

private def box17503_10_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram654_run0 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram654_left : Option (Grid 11) := box17503_10_gram654_leftRows.map Grid.ofRows
private theorem box17503_10_gram654_left_eq : splitChild? row17503Orientation.signs box17503_10_gram654_run0 0 0 1 8 (77426478609897) false = box17503_10_gram654_left := by decide +kernel

private def box17503_10_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram654_run0 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram654_right : Option (Grid 11) := box17503_10_gram654_rightRows.map Grid.ofRows
private theorem box17503_10_gram654_right_eq : splitChild? row17503Orientation.signs box17503_10_gram654_run0 0 0 1 8 (77426478609897) true = box17503_10_gram654_right := by decide +kernel

private def box17503_10_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram654_left.bind (run row17503Orientation.signs 8 0x92a49081428091a4428142a142104081a980218084a190818031))).map Grid.toRows)
private def box17503_10_gram655_run0 : Option (Grid 11) := box17503_10_gram655_run0Rows.map Grid.ofRows
private theorem box17503_10_gram655_run0_eq : (box17503_10_gram654_left.bind (run row17503Orientation.signs 8 0x92a49081428091a4428142a142104081a980218084a190818031)) = box17503_10_gram655_run0 := by decide +kernel

private def box17503_10_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram655_run0.bind (run row17503Orientation.signs 5 0x92a49081428091a44281))).map Grid.toRows)
private def box17503_10_gram655_run8 : Option (Grid 11) := box17503_10_gram655_run8Rows.map Grid.ofRows
private theorem box17503_10_gram655_run8_eq : (box17503_10_gram655_run0.bind (run row17503Orientation.signs 5 0x92a49081428091a44281)) = box17503_10_gram655_run8 := by decide +kernel

private theorem box17503_10_gram655_run : box17503_10_gram654_left.bind (run row17503Orientation.signs 13 0x92a49081428091a4428142a142104081a980218084a190818031) = box17503_10_gram655_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x92a49081428091a4428142a142104081a980218084a190818031 box17503_10_gram655_run0_eq (box17503_10_gram655_run8_eq)

private def box17503_10_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram655_run8 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram655_left : Option (Grid 11) := box17503_10_gram655_leftRows.map Grid.ofRows
private theorem box17503_10_gram655_left_eq : splitChild? row17503Orientation.signs box17503_10_gram655_run8 0 0 1 10 (161370278254329) false = box17503_10_gram655_left := by decide +kernel

private def box17503_10_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram655_run8 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram655_right : Option (Grid 11) := box17503_10_gram655_rightRows.map Grid.ofRows
private theorem box17503_10_gram655_right_eq : splitChild? row17503Orientation.signs box17503_10_gram655_run8 0 0 1 10 (161370278254329) true = box17503_10_gram655_right := by decide +kernel

private def box17503_10_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram655_left.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a28590529281408184a082a0958050a8a285825484a1a081a041))).map Grid.toRows)
private def box17503_10_gram656_run0 : Option (Grid 11) := box17503_10_gram656_run0Rows.map Grid.ofRows
private theorem box17503_10_gram656_run0_eq : (box17503_10_gram655_left.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a28590529281408184a082a0958050a8a285825484a1a081a041)) = box17503_10_gram656_run0 := by decide +kernel

private def box17503_10_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram656_run0.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a28590529281408184a0))).map Grid.toRows)
private def box17503_10_gram656_run8 : Option (Grid 11) := box17503_10_gram656_run8Rows.map Grid.ofRows
private theorem box17503_10_gram656_run8_eq : (box17503_10_gram656_run0.bind (run row17503Orientation.signs 8 0xa092905292a191802180a940a920a28590529281408184a0)) = box17503_10_gram656_run8 := by decide +kernel

private def box17503_10_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram656_run8.bind (run row17503Orientation.signs 4 0xa092905292a19180))).map Grid.toRows)
private def box17503_10_gram656_run16 : Option (Grid 11) := box17503_10_gram656_run16Rows.map Grid.ofRows
private theorem box17503_10_gram656_run16_eq : (box17503_10_gram656_run8.bind (run row17503Orientation.signs 4 0xa092905292a19180)) = box17503_10_gram656_run16 := by decide +kernel

private theorem box17503_10_gram656_run : box17503_10_gram655_left.bind (run row17503Orientation.signs 20 0xa092905292a191802180a940a920a28590529281408184a082a0958050a8a285825484a1a081a041) = box17503_10_gram656_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa092905292a191802180a940a920a28590529281408184a082a0958050a8a285825484a1a081a041 box17503_10_gram656_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a191802180a940a920a28590529281408184a0 box17503_10_gram656_run8_eq (box17503_10_gram656_run16_eq))

def box17503_10_gram656 : Tree 11 := .close 20 0xa092905292a191802180a940a920a28590529281408184a082a0958050a8a285825484a1a081a041
private theorem box17503_10_gram656_checked : box17503_10_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram655_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram656_run (by decide +kernel)

private def box17503_10_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram655_right.bind (run row17503Orientation.signs 8 0x90a2a290a980a94090a292a1a940a285905292819081408184a082a0958050a8a28591a4825484a1a081a041))).map Grid.toRows)
private def box17503_10_gram657_run0 : Option (Grid 11) := box17503_10_gram657_run0Rows.map Grid.ofRows
private theorem box17503_10_gram657_run0_eq : (box17503_10_gram655_right.bind (run row17503Orientation.signs 8 0x90a2a290a980a94090a292a1a940a285905292819081408184a082a0958050a8a28591a4825484a1a081a041)) = box17503_10_gram657_run0 := by decide +kernel

private def box17503_10_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram657_run0.bind (run row17503Orientation.signs 8 0x90a2a290a980a94090a292a1a940a285905292819081408184a082a0))).map Grid.toRows)
private def box17503_10_gram657_run8 : Option (Grid 11) := box17503_10_gram657_run8Rows.map Grid.ofRows
private theorem box17503_10_gram657_run8_eq : (box17503_10_gram657_run0.bind (run row17503Orientation.signs 8 0x90a2a290a980a94090a292a1a940a285905292819081408184a082a0)) = box17503_10_gram657_run8 := by decide +kernel

private def box17503_10_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram657_run8.bind (run row17503Orientation.signs 6 0x90a2a290a980a94090a292a1))).map Grid.toRows)
private def box17503_10_gram657_run16 : Option (Grid 11) := box17503_10_gram657_run16Rows.map Grid.ofRows
private theorem box17503_10_gram657_run16_eq : (box17503_10_gram657_run8.bind (run row17503Orientation.signs 6 0x90a2a290a980a94090a292a1)) = box17503_10_gram657_run16 := by decide +kernel

private theorem box17503_10_gram657_run : box17503_10_gram655_right.bind (run row17503Orientation.signs 22 0x90a2a290a980a94090a292a1a940a285905292819081408184a082a0958050a8a28591a4825484a1a081a041) = box17503_10_gram657_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90a2a290a980a94090a292a1a940a285905292819081408184a082a0958050a8a28591a4825484a1a081a041 box17503_10_gram657_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2a290a980a94090a292a1a940a285905292819081408184a082a0 box17503_10_gram657_run8_eq (box17503_10_gram657_run16_eq))

def box17503_10_gram657 : Tree 11 := .close 22 0x90a2a290a980a94090a292a1a940a285905292819081408184a082a0958050a8a28591a4825484a1a081a041
private theorem box17503_10_gram657_checked : box17503_10_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram655_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram657_run (by decide +kernel)

def box17503_10_gram655 : Tree 11 := .split 13 0x92a49081428091a4428142a142104081a980218084a190818031 1 10 (161370278254329) box17503_10_gram656 box17503_10_gram657
private theorem box17503_10_gram655_checked : box17503_10_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram654_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram655_run box17503_10_gram655_left_eq box17503_10_gram655_right_eq box17503_10_gram656_checked box17503_10_gram657_checked

private def box17503_10_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram654_right.bind (run row17503Orientation.signs 4 0x904191a840818031))).map Grid.toRows)
private def box17503_10_gram658_run0 : Option (Grid 11) := box17503_10_gram658_run0Rows.map Grid.ofRows
private theorem box17503_10_gram658_run0_eq : (box17503_10_gram654_right.bind (run row17503Orientation.signs 4 0x904191a840818031)) = box17503_10_gram658_run0 := by decide +kernel

private theorem box17503_10_gram658_run : box17503_10_gram654_right.bind (run row17503Orientation.signs 4 0x904191a840818031) = box17503_10_gram658_run0 :=
  box17503_10_gram658_run0_eq

private def box17503_10_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram658_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram658_left : Option (Grid 11) := box17503_10_gram658_leftRows.map Grid.ofRows
private theorem box17503_10_gram658_left_eq : splitChild? row17503Orientation.signs box17503_10_gram658_run0 0 0 1 10 (161370278254329) false = box17503_10_gram658_left := by decide +kernel

private def box17503_10_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram658_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram658_right : Option (Grid 11) := box17503_10_gram658_rightRows.map Grid.ofRows
private theorem box17503_10_gram658_right_eq : splitChild? row17503Orientation.signs box17503_10_gram658_run0 0 0 1 10 (161370278254329) true = box17503_10_gram658_right := by decide +kernel

private def box17503_10_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram658_left.bind (run row17503Orientation.signs 8 0xa04140818490908191a4a980908184a1))).map Grid.toRows)
private def box17503_10_gram659_run0 : Option (Grid 11) := box17503_10_gram659_run0Rows.map Grid.ofRows
private theorem box17503_10_gram659_run0_eq : (box17503_10_gram658_left.bind (run row17503Orientation.signs 8 0xa04140818490908191a4a980908184a1)) = box17503_10_gram659_run0 := by decide +kernel

private theorem box17503_10_gram659_run : box17503_10_gram658_left.bind (run row17503Orientation.signs 8 0xa04140818490908191a4a980908184a1) = box17503_10_gram659_run0 :=
  box17503_10_gram659_run0_eq

private def box17503_10_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram659_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram659_left : Option (Grid 11) := box17503_10_gram659_leftRows.map Grid.ofRows
private theorem box17503_10_gram659_left_eq : splitChild? row17503Orientation.signs box17503_10_gram659_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram659_left := by decide +kernel

private def box17503_10_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram659_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram659_right : Option (Grid 11) := box17503_10_gram659_rightRows.map Grid.ofRows
private theorem box17503_10_gram659_right_eq : splitChild? row17503Orientation.signs box17503_10_gram659_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram659_right := by decide +kernel

private def box17503_10_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram659_left.bind (run row17503Orientation.signs 8 0xa920a21021a991a490a2a09292a19081a94191802180a285905292a182a095802180a28582a091a850a882a5a28591a4a081a980))).map Grid.toRows)
private def box17503_10_gram660_run0 : Option (Grid 11) := box17503_10_gram660_run0Rows.map Grid.ofRows
private theorem box17503_10_gram660_run0_eq : (box17503_10_gram659_left.bind (run row17503Orientation.signs 8 0xa920a21021a991a490a2a09292a19081a94191802180a285905292a182a095802180a28582a091a850a882a5a28591a4a081a980)) = box17503_10_gram660_run0 := by decide +kernel

private def box17503_10_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram660_run0.bind (run row17503Orientation.signs 8 0xa920a21021a991a490a2a09292a19081a94191802180a285905292a182a095802180a285))).map Grid.toRows)
private def box17503_10_gram660_run8 : Option (Grid 11) := box17503_10_gram660_run8Rows.map Grid.ofRows
private theorem box17503_10_gram660_run8_eq : (box17503_10_gram660_run0.bind (run row17503Orientation.signs 8 0xa920a21021a991a490a2a09292a19081a94191802180a285905292a182a095802180a285)) = box17503_10_gram660_run8 := by decide +kernel

private def box17503_10_gram660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram660_run8.bind (run row17503Orientation.signs 8 0xa920a21021a991a490a2a09292a19081a9419180))).map Grid.toRows)
private def box17503_10_gram660_run16 : Option (Grid 11) := box17503_10_gram660_run16Rows.map Grid.ofRows
private theorem box17503_10_gram660_run16_eq : (box17503_10_gram660_run8.bind (run row17503Orientation.signs 8 0xa920a21021a991a490a2a09292a19081a9419180)) = box17503_10_gram660_run16 := by decide +kernel

private def box17503_10_gram660_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram660_run16.bind (run row17503Orientation.signs 2 0xa920a210))).map Grid.toRows)
private def box17503_10_gram660_run24 : Option (Grid 11) := box17503_10_gram660_run24Rows.map Grid.ofRows
private theorem box17503_10_gram660_run24_eq : (box17503_10_gram660_run16.bind (run row17503Orientation.signs 2 0xa920a210)) = box17503_10_gram660_run24 := by decide +kernel

private theorem box17503_10_gram660_run : box17503_10_gram659_left.bind (run row17503Orientation.signs 26 0xa920a21021a991a490a2a09292a19081a94191802180a285905292a182a095802180a28582a091a850a882a5a28591a4a081a980) = box17503_10_gram660_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa920a21021a991a490a2a09292a19081a94191802180a285905292a182a095802180a28582a091a850a882a5a28591a4a081a980 box17503_10_gram660_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa920a21021a991a490a2a09292a19081a94191802180a285905292a182a095802180a285 box17503_10_gram660_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa920a21021a991a490a2a09292a19081a9419180 box17503_10_gram660_run16_eq (box17503_10_gram660_run24_eq)))

def box17503_10_gram660 : Tree 11 := .close 26 0xa920a21021a991a490a2a09292a19081a94191802180a285905292a182a095802180a28582a091a850a882a5a28591a4a081a980
private theorem box17503_10_gram660_checked : box17503_10_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram659_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram660_run (by decide +kernel)

private def box17503_10_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram659_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a12180a920a285905292a1408184a082a021a0a9809580a28582a050a8a081))).map Grid.toRows)
private def box17503_10_gram661_run0 : Option (Grid 11) := box17503_10_gram661_run0Rows.map Grid.ofRows
private theorem box17503_10_gram661_run0_eq : (box17503_10_gram659_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a12180a920a285905292a1408184a082a021a0a9809580a28582a050a8a081)) = box17503_10_gram661_run0 := by decide +kernel

private def box17503_10_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram661_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a12180a920a285905292a1408184a0))).map Grid.toRows)
private def box17503_10_gram661_run8 : Option (Grid 11) := box17503_10_gram661_run8Rows.map Grid.ofRows
private theorem box17503_10_gram661_run8_eq : (box17503_10_gram661_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a12180a920a285905292a1408184a0)) = box17503_10_gram661_run8 := by decide +kernel

private def box17503_10_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram661_run8.bind (run row17503Orientation.signs 4 0x809490a2a0929052))).map Grid.toRows)
private def box17503_10_gram661_run16 : Option (Grid 11) := box17503_10_gram661_run16Rows.map Grid.ofRows
private theorem box17503_10_gram661_run16_eq : (box17503_10_gram661_run8.bind (run row17503Orientation.signs 4 0x809490a2a0929052)) = box17503_10_gram661_run16 := by decide +kernel

private theorem box17503_10_gram661_run : box17503_10_gram659_right.bind (run row17503Orientation.signs 20 0x809490a2a092905292a12180a920a285905292a1408184a082a021a0a9809580a28582a050a8a081) = box17503_10_gram661_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2a092905292a12180a920a285905292a1408184a082a021a0a9809580a28582a050a8a081 box17503_10_gram661_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2a092905292a12180a920a285905292a1408184a0 box17503_10_gram661_run8_eq (box17503_10_gram661_run16_eq))

def box17503_10_gram661 : Tree 11 := .close 20 0x809490a2a092905292a12180a920a285905292a1408184a082a021a0a9809580a28582a050a8a081
private theorem box17503_10_gram661_checked : box17503_10_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram659_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram661_run (by decide +kernel)

def box17503_10_gram659 : Tree 11 := .split 8 0xa04140818490908191a4a980908184a1 8 10 (-136319630653018) box17503_10_gram660 box17503_10_gram661
private theorem box17503_10_gram659_checked : box17503_10_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram658_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram659_run box17503_10_gram659_left_eq box17503_10_gram659_right_eq box17503_10_gram660_checked box17503_10_gram661_checked

private def box17503_10_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram658_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a484a1a381a031))).map Grid.toRows)
private def box17503_10_gram662_run0 : Option (Grid 11) := box17503_10_gram662_run0Rows.map Grid.ofRows
private theorem box17503_10_gram662_run0_eq : (box17503_10_gram658_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a484a1a381a031)) = box17503_10_gram662_run0 := by decide +kernel

private theorem box17503_10_gram662_run : box17503_10_gram658_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a484a1a381a031) = box17503_10_gram662_run0 :=
  box17503_10_gram662_run0_eq

private def box17503_10_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram662_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram662_left : Option (Grid 11) := box17503_10_gram662_leftRows.map Grid.ofRows
private theorem box17503_10_gram662_left_eq : splitChild? row17503Orientation.signs box17503_10_gram662_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram662_left := by decide +kernel

private def box17503_10_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram662_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram662_right : Option (Grid 11) := box17503_10_gram662_rightRows.map Grid.ofRows
private theorem box17503_10_gram662_right_eq : splitChild? row17503Orientation.signs box17503_10_gram662_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram662_right := by decide +kernel

private def box17503_10_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram662_left.bind (run row17503Orientation.signs 8 0x82919281218082408420429692a18490648060524281908140814251218091a851a850a886a782a5a28591a454a387a184a1a981a381a081))).map Grid.toRows)
private def box17503_10_gram663_run0 : Option (Grid 11) := box17503_10_gram663_run0Rows.map Grid.ofRows
private theorem box17503_10_gram663_run0_eq : (box17503_10_gram662_left.bind (run row17503Orientation.signs 8 0x82919281218082408420429692a18490648060524281908140814251218091a851a850a886a782a5a28591a454a387a184a1a981a381a081)) = box17503_10_gram663_run0 := by decide +kernel

private def box17503_10_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram663_run0.bind (run row17503Orientation.signs 8 0x82919281218082408420429692a18490648060524281908140814251218091a851a850a886a782a5))).map Grid.toRows)
private def box17503_10_gram663_run8 : Option (Grid 11) := box17503_10_gram663_run8Rows.map Grid.ofRows
private theorem box17503_10_gram663_run8_eq : (box17503_10_gram663_run0.bind (run row17503Orientation.signs 8 0x82919281218082408420429692a18490648060524281908140814251218091a851a850a886a782a5)) = box17503_10_gram663_run8 := by decide +kernel

private def box17503_10_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram663_run8.bind (run row17503Orientation.signs 8 0x82919281218082408420429692a184906480605242819081))).map Grid.toRows)
private def box17503_10_gram663_run16 : Option (Grid 11) := box17503_10_gram663_run16Rows.map Grid.ofRows
private theorem box17503_10_gram663_run16_eq : (box17503_10_gram663_run8.bind (run row17503Orientation.signs 8 0x82919281218082408420429692a184906480605242819081)) = box17503_10_gram663_run16 := by decide +kernel

private def box17503_10_gram663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram663_run16.bind (run row17503Orientation.signs 4 0x8291928121808240))).map Grid.toRows)
private def box17503_10_gram663_run24 : Option (Grid 11) := box17503_10_gram663_run24Rows.map Grid.ofRows
private theorem box17503_10_gram663_run24_eq : (box17503_10_gram663_run16.bind (run row17503Orientation.signs 4 0x8291928121808240)) = box17503_10_gram663_run24 := by decide +kernel

private theorem box17503_10_gram663_run : box17503_10_gram662_left.bind (run row17503Orientation.signs 28 0x82919281218082408420429692a18490648060524281908140814251218091a851a850a886a782a5a28591a454a387a184a1a981a381a081) = box17503_10_gram663_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x82919281218082408420429692a18490648060524281908140814251218091a851a850a886a782a5a28591a454a387a184a1a981a381a081 box17503_10_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x82919281218082408420429692a18490648060524281908140814251218091a851a850a886a782a5 box17503_10_gram663_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x82919281218082408420429692a184906480605242819081 box17503_10_gram663_run16_eq (box17503_10_gram663_run24_eq)))

def box17503_10_gram663 : Tree 11 := .close 28 0x82919281218082408420429692a18490648060524281908140814251218091a851a850a886a782a5a28591a454a387a184a1a981a381a081
private theorem box17503_10_gram663_checked : box17503_10_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram662_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram663_run (by decide +kernel)

private def box17503_10_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram662_right.bind (run row17503Orientation.signs 8 0x605250a8a04140818490908191a4a9809081))).map Grid.toRows)
private def box17503_10_gram664_run0 : Option (Grid 11) := box17503_10_gram664_run0Rows.map Grid.ofRows
private theorem box17503_10_gram664_run0_eq : (box17503_10_gram662_right.bind (run row17503Orientation.signs 8 0x605250a8a04140818490908191a4a9809081)) = box17503_10_gram664_run0 := by decide +kernel

private def box17503_10_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram664_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_10_gram664_run8 : Option (Grid 11) := box17503_10_gram664_run8Rows.map Grid.ofRows
private theorem box17503_10_gram664_run8_eq : (box17503_10_gram664_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_10_gram664_run8 := by decide +kernel

private theorem box17503_10_gram664_run : box17503_10_gram662_right.bind (run row17503Orientation.signs 9 0x605250a8a04140818490908191a4a9809081) = box17503_10_gram664_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605250a8a04140818490908191a4a9809081 box17503_10_gram664_run0_eq (box17503_10_gram664_run8_eq)

private def box17503_10_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram664_run8 0 0 1 8 (89578455714537) false).map Grid.toRows)
private def box17503_10_gram664_left : Option (Grid 11) := box17503_10_gram664_leftRows.map Grid.ofRows
private theorem box17503_10_gram664_left_eq : splitChild? row17503Orientation.signs box17503_10_gram664_run8 0 0 1 8 (89578455714537) false = box17503_10_gram664_left := by decide +kernel

private def box17503_10_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram664_run8 0 0 1 8 (89578455714537) true).map Grid.toRows)
private def box17503_10_gram664_right : Option (Grid 11) := box17503_10_gram664_rightRows.map Grid.ofRows
private theorem box17503_10_gram664_right_eq : splitChild? row17503Orientation.signs box17503_10_gram664_run8 0 0 1 8 (89578455714537) true = box17503_10_gram664_right := by decide +kernel

private def box17503_10_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram664_left.bind (run row17503Orientation.signs 8 0xa940a920a2859052928182a09580a25050a892a1a0819081408180312180))).map Grid.toRows)
private def box17503_10_gram665_run0 : Option (Grid 11) := box17503_10_gram665_run0Rows.map Grid.ofRows
private theorem box17503_10_gram665_run0_eq : (box17503_10_gram664_left.bind (run row17503Orientation.signs 8 0xa940a920a2859052928182a09580a25050a892a1a0819081408180312180)) = box17503_10_gram665_run0 := by decide +kernel

private def box17503_10_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram665_run0.bind (run row17503Orientation.signs 7 0xa940a920a2859052928182a09580))).map Grid.toRows)
private def box17503_10_gram665_run8 : Option (Grid 11) := box17503_10_gram665_run8Rows.map Grid.ofRows
private theorem box17503_10_gram665_run8_eq : (box17503_10_gram665_run0.bind (run row17503Orientation.signs 7 0xa940a920a2859052928182a09580)) = box17503_10_gram665_run8 := by decide +kernel

private theorem box17503_10_gram665_run : box17503_10_gram664_left.bind (run row17503Orientation.signs 15 0xa940a920a2859052928182a09580a25050a892a1a0819081408180312180) = box17503_10_gram665_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa940a920a2859052928182a09580a25050a892a1a0819081408180312180 box17503_10_gram665_run0_eq (box17503_10_gram665_run8_eq)

def box17503_10_gram665 : Tree 11 := .close 15 0xa940a920a2859052928182a09580a25050a892a1a0819081408180312180
private theorem box17503_10_gram665_checked : box17503_10_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram664_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram665_run (by decide +kernel)

private def box17503_10_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram664_right.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592814281923182a042a06480218091a886a787a184a19381a08140818031))).map Grid.toRows)
private def box17503_10_gram666_run0 : Option (Grid 11) := box17503_10_gram666_run0Rows.map Grid.ofRows
private theorem box17503_10_gram666_run0_eq : (box17503_10_gram664_right.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592814281923182a042a06480218091a886a787a184a19381a08140818031)) = box17503_10_gram666_run0 := by decide +kernel

private def box17503_10_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram666_run0.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592814281923182a042a064802180))).map Grid.toRows)
private def box17503_10_gram666_run8 : Option (Grid 11) := box17503_10_gram666_run8Rows.map Grid.ofRows
private theorem box17503_10_gram666_run8_eq : (box17503_10_gram666_run0.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592814281923182a042a064802180)) = box17503_10_gram666_run8 := by decide +kernel

private def box17503_10_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram666_run8.bind (run row17503Orientation.signs 5 0xa2412180824084204296))).map Grid.toRows)
private def box17503_10_gram666_run16 : Option (Grid 11) := box17503_10_gram666_run16Rows.map Grid.ofRows
private theorem box17503_10_gram666_run16_eq : (box17503_10_gram666_run8.bind (run row17503Orientation.signs 5 0xa2412180824084204296)) = box17503_10_gram666_run16 := by decide +kernel

private theorem box17503_10_gram666_run : box17503_10_gram664_right.bind (run row17503Orientation.signs 21 0xa2412180824084204296a28592814281923182a042a06480218091a886a787a184a19381a08140818031) = box17503_10_gram666_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa2412180824084204296a28592814281923182a042a06480218091a886a787a184a19381a08140818031 box17503_10_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa2412180824084204296a28592814281923182a042a064802180 box17503_10_gram666_run8_eq (box17503_10_gram666_run16_eq))

def box17503_10_gram666 : Tree 11 := .close 21 0xa2412180824084204296a28592814281923182a042a06480218091a886a787a184a19381a08140818031
private theorem box17503_10_gram666_checked : box17503_10_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram664_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram666_run (by decide +kernel)

def box17503_10_gram664 : Tree 11 := .split 9 0x605250a8a04140818490908191a4a9809081 1 8 (89578455714537) box17503_10_gram665 box17503_10_gram666
private theorem box17503_10_gram664_checked : box17503_10_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram662_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram664_run box17503_10_gram664_left_eq box17503_10_gram664_right_eq box17503_10_gram665_checked box17503_10_gram666_checked

def box17503_10_gram662 : Tree 11 := .split 8 0x504354a1438153a851a484a1a381a031 8 10 (-136319630653018) box17503_10_gram663 box17503_10_gram664
private theorem box17503_10_gram662_checked : box17503_10_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram658_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram662_run box17503_10_gram662_left_eq box17503_10_gram662_right_eq box17503_10_gram663_checked box17503_10_gram664_checked

def box17503_10_gram658 : Tree 11 := .split 4 0x904191a840818031 1 10 (161370278254329) box17503_10_gram659 box17503_10_gram662
private theorem box17503_10_gram658_checked : box17503_10_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram654_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram658_run box17503_10_gram658_left_eq box17503_10_gram658_right_eq box17503_10_gram659_checked box17503_10_gram662_checked

def box17503_10_gram654 : Tree 11 := .split 7 0x904191a4a981408182a5a28584a1 1 8 (77426478609897) box17503_10_gram655 box17503_10_gram658
private theorem box17503_10_gram654_checked : box17503_10_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram653_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram654_run box17503_10_gram654_left_eq box17503_10_gram654_right_eq box17503_10_gram655_checked box17503_10_gram658_checked

private theorem box17503_10_gram667_run : box17503_10_gram653_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram653_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram653_right

private def box17503_10_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram653_right 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram667_left : Option (Grid 11) := box17503_10_gram667_leftRows.map Grid.ofRows
private theorem box17503_10_gram667_left_eq : splitChild? row17503Orientation.signs box17503_10_gram653_right 0 0 1 8 (77426478609897) false = box17503_10_gram667_left := by decide +kernel

private def box17503_10_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram653_right 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram667_right : Option (Grid 11) := box17503_10_gram667_rightRows.map Grid.ofRows
private theorem box17503_10_gram667_right_eq : splitChild? row17503Orientation.signs box17503_10_gram653_right 0 0 1 8 (77426478609897) true = box17503_10_gram667_right := by decide +kernel

private def box17503_10_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram667_left.bind (run row17503Orientation.signs 8 0xa980a0814081a071904191a484a17081408187318031))).map Grid.toRows)
private def box17503_10_gram668_run0 : Option (Grid 11) := box17503_10_gram668_run0Rows.map Grid.ofRows
private theorem box17503_10_gram668_run0_eq : (box17503_10_gram667_left.bind (run row17503Orientation.signs 8 0xa980a0814081a071904191a484a17081408187318031)) = box17503_10_gram668_run0 := by decide +kernel

private def box17503_10_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram668_run0.bind (run row17503Orientation.signs 3 0xa980a0814081))).map Grid.toRows)
private def box17503_10_gram668_run8 : Option (Grid 11) := box17503_10_gram668_run8Rows.map Grid.ofRows
private theorem box17503_10_gram668_run8_eq : (box17503_10_gram668_run0.bind (run row17503Orientation.signs 3 0xa980a0814081)) = box17503_10_gram668_run8 := by decide +kernel

private theorem box17503_10_gram668_run : box17503_10_gram667_left.bind (run row17503Orientation.signs 11 0xa980a0814081a071904191a484a17081408187318031) = box17503_10_gram668_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa980a0814081a071904191a484a17081408187318031 box17503_10_gram668_run0_eq (box17503_10_gram668_run8_eq)

private def box17503_10_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram668_run8 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram668_left : Option (Grid 11) := box17503_10_gram668_leftRows.map Grid.ofRows
private theorem box17503_10_gram668_left_eq : splitChild? row17503Orientation.signs box17503_10_gram668_run8 0 0 8 10 (-111268983051704) false = box17503_10_gram668_left := by decide +kernel

private def box17503_10_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram668_run8 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram668_right : Option (Grid 11) := box17503_10_gram668_rightRows.map Grid.ofRows
private theorem box17503_10_gram668_right_eq : splitChild? row17503Orientation.signs box17503_10_gram668_run8 0 0 8 10 (-111268983051704) true = box17503_10_gram668_right := by decide +kernel

private def box17503_10_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram668_left.bind (run row17503Orientation.signs 8 0x50929582905282919281908192a082a02180a94021308210321021a99076a28592856052978182a0a980958050a882a5a28591849084408184a0))).map Grid.toRows)
private def box17503_10_gram669_run0 : Option (Grid 11) := box17503_10_gram669_run0Rows.map Grid.ofRows
private theorem box17503_10_gram669_run0_eq : (box17503_10_gram668_left.bind (run row17503Orientation.signs 8 0x50929582905282919281908192a082a02180a94021308210321021a99076a28592856052978182a0a980958050a882a5a28591849084408184a0)) = box17503_10_gram669_run0 := by decide +kernel

private def box17503_10_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram669_run0.bind (run row17503Orientation.signs 8 0x50929582905282919281908192a082a02180a94021308210321021a99076a28592856052978182a0a980))).map Grid.toRows)
private def box17503_10_gram669_run8 : Option (Grid 11) := box17503_10_gram669_run8Rows.map Grid.ofRows
private theorem box17503_10_gram669_run8_eq : (box17503_10_gram669_run0.bind (run row17503Orientation.signs 8 0x50929582905282919281908192a082a02180a94021308210321021a99076a28592856052978182a0a980)) = box17503_10_gram669_run8 := by decide +kernel

private def box17503_10_gram669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram669_run8.bind (run row17503Orientation.signs 8 0x50929582905282919281908192a082a02180a940213082103210))).map Grid.toRows)
private def box17503_10_gram669_run16 : Option (Grid 11) := box17503_10_gram669_run16Rows.map Grid.ofRows
private theorem box17503_10_gram669_run16_eq : (box17503_10_gram669_run8.bind (run row17503Orientation.signs 8 0x50929582905282919281908192a082a02180a940213082103210)) = box17503_10_gram669_run16 := by decide +kernel

private def box17503_10_gram669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram669_run16.bind (run row17503Orientation.signs 5 0x50929582905282919281))).map Grid.toRows)
private def box17503_10_gram669_run24 : Option (Grid 11) := box17503_10_gram669_run24Rows.map Grid.ofRows
private theorem box17503_10_gram669_run24_eq : (box17503_10_gram669_run16.bind (run row17503Orientation.signs 5 0x50929582905282919281)) = box17503_10_gram669_run24 := by decide +kernel

private theorem box17503_10_gram669_run : box17503_10_gram668_left.bind (run row17503Orientation.signs 29 0x50929582905282919281908192a082a02180a94021308210321021a99076a28592856052978182a0a980958050a882a5a28591849084408184a0) = box17503_10_gram669_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x50929582905282919281908192a082a02180a94021308210321021a99076a28592856052978182a0a980958050a882a5a28591849084408184a0 box17503_10_gram669_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x50929582905282919281908192a082a02180a94021308210321021a99076a28592856052978182a0a980 box17503_10_gram669_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x50929582905282919281908192a082a02180a940213082103210 box17503_10_gram669_run16_eq (box17503_10_gram669_run24_eq)))

def box17503_10_gram669 : Tree 11 := .close 29 0x50929582905282919281908192a082a02180a94021308210321021a99076a28592856052978182a0a980958050a882a5a28591849084408184a0
private theorem box17503_10_gram669_checked : box17503_10_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram668_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram669_run (by decide +kernel)

private def box17503_10_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram668_right.bind (run row17503Orientation.signs 8 0x905292a09580a9409076a285908460529781408184a082a0a25050a8a081408184a0))).map Grid.toRows)
private def box17503_10_gram670_run0 : Option (Grid 11) := box17503_10_gram670_run0Rows.map Grid.ofRows
private theorem box17503_10_gram670_run0_eq : (box17503_10_gram668_right.bind (run row17503Orientation.signs 8 0x905292a09580a9409076a285908460529781408184a082a0a25050a8a081408184a0)) = box17503_10_gram670_run0 := by decide +kernel

private def box17503_10_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram670_run0.bind (run row17503Orientation.signs 8 0x905292a09580a9409076a285908460529781))).map Grid.toRows)
private def box17503_10_gram670_run8 : Option (Grid 11) := box17503_10_gram670_run8Rows.map Grid.ofRows
private theorem box17503_10_gram670_run8_eq : (box17503_10_gram670_run0.bind (run row17503Orientation.signs 8 0x905292a09580a9409076a285908460529781)) = box17503_10_gram670_run8 := by decide +kernel

private def box17503_10_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram670_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_10_gram670_run16 : Option (Grid 11) := box17503_10_gram670_run16Rows.map Grid.ofRows
private theorem box17503_10_gram670_run16_eq : (box17503_10_gram670_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_10_gram670_run16 := by decide +kernel

private theorem box17503_10_gram670_run : box17503_10_gram668_right.bind (run row17503Orientation.signs 17 0x905292a09580a9409076a285908460529781408184a082a0a25050a8a081408184a0) = box17503_10_gram670_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905292a09580a9409076a285908460529781408184a082a0a25050a8a081408184a0 box17503_10_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a09580a9409076a285908460529781 box17503_10_gram670_run8_eq (box17503_10_gram670_run16_eq))

def box17503_10_gram670 : Tree 11 := .close 17 0x905292a09580a9409076a285908460529781408184a082a0a25050a8a081408184a0
private theorem box17503_10_gram670_checked : box17503_10_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram668_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram670_run (by decide +kernel)

def box17503_10_gram668 : Tree 11 := .split 11 0xa980a0814081a071904191a484a17081408187318031 8 10 (-111268983051704) box17503_10_gram669 box17503_10_gram670
private theorem box17503_10_gram668_checked : box17503_10_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram667_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram668_run box17503_10_gram668_left_eq box17503_10_gram668_right_eq box17503_10_gram669_checked box17503_10_gram670_checked

private def box17503_10_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram667_right.bind (run row17503Orientation.signs 8 0x904191a451a4a981408191a484a18031))).map Grid.toRows)
private def box17503_10_gram671_run0 : Option (Grid 11) := box17503_10_gram671_run0Rows.map Grid.ofRows
private theorem box17503_10_gram671_run0_eq : (box17503_10_gram667_right.bind (run row17503Orientation.signs 8 0x904191a451a4a981408191a484a18031)) = box17503_10_gram671_run0 := by decide +kernel

private theorem box17503_10_gram671_run : box17503_10_gram667_right.bind (run row17503Orientation.signs 8 0x904191a451a4a981408191a484a18031) = box17503_10_gram671_run0 :=
  box17503_10_gram671_run0_eq

private def box17503_10_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram671_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram671_left : Option (Grid 11) := box17503_10_gram671_leftRows.map Grid.ofRows
private theorem box17503_10_gram671_left_eq : splitChild? row17503Orientation.signs box17503_10_gram671_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram671_left := by decide +kernel

private def box17503_10_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram671_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram671_right : Option (Grid 11) := box17503_10_gram671_rightRows.map Grid.ofRows
private theorem box17503_10_gram671_right_eq : splitChild? row17503Orientation.signs box17503_10_gram671_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram671_right := by decide +kernel

private def box17503_10_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram671_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_10_gram672_run0 : Option (Grid 11) := box17503_10_gram672_run0Rows.map Grid.ofRows
private theorem box17503_10_gram672_run0_eq : (box17503_10_gram671_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_10_gram672_run0 := by decide +kernel

private theorem box17503_10_gram672_run : box17503_10_gram671_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_10_gram672_run0 :=
  box17503_10_gram672_run0_eq

private def box17503_10_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram672_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram672_left : Option (Grid 11) := box17503_10_gram672_leftRows.map Grid.ofRows
private theorem box17503_10_gram672_left_eq : splitChild? row17503Orientation.signs box17503_10_gram672_run0 0 0 1 10 (161370278254329) false = box17503_10_gram672_left := by decide +kernel

private def box17503_10_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram672_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram672_right : Option (Grid 11) := box17503_10_gram672_rightRows.map Grid.ofRows
private theorem box17503_10_gram672_right_eq : splitChild? row17503Orientation.signs box17503_10_gram672_run0 0 0 1 10 (161370278254329) true = box17503_10_gram672_right := by decide +kernel

private def box17503_10_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram672_left.bind (run row17503Orientation.signs 8 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a082a042a021a0a9809580a2859184908490626052408184a082a050a840a1a081))).map Grid.toRows)
private def box17503_10_gram673_run0 : Option (Grid 11) := box17503_10_gram673_run0Rows.map Grid.ofRows
private theorem box17503_10_gram673_run0_eq : (box17503_10_gram672_left.bind (run row17503Orientation.signs 8 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a082a042a021a0a9809580a2859184908490626052408184a082a050a840a1a081)) = box17503_10_gram673_run0 := by decide +kernel

private def box17503_10_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram673_run0.bind (run row17503Orientation.signs 8 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a082a042a021a0a9809580a28591849084))).map Grid.toRows)
private def box17503_10_gram673_run8 : Option (Grid 11) := box17503_10_gram673_run8Rows.map Grid.ofRows
private theorem box17503_10_gram673_run8_eq : (box17503_10_gram673_run0.bind (run row17503Orientation.signs 8 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a082a042a021a0a9809580a28591849084)) = box17503_10_gram673_run8 := by decide +kernel

private def box17503_10_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram673_run8.bind (run row17503Orientation.signs 8 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a0))).map Grid.toRows)
private def box17503_10_gram673_run16 : Option (Grid 11) := box17503_10_gram673_run16Rows.map Grid.ofRows
private theorem box17503_10_gram673_run16_eq : (box17503_10_gram673_run8.bind (run row17503Orientation.signs 8 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a0)) = box17503_10_gram673_run16 := by decide +kernel

private def box17503_10_gram673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram673_run16.bind (run row17503Orientation.signs 6 0xa0929052a942a04292a142a1))).map Grid.toRows)
private def box17503_10_gram673_run24 : Option (Grid 11) := box17503_10_gram673_run24Rows.map Grid.ofRows
private theorem box17503_10_gram673_run24_eq : (box17503_10_gram673_run16.bind (run row17503Orientation.signs 6 0xa0929052a942a04292a142a1)) = box17503_10_gram673_run24 := by decide +kernel

private theorem box17503_10_gram673_run : box17503_10_gram672_left.bind (run row17503Orientation.signs 30 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a082a042a021a0a9809580a2859184908490626052408184a082a050a840a1a081) = box17503_10_gram673_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a082a042a021a0a9809580a2859184908490626052408184a082a050a840a1a081 box17503_10_gram673_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a082a042a021a0a9809580a28591849084 box17503_10_gram673_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a0 box17503_10_gram673_run16_eq (box17503_10_gram673_run24_eq)))

def box17503_10_gram673 : Tree 11 := .close 30 0xa0929052a942a04292a142a12180a9204298a285918492a1908184a082a042a021a0a9809580a2859184908490626052408184a082a050a840a1a081
private theorem box17503_10_gram673_checked : box17503_10_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram672_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram673_run (by decide +kernel)

private def box17503_10_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram672_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a28591a49081408182a0a980a28591a4908182a0a98091a850a884a1a081a041a031))).map Grid.toRows)
private def box17503_10_gram674_run0 : Option (Grid 11) := box17503_10_gram674_run0Rows.map Grid.ofRows
private theorem box17503_10_gram674_run0_eq : (box17503_10_gram672_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a28591a49081408182a0a980a28591a4908182a0a98091a850a884a1a081a041a031)) = box17503_10_gram674_run0 := by decide +kernel

private def box17503_10_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram674_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a28591a49081408182a0a980a28591a49081))).map Grid.toRows)
private def box17503_10_gram674_run8 : Option (Grid 11) := box17503_10_gram674_run8Rows.map Grid.ofRows
private theorem box17503_10_gram674_run8_eq : (box17503_10_gram674_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a28591a49081408182a0a980a28591a49081)) = box17503_10_gram674_run8 := by decide +kernel

private def box17503_10_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram674_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a285))).map Grid.toRows)
private def box17503_10_gram674_run16 : Option (Grid 11) := box17503_10_gram674_run16Rows.map Grid.ofRows
private theorem box17503_10_gram674_run16_eq : (box17503_10_gram674_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a285)) = box17503_10_gram674_run16 := by decide +kernel

private def box17503_10_gram674_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram674_run16.bind (run row17503Orientation.signs 8 0x809490a2a092905292a14081a9412180a92091a491a2))).map Grid.toRows)
private def box17503_10_gram674_run24 : Option (Grid 11) := box17503_10_gram674_run24Rows.map Grid.ofRows
private theorem box17503_10_gram674_run24_eq : (box17503_10_gram674_run16.bind (run row17503Orientation.signs 8 0x809490a2a092905292a14081a9412180a92091a491a2)) = box17503_10_gram674_run24 := by decide +kernel

private def box17503_10_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram674_run24.bind (run row17503Orientation.signs 3 0x809490a2a092))).map Grid.toRows)
private def box17503_10_gram674_run32 : Option (Grid 11) := box17503_10_gram674_run32Rows.map Grid.ofRows
private theorem box17503_10_gram674_run32_eq : (box17503_10_gram674_run24.bind (run row17503Orientation.signs 3 0x809490a2a092)) = box17503_10_gram674_run32 := by decide +kernel

private theorem box17503_10_gram674_run : box17503_10_gram672_right.bind (run row17503Orientation.signs 35 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a28591a49081408182a0a980a28591a4908182a0a98091a850a884a1a081a041a031) = box17503_10_gram674_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a28591a49081408182a0a980a28591a4908182a0a98091a850a884a1a081a041a031 box17503_10_gram674_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a28591a49081408182a0a980a28591a49081 box17503_10_gram674_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a285 box17503_10_gram674_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2a092905292a14081a9412180a92091a491a2 box17503_10_gram674_run24_eq (box17503_10_gram674_run32_eq))))

def box17503_10_gram674 : Tree 11 := .close 35 0x809490a2a092905292a14081a9412180a92091a491a2905292a1908184a021a0a9809580a28591a49081408182a0a980a28591a4908182a0a98091a850a884a1a081a041a031
private theorem box17503_10_gram674_checked : box17503_10_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram672_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram674_run (by decide +kernel)

def box17503_10_gram672 : Tree 11 := .split 2 0x82a5a285 1 10 (161370278254329) box17503_10_gram673 box17503_10_gram674
private theorem box17503_10_gram672_checked : box17503_10_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram671_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram672_run box17503_10_gram672_left_eq box17503_10_gram672_right_eq box17503_10_gram673_checked box17503_10_gram674_checked

private def box17503_10_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram671_right.bind (run row17503Orientation.signs 4 0xa081a041408184a1))).map Grid.toRows)
private def box17503_10_gram675_run0 : Option (Grid 11) := box17503_10_gram675_run0Rows.map Grid.ofRows
private theorem box17503_10_gram675_run0_eq : (box17503_10_gram671_right.bind (run row17503Orientation.signs 4 0xa081a041408184a1)) = box17503_10_gram675_run0 := by decide +kernel

private theorem box17503_10_gram675_run : box17503_10_gram671_right.bind (run row17503Orientation.signs 4 0xa081a041408184a1) = box17503_10_gram675_run0 :=
  box17503_10_gram675_run0_eq

private def box17503_10_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram675_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram675_left : Option (Grid 11) := box17503_10_gram675_leftRows.map Grid.ofRows
private theorem box17503_10_gram675_left_eq : splitChild? row17503Orientation.signs box17503_10_gram675_run0 0 0 1 10 (161370278254329) false = box17503_10_gram675_left := by decide +kernel

private def box17503_10_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram675_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram675_right : Option (Grid 11) := box17503_10_gram675_rightRows.map Grid.ofRows
private theorem box17503_10_gram675_right_eq : splitChild? row17503Orientation.signs box17503_10_gram675_run0 0 0 1 10 (161370278254329) true = box17503_10_gram675_right := by decide +kernel

private def box17503_10_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram675_left.bind (run row17503Orientation.signs 8 0xa920a2859084905292a184a082a021a0a9809580a28591849084408184a082a0a25151a850a8a081))).map Grid.toRows)
private def box17503_10_gram676_run0 : Option (Grid 11) := box17503_10_gram676_run0Rows.map Grid.ofRows
private theorem box17503_10_gram676_run0_eq : (box17503_10_gram675_left.bind (run row17503Orientation.signs 8 0xa920a2859084905292a184a082a021a0a9809580a28591849084408184a082a0a25151a850a8a081)) = box17503_10_gram676_run0 := by decide +kernel

private def box17503_10_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram676_run0.bind (run row17503Orientation.signs 8 0xa920a2859084905292a184a082a021a0a9809580a2859184))).map Grid.toRows)
private def box17503_10_gram676_run8 : Option (Grid 11) := box17503_10_gram676_run8Rows.map Grid.ofRows
private theorem box17503_10_gram676_run8_eq : (box17503_10_gram676_run0.bind (run row17503Orientation.signs 8 0xa920a2859084905292a184a082a021a0a9809580a2859184)) = box17503_10_gram676_run8 := by decide +kernel

private def box17503_10_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram676_run8.bind (run row17503Orientation.signs 4 0xa920a28590849052))).map Grid.toRows)
private def box17503_10_gram676_run16 : Option (Grid 11) := box17503_10_gram676_run16Rows.map Grid.ofRows
private theorem box17503_10_gram676_run16_eq : (box17503_10_gram676_run8.bind (run row17503Orientation.signs 4 0xa920a28590849052)) = box17503_10_gram676_run16 := by decide +kernel

private theorem box17503_10_gram676_run : box17503_10_gram675_left.bind (run row17503Orientation.signs 20 0xa920a2859084905292a184a082a021a0a9809580a28591849084408184a082a0a25151a850a8a081) = box17503_10_gram676_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa920a2859084905292a184a082a021a0a9809580a28591849084408184a082a0a25151a850a8a081 box17503_10_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa920a2859084905292a184a082a021a0a9809580a2859184 box17503_10_gram676_run8_eq (box17503_10_gram676_run16_eq))

def box17503_10_gram676 : Tree 11 := .close 20 0xa920a2859084905292a184a082a021a0a9809580a28591849084408184a082a0a25151a850a8a081
private theorem box17503_10_gram676_checked : box17503_10_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram675_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram676_run (by decide +kernel)

private def box17503_10_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram675_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184908184a082a0a28582a050a8a041))).map Grid.toRows)
private def box17503_10_gram677_run0 : Option (Grid 11) := box17503_10_gram677_run0Rows.map Grid.ofRows
private theorem box17503_10_gram677_run0_eq : (box17503_10_gram675_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184908184a082a0a28582a050a8a041)) = box17503_10_gram677_run0 := by decide +kernel

private def box17503_10_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram677_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285))).map Grid.toRows)
private def box17503_10_gram677_run8 : Option (Grid 11) := box17503_10_gram677_run8Rows.map Grid.ofRows
private theorem box17503_10_gram677_run8_eq : (box17503_10_gram677_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285)) = box17503_10_gram677_run8 := by decide +kernel

private theorem box17503_10_gram677_run : box17503_10_gram675_right.bind (run row17503Orientation.signs 16 0x809490a2905292a121a0a9809580a2859184908184a082a0a28582a050a8a041) = box17503_10_gram677_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a121a0a9809580a2859184908184a082a0a28582a050a8a041 box17503_10_gram677_run0_eq (box17503_10_gram677_run8_eq)

def box17503_10_gram677 : Tree 11 := .close 16 0x809490a2905292a121a0a9809580a2859184908184a082a0a28582a050a8a041
private theorem box17503_10_gram677_checked : box17503_10_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram675_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram677_run (by decide +kernel)

def box17503_10_gram675 : Tree 11 := .split 4 0xa081a041408184a1 1 10 (161370278254329) box17503_10_gram676 box17503_10_gram677
private theorem box17503_10_gram675_checked : box17503_10_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram671_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram675_run box17503_10_gram675_left_eq box17503_10_gram675_right_eq box17503_10_gram676_checked box17503_10_gram677_checked

def box17503_10_gram671 : Tree 11 := .split 8 0x904191a451a4a981408191a484a18031 8 10 (-111268983051704) box17503_10_gram672 box17503_10_gram675
private theorem box17503_10_gram671_checked : box17503_10_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram667_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram671_run box17503_10_gram671_left_eq box17503_10_gram671_right_eq box17503_10_gram672_checked box17503_10_gram675_checked

def box17503_10_gram667 : Tree 11 := .split 0 0x0 1 8 (77426478609897) box17503_10_gram668 box17503_10_gram671
private theorem box17503_10_gram667_checked : box17503_10_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram653_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram667_run box17503_10_gram667_left_eq box17503_10_gram667_right_eq box17503_10_gram668_checked box17503_10_gram671_checked

def box17503_10_gram653 : Tree 11 := .split 0 0x0 8 10 (-123794306852361) box17503_10_gram654 box17503_10_gram667
theorem box17503_10_gram653_checked : box17503_10_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram652_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram653_run box17503_10_gram653_left_eq box17503_10_gram653_right_eq box17503_10_gram654_checked box17503_10_gram667_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
