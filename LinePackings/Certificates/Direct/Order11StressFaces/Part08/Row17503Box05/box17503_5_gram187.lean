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
private theorem box17503_5_gram187_run : box17503_5_gram186_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram186_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram186_left

private def box17503_5_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram186_left 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram187_left : Option (Grid 11) := box17503_5_gram187_leftRows.map Grid.ofRows
private theorem box17503_5_gram187_left_eq : splitChild? row17503Orientation.signs box17503_5_gram186_left 0 0 8 10 (-120189499548354) false = box17503_5_gram187_left := by decide +kernel

private def box17503_5_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram186_left 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram187_right : Option (Grid 11) := box17503_5_gram187_rightRows.map Grid.ofRows
private theorem box17503_5_gram187_right_eq : splitChild? row17503Orientation.signs box17503_5_gram186_left 0 0 8 10 (-120189499548354) true = box17503_5_gram187_right := by decide +kernel

private def box17503_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram187_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_5_gram188_run0 : Option (Grid 11) := box17503_5_gram188_run0Rows.map Grid.ofRows
private theorem box17503_5_gram188_run0_eq : (box17503_5_gram187_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_5_gram188_run0 := by decide +kernel

private theorem box17503_5_gram188_run : box17503_5_gram187_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_5_gram188_run0 :=
  box17503_5_gram188_run0_eq

private def box17503_5_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram188_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram188_left : Option (Grid 11) := box17503_5_gram188_leftRows.map Grid.ofRows
private theorem box17503_5_gram188_left_eq : splitChild? row17503Orientation.signs box17503_5_gram188_run0 0 0 1 8 (172069478299726) false = box17503_5_gram188_left := by decide +kernel

private def box17503_5_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram188_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram188_right : Option (Grid 11) := box17503_5_gram188_rightRows.map Grid.ofRows
private theorem box17503_5_gram188_right_eq : splitChild? row17503Orientation.signs box17503_5_gram188_run0 0 0 1 8 (172069478299726) true = box17503_5_gram188_right := by decide +kernel

private def box17503_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram188_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_5_gram189_run0 : Option (Grid 11) := box17503_5_gram189_run0Rows.map Grid.ofRows
private theorem box17503_5_gram189_run0_eq : (box17503_5_gram188_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_5_gram189_run0 := by decide +kernel

private theorem box17503_5_gram189_run : box17503_5_gram188_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_5_gram189_run0 :=
  box17503_5_gram189_run0_eq

private def box17503_5_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram189_run0 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram189_left : Option (Grid 11) := box17503_5_gram189_leftRows.map Grid.ofRows
private theorem box17503_5_gram189_left_eq : splitChild? row17503Orientation.signs box17503_5_gram189_run0 0 0 1 10 (56349978900044) false = box17503_5_gram189_left := by decide +kernel

private def box17503_5_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram189_run0 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram189_right : Option (Grid 11) := box17503_5_gram189_rightRows.map Grid.ofRows
private theorem box17503_5_gram189_right_eq : splitChild? row17503Orientation.signs box17503_5_gram189_run0 0 0 1 10 (56349978900044) true = box17503_5_gram189_right := by decide +kernel

private def box17503_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram189_left.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97497a175a1a25172515187a97475a174a19781748151a8518787a175a1512051a850a8918487a384a1a381a081a041))).map Grid.toRows)
private def box17503_5_gram190_run0 : Option (Grid 11) := box17503_5_gram190_run0Rows.map Grid.ofRows
private theorem box17503_5_gram190_run0_eq : (box17503_5_gram189_left.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97497a175a1a25172515187a97475a174a19781748151a8518787a175a1512051a850a8918487a384a1a381a081a041)) = box17503_5_gram190_run0 := by decide +kernel

private def box17503_5_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram190_run0.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97497a175a1a25172515187a97475a174a19781748151a8518787a175a15120))).map Grid.toRows)
private def box17503_5_gram190_run8 : Option (Grid 11) := box17503_5_gram190_run8Rows.map Grid.ofRows
private theorem box17503_5_gram190_run8_eq : (box17503_5_gram190_run0.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97497a175a1a25172515187a97475a174a19781748151a8518787a175a15120)) = box17503_5_gram190_run8 := by decide +kernel

private def box17503_5_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram190_run8.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97497a175a1a25172515187a97475a1))).map Grid.toRows)
private def box17503_5_gram190_run16 : Option (Grid 11) := box17503_5_gram190_run16Rows.map Grid.ofRows
private theorem box17503_5_gram190_run16_eq : (box17503_5_gram190_run8.bind (run row17503Orientation.signs 8 0x8051512021a950879276a97497a175a1a25172515187a97475a1)) = box17503_5_gram190_run16 := by decide +kernel

private def box17503_5_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram190_run16.bind (run row17503Orientation.signs 5 0x8051512021a950879276))).map Grid.toRows)
private def box17503_5_gram190_run24 : Option (Grid 11) := box17503_5_gram190_run24Rows.map Grid.ofRows
private theorem box17503_5_gram190_run24_eq : (box17503_5_gram190_run16.bind (run row17503Orientation.signs 5 0x8051512021a950879276)) = box17503_5_gram190_run24 := by decide +kernel

private theorem box17503_5_gram190_run : box17503_5_gram189_left.bind (run row17503Orientation.signs 29 0x8051512021a950879276a97497a175a1a25172515187a97475a174a19781748151a8518787a175a1512051a850a8918487a384a1a381a081a041) = box17503_5_gram190_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8051512021a950879276a97497a175a1a25172515187a97475a174a19781748151a8518787a175a1512051a850a8918487a384a1a381a081a041 box17503_5_gram190_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8051512021a950879276a97497a175a1a25172515187a97475a174a19781748151a8518787a175a15120 box17503_5_gram190_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8051512021a950879276a97497a175a1a25172515187a97475a1 box17503_5_gram190_run16_eq (box17503_5_gram190_run24_eq)))

def box17503_5_gram190 : Tree 11 := .close 29 0x8051512021a950879276a97497a175a1a25172515187a97475a174a19781748151a8518787a175a1512051a850a8918487a384a1a381a081a041
private theorem box17503_5_gram190_checked : box17503_5_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram189_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram190_run (by decide +kernel)

private def box17503_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram189_right.bind (run row17503Orientation.signs 2 0xa041a371))).map Grid.toRows)
private def box17503_5_gram191_run0 : Option (Grid 11) := box17503_5_gram191_run0Rows.map Grid.ofRows
private theorem box17503_5_gram191_run0_eq : (box17503_5_gram189_right.bind (run row17503Orientation.signs 2 0xa041a371)) = box17503_5_gram191_run0 := by decide +kernel

private theorem box17503_5_gram191_run : box17503_5_gram189_right.bind (run row17503Orientation.signs 2 0xa041a371) = box17503_5_gram191_run0 :=
  box17503_5_gram191_run0_eq

private def box17503_5_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram191_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram191_left : Option (Grid 11) := box17503_5_gram191_leftRows.map Grid.ofRows
private theorem box17503_5_gram191_left_eq : splitChild? row17503Orientation.signs box17503_5_gram191_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram191_left := by decide +kernel

private def box17503_5_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram191_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram191_right : Option (Grid 11) := box17503_5_gram191_rightRows.map Grid.ofRows
private theorem box17503_5_gram191_right_eq : splitChild? row17503Orientation.signs box17503_5_gram191_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram191_right := by decide +kernel

private def box17503_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram191_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a474a17451725182a021a075a154a1a25151a8512050a882a584a1a981a381a081))).map Grid.toRows)
private def box17503_5_gram192_run0 : Option (Grid 11) := box17503_5_gram192_run0Rows.map Grid.ofRows
private theorem box17503_5_gram192_run0_eq : (box17503_5_gram191_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a474a17451725182a021a075a154a1a25151a8512050a882a584a1a981a381a081)) = box17503_5_gram192_run0 := by decide +kernel

private def box17503_5_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram192_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a474a17451725182a021a075a154a1a251))).map Grid.toRows)
private def box17503_5_gram192_run8 : Option (Grid 11) := box17503_5_gram192_run8Rows.map Grid.ofRows
private theorem box17503_5_gram192_run8_eq : (box17503_5_gram192_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a474a17451725182a021a075a154a1a251)) = box17503_5_gram192_run8 := by decide +kernel

private def box17503_5_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram192_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a4))).map Grid.toRows)
private def box17503_5_gram192_run16 : Option (Grid 11) := box17503_5_gram192_run16Rows.map Grid.ofRows
private theorem box17503_5_gram192_run16_eq : (box17503_5_gram192_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a4)) = box17503_5_gram192_run16 := by decide +kernel

private def box17503_5_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram192_run16.bind (run row17503Orientation.signs 6 0xa94292a142a1a2514251a921))).map Grid.toRows)
private def box17503_5_gram192_run24 : Option (Grid 11) := box17503_5_gram192_run24Rows.map Grid.ofRows
private theorem box17503_5_gram192_run24_eq : (box17503_5_gram192_run16.bind (run row17503Orientation.signs 6 0xa94292a142a1a2514251a921)) = box17503_5_gram192_run24 := by decide +kernel

private theorem box17503_5_gram192_run : box17503_5_gram191_left.bind (run row17503Orientation.signs 30 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a474a17451725182a021a075a154a1a25151a8512050a882a584a1a981a381a081) = box17503_5_gram192_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a474a17451725182a021a075a154a1a25151a8512050a882a584a1a981a381a081 box17503_5_gram192_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a474a17451725182a021a075a154a1a251 box17503_5_gram192_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a4 box17503_5_gram192_run16_eq (box17503_5_gram192_run24_eq)))

def box17503_5_gram192 : Tree 11 := .close 30 0xa94292a142a1a2514251a9212130321021a932a842989276a28597a474a17451725182a021a075a154a1a25151a8512050a882a584a1a981a381a081
private theorem box17503_5_gram192_checked : box17503_5_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram191_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram192_run (by decide +kernel)

private def box17503_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram191_right.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a172a19781a25151a8518771a49384518387a174a1748175a8918487a384a1a381))).map Grid.toRows)
private def box17503_5_gram193_run0 : Option (Grid 11) := box17503_5_gram193_run0Rows.map Grid.ofRows
private theorem box17503_5_gram193_run0_eq : (box17503_5_gram191_right.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a172a19781a25151a8518771a49384518387a174a1748175a8918487a384a1a381)) = box17503_5_gram193_run0 := by decide +kernel

private def box17503_5_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram193_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a172a19781a25151a8518771a493845183))).map Grid.toRows)
private def box17503_5_gram193_run8 : Option (Grid 11) := box17503_5_gram193_run8Rows.map Grid.ofRows
private theorem box17503_5_gram193_run8_eq : (box17503_5_gram193_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a172a19781a25151a8518771a493845183)) = box17503_5_gram193_run8 := by decide +kernel

private def box17503_5_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram193_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a1))).map Grid.toRows)
private def box17503_5_gram193_run16 : Option (Grid 11) := box17503_5_gram193_run16Rows.map Grid.ofRows
private theorem box17503_5_gram193_run16_eq : (box17503_5_gram193_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a1)) = box17503_5_gram193_run16 := by decide +kernel

private def box17503_5_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram193_run16.bind (run row17503Orientation.signs 7 0x9183934242a1a251425121303210))).map Grid.toRows)
private def box17503_5_gram193_run24 : Option (Grid 11) := box17503_5_gram193_run24Rows.map Grid.ofRows
private theorem box17503_5_gram193_run24_eq : (box17503_5_gram193_run16.bind (run row17503Orientation.signs 7 0x9183934242a1a251425121303210)) = box17503_5_gram193_run24 := by decide +kernel

private theorem box17503_5_gram193_run : box17503_5_gram191_right.bind (run row17503Orientation.signs 31 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a172a19781a25151a8518771a49384518387a174a1748175a8918487a384a1a381) = box17503_5_gram193_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a172a19781a25151a8518771a49384518387a174a1748175a8918487a384a1a381 box17503_5_gram193_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a172a19781a25151a8518771a493845183 box17503_5_gram193_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a1 box17503_5_gram193_run16_eq (box17503_5_gram193_run24_eq)))

def box17503_5_gram193 : Tree 11 := .close 31 0x9183934242a1a25142512130321021a942985187927682a5a97475a154a172a19781a25151a8518771a49384518387a174a1748175a8918487a384a1a381
private theorem box17503_5_gram193_checked : box17503_5_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram193_run (by decide +kernel)

def box17503_5_gram191 : Tree 11 := .split 2 0xa041a371 8 10 (-132957403678016) box17503_5_gram192 box17503_5_gram193
private theorem box17503_5_gram191_checked : box17503_5_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram189_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram191_run box17503_5_gram191_left_eq box17503_5_gram191_right_eq box17503_5_gram192_checked box17503_5_gram193_checked

def box17503_5_gram189 : Tree 11 := .split 4 0x4031438184a18031 1 10 (56349978900044) box17503_5_gram190 box17503_5_gram191
private theorem box17503_5_gram189_checked : box17503_5_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram188_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram189_run box17503_5_gram189_left_eq box17503_5_gram189_right_eq box17503_5_gram190_checked box17503_5_gram191_checked

private def box17503_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram188_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_5_gram194_run0 : Option (Grid 11) := box17503_5_gram194_run0Rows.map Grid.ofRows
private theorem box17503_5_gram194_run0_eq : (box17503_5_gram188_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_5_gram194_run0 := by decide +kernel

private theorem box17503_5_gram194_run : box17503_5_gram188_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_5_gram194_run0 :=
  box17503_5_gram194_run0_eq

private def box17503_5_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram194_run0 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram194_left : Option (Grid 11) := box17503_5_gram194_leftRows.map Grid.ofRows
private theorem box17503_5_gram194_left_eq : splitChild? row17503Orientation.signs box17503_5_gram194_run0 0 0 1 10 (56349978900044) false = box17503_5_gram194_left := by decide +kernel

private def box17503_5_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram194_run0 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram194_right : Option (Grid 11) := box17503_5_gram194_rightRows.map Grid.ofRows
private theorem box17503_5_gram194_right_eq : splitChild? row17503Orientation.signs box17503_5_gram194_run0 0 0 1 10 (56349978900044) true = box17503_5_gram194_right := by decide +kernel

private theorem box17503_5_gram195_run : box17503_5_gram194_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram194_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram194_left

private def box17503_5_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram194_left 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram195_left : Option (Grid 11) := box17503_5_gram195_leftRows.map Grid.ofRows
private theorem box17503_5_gram195_left_eq : splitChild? row17503Orientation.signs box17503_5_gram194_left 0 0 8 10 (-132957403678016) false = box17503_5_gram195_left := by decide +kernel

private def box17503_5_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram194_left 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram195_right : Option (Grid 11) := box17503_5_gram195_rightRows.map Grid.ofRows
private theorem box17503_5_gram195_right_eq : splitChild? row17503Orientation.signs box17503_5_gram194_left 0 0 8 10 (-132957403678016) true = box17503_5_gram195_right := by decide +kernel

private def box17503_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram195_left.bind (run row17503Orientation.signs 8 0x512050a8a041403172a143819041a285918484a140a1a081))).map Grid.toRows)
private def box17503_5_gram196_run0 : Option (Grid 11) := box17503_5_gram196_run0Rows.map Grid.ofRows
private theorem box17503_5_gram196_run0_eq : (box17503_5_gram195_left.bind (run row17503Orientation.signs 8 0x512050a8a041403172a143819041a285918484a140a1a081)) = box17503_5_gram196_run0 := by decide +kernel

private def box17503_5_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram196_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031))).map Grid.toRows)
private def box17503_5_gram196_run8 : Option (Grid 11) := box17503_5_gram196_run8Rows.map Grid.ofRows
private theorem box17503_5_gram196_run8_eq : (box17503_5_gram196_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031)) = box17503_5_gram196_run8 := by decide +kernel

private theorem box17503_5_gram196_run : box17503_5_gram195_left.bind (run row17503Orientation.signs 12 0x512050a8a041403172a143819041a285918484a140a1a081) = box17503_5_gram196_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512050a8a041403172a143819041a285918484a140a1a081 box17503_5_gram196_run0_eq (box17503_5_gram196_run8_eq)

private def box17503_5_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram196_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram196_left : Option (Grid 11) := box17503_5_gram196_leftRows.map Grid.ofRows
private theorem box17503_5_gram196_left_eq : splitChild? row17503Orientation.signs box17503_5_gram196_run8 0 0 1 8 (184433201313025) false = box17503_5_gram196_left := by decide +kernel

private def box17503_5_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram196_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram196_right : Option (Grid 11) := box17503_5_gram196_rightRows.map Grid.ofRows
private theorem box17503_5_gram196_right_eq : splitChild? row17503Orientation.signs box17503_5_gram196_run8 0 0 1 8 (184433201313025) true = box17503_5_gram196_right := by decide +kernel

private def box17503_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram196_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a0a98051a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram197_run0 : Option (Grid 11) := box17503_5_gram197_run0Rows.map Grid.ofRows
private theorem box17503_5_gram197_run0_eq : (box17503_5_gram196_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a0a98051a8918484a190a1a981a0818031)) = box17503_5_gram197_run0 := by decide +kernel

private def box17503_5_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram197_run0.bind (run row17503Orientation.signs 7 0x9276976297a192a172a1a25121a0))).map Grid.toRows)
private def box17503_5_gram197_run8 : Option (Grid 11) := box17503_5_gram197_run8Rows.map Grid.ofRows
private theorem box17503_5_gram197_run8_eq : (box17503_5_gram197_run0.bind (run row17503Orientation.signs 7 0x9276976297a192a172a1a25121a0)) = box17503_5_gram197_run8 := by decide +kernel

private theorem box17503_5_gram197_run : box17503_5_gram196_left.bind (run row17503Orientation.signs 15 0x9276976297a192a172a1a25121a0a98051a8918484a190a1a981a0818031) = box17503_5_gram197_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9276976297a192a172a1a25121a0a98051a8918484a190a1a981a0818031 box17503_5_gram197_run0_eq (box17503_5_gram197_run8_eq)

def box17503_5_gram197 : Tree 11 := .close 15 0x9276976297a192a172a1a25121a0a98051a8918484a190a1a981a0818031
private theorem box17503_5_gram197_checked : box17503_5_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram196_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram197_run (by decide +kernel)

private def box17503_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram196_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a041403121a0a98051a89276908497a184a190a140a1a9814381a0818431))).map Grid.toRows)
private def box17503_5_gram198_run0 : Option (Grid 11) := box17503_5_gram198_run0Rows.map Grid.ofRows
private theorem box17503_5_gram198_run0_eq : (box17503_5_gram196_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a041403121a0a98051a89276908497a184a190a140a1a9814381a0818431)) = box17503_5_gram198_run0 := by decide +kernel

private def box17503_5_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram198_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a041403121a0a98051a892769084))).map Grid.toRows)
private def box17503_5_gram198_run8 : Option (Grid 11) := box17503_5_gram198_run8Rows.map Grid.ofRows
private theorem box17503_5_gram198_run8_eq : (box17503_5_gram198_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251a041403121a0a98051a892769084)) = box17503_5_gram198_run8 := by decide +kernel

private def box17503_5_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram198_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_5_gram198_run16 : Option (Grid 11) := box17503_5_gram198_run16Rows.map Grid.ofRows
private theorem box17503_5_gram198_run16_eq : (box17503_5_gram198_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_5_gram198_run16 := by decide +kernel

private theorem box17503_5_gram198_run : box17503_5_gram196_right.bind (run row17503Orientation.signs 20 0x809490a2905292a1a251a041403121a0a98051a89276908497a184a190a140a1a9814381a0818431) = box17503_5_gram198_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a1a251a041403121a0a98051a89276908497a184a190a140a1a9814381a0818431 box17503_5_gram198_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a251a041403121a0a98051a892769084 box17503_5_gram198_run8_eq (box17503_5_gram198_run16_eq))

def box17503_5_gram198 : Tree 11 := .close 20 0x809490a2905292a1a251a041403121a0a98051a89276908497a184a190a140a1a9814381a0818431
private theorem box17503_5_gram198_checked : box17503_5_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram196_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram198_run (by decide +kernel)

def box17503_5_gram196 : Tree 11 := .split 12 0x512050a8a041403172a143819041a285918484a140a1a081 1 8 (184433201313025) box17503_5_gram197 box17503_5_gram198
private theorem box17503_5_gram196_checked : box17503_5_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram195_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram196_run box17503_5_gram196_left_eq box17503_5_gram196_right_eq box17503_5_gram197_checked box17503_5_gram198_checked

private def box17503_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram195_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1))).map Grid.toRows)
private def box17503_5_gram199_run0 : Option (Grid 11) := box17503_5_gram199_run0Rows.map Grid.ofRows
private theorem box17503_5_gram199_run0_eq : (box17503_5_gram195_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1)) = box17503_5_gram199_run0 := by decide +kernel

private theorem box17503_5_gram199_run : box17503_5_gram195_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1) = box17503_5_gram199_run0 :=
  box17503_5_gram199_run0_eq

private def box17503_5_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram199_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram199_left : Option (Grid 11) := box17503_5_gram199_leftRows.map Grid.ofRows
private theorem box17503_5_gram199_left_eq : splitChild? row17503Orientation.signs box17503_5_gram199_run0 0 0 1 8 (184433201313025) false = box17503_5_gram199_left := by decide +kernel

private def box17503_5_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram199_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram199_right : Option (Grid 11) := box17503_5_gram199_rightRows.map Grid.ofRows
private theorem box17503_5_gram199_right_eq : splitChild? row17503Orientation.signs box17503_5_gram199_run0 0 0 1 8 (184433201313025) true = box17503_5_gram199_right := by decide +kernel

private def box17503_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram199_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25151a8a984918484a1))).map Grid.toRows)
private def box17503_5_gram200_run0 : Option (Grid 11) := box17503_5_gram200_run0Rows.map Grid.ofRows
private theorem box17503_5_gram200_run0_eq : (box17503_5_gram199_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25151a8a984918484a1)) = box17503_5_gram200_run0 := by decide +kernel

private def box17503_5_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram200_run0.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_5_gram200_run8 : Option (Grid 11) := box17503_5_gram200_run8Rows.map Grid.ofRows
private theorem box17503_5_gram200_run8_eq : (box17503_5_gram200_run0.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_5_gram200_run8 := by decide +kernel

private theorem box17503_5_gram200_run : box17503_5_gram199_left.bind (run row17503Orientation.signs 10 0xa21021a9927697a172a1a25151a8a984918484a1) = box17503_5_gram200_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa21021a9927697a172a1a25151a8a984918484a1 box17503_5_gram200_run0_eq (box17503_5_gram200_run8_eq)

def box17503_5_gram200 : Tree 11 := .close 10 0xa21021a9927697a172a1a25151a8a984918484a1
private theorem box17503_5_gram200_checked : box17503_5_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram199_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram200_run (by decide +kernel)

private def box17503_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram199_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a081))).map Grid.toRows)
private def box17503_5_gram201_run0 : Option (Grid 11) := box17503_5_gram201_run0Rows.map Grid.ofRows
private theorem box17503_5_gram201_run0_eq : (box17503_5_gram199_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a081)) = box17503_5_gram201_run0 := by decide +kernel

private def box17503_5_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram201_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_5_gram201_run8 : Option (Grid 11) := box17503_5_gram201_run8Rows.map Grid.ofRows
private theorem box17503_5_gram201_run8_eq : (box17503_5_gram201_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_5_gram201_run8 := by decide +kernel

private theorem box17503_5_gram201_run : box17503_5_gram199_right.bind (run row17503Orientation.signs 12 0xa21021a9927697a172a1a251a94121a051a8918484a1a081) = box17503_5_gram201_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a172a1a251a94121a051a8918484a1a081 box17503_5_gram201_run0_eq (box17503_5_gram201_run8_eq)

def box17503_5_gram201 : Tree 11 := .close 12 0xa21021a9927697a172a1a251a94121a051a8918484a1a081
private theorem box17503_5_gram201_checked : box17503_5_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram199_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram201_run (by decide +kernel)

def box17503_5_gram199 : Tree 11 := .split 6 0x512050a8a0414031438184a1 1 8 (184433201313025) box17503_5_gram200 box17503_5_gram201
private theorem box17503_5_gram199_checked : box17503_5_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram195_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram199_run box17503_5_gram199_left_eq box17503_5_gram199_right_eq box17503_5_gram200_checked box17503_5_gram201_checked

def box17503_5_gram195 : Tree 11 := .split 0 0x0 8 10 (-132957403678016) box17503_5_gram196 box17503_5_gram199
private theorem box17503_5_gram195_checked : box17503_5_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram194_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram195_run box17503_5_gram195_left_eq box17503_5_gram195_right_eq box17503_5_gram196_checked box17503_5_gram199_checked

private def box17503_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram194_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_5_gram202_run0 : Option (Grid 11) := box17503_5_gram202_run0Rows.map Grid.ofRows
private theorem box17503_5_gram202_run0_eq : (box17503_5_gram194_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_5_gram202_run0 := by decide +kernel

private theorem box17503_5_gram202_run : box17503_5_gram194_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_5_gram202_run0 :=
  box17503_5_gram202_run0_eq

private def box17503_5_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram202_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram202_left : Option (Grid 11) := box17503_5_gram202_leftRows.map Grid.ofRows
private theorem box17503_5_gram202_left_eq : splitChild? row17503Orientation.signs box17503_5_gram202_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram202_left := by decide +kernel

private def box17503_5_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram202_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram202_right : Option (Grid 11) := box17503_5_gram202_rightRows.map Grid.ofRows
private theorem box17503_5_gram202_right_eq : splitChild? row17503Orientation.signs box17503_5_gram202_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram202_right := by decide +kernel

private def box17503_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram202_left.bind (run row17503Orientation.signs 8 0x512050a8a04140314381a9419041a285918484a140a1a081))).map Grid.toRows)
private def box17503_5_gram203_run0 : Option (Grid 11) := box17503_5_gram203_run0Rows.map Grid.ofRows
private theorem box17503_5_gram203_run0_eq : (box17503_5_gram202_left.bind (run row17503Orientation.signs 8 0x512050a8a04140314381a9419041a285918484a140a1a081)) = box17503_5_gram203_run0 := by decide +kernel

private def box17503_5_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram203_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031))).map Grid.toRows)
private def box17503_5_gram203_run8 : Option (Grid 11) := box17503_5_gram203_run8Rows.map Grid.ofRows
private theorem box17503_5_gram203_run8_eq : (box17503_5_gram203_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031)) = box17503_5_gram203_run8 := by decide +kernel

private theorem box17503_5_gram203_run : box17503_5_gram202_left.bind (run row17503Orientation.signs 12 0x512050a8a04140314381a9419041a285918484a140a1a081) = box17503_5_gram203_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512050a8a04140314381a9419041a285918484a140a1a081 box17503_5_gram203_run0_eq (box17503_5_gram203_run8_eq)

private def box17503_5_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram203_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram203_left : Option (Grid 11) := box17503_5_gram203_leftRows.map Grid.ofRows
private theorem box17503_5_gram203_left_eq : splitChild? row17503Orientation.signs box17503_5_gram203_run8 0 0 1 8 (184433201313025) false = box17503_5_gram203_left := by decide +kernel

private def box17503_5_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram203_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram203_right : Option (Grid 11) := box17503_5_gram203_rightRows.map Grid.ofRows
private theorem box17503_5_gram203_right_eq : splitChild? row17503Orientation.signs box17503_5_gram203_run8 0 0 1 8 (184433201313025) true = box17503_5_gram203_right := by decide +kernel

private def box17503_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram203_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_5_gram204_run0 : Option (Grid 11) := box17503_5_gram204_run0Rows.map Grid.ofRows
private theorem box17503_5_gram204_run0_eq : (box17503_5_gram203_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8908484a190a140a1a0818031)) = box17503_5_gram204_run0 := by decide +kernel

private def box17503_5_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram204_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a25121a0))).map Grid.toRows)
private def box17503_5_gram204_run8 : Option (Grid 11) := box17503_5_gram204_run8Rows.map Grid.ofRows
private theorem box17503_5_gram204_run8_eq : (box17503_5_gram204_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a25121a0)) = box17503_5_gram204_run8 := by decide +kernel

private theorem box17503_5_gram204_run : box17503_5_gram203_left.bind (run row17503Orientation.signs 14 0x21a7729697a192a1a25121a0a98051a8908484a190a140a1a0818031) = box17503_5_gram204_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a7729697a192a1a25121a0a98051a8908484a190a140a1a0818031 box17503_5_gram204_run0_eq (box17503_5_gram204_run8_eq)

def box17503_5_gram204 : Tree 11 := .close 14 0x21a7729697a192a1a25121a0a98051a8908484a190a140a1a0818031
private theorem box17503_5_gram204_checked : box17503_5_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram203_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram204_run (by decide +kernel)

private def box17503_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram203_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8a081))).map Grid.toRows)
private def box17503_5_gram205_run0 : Option (Grid 11) := box17503_5_gram205_run0Rows.map Grid.ofRows
private theorem box17503_5_gram205_run0_eq : (box17503_5_gram203_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8a081)) = box17503_5_gram205_run0 := by decide +kernel

private def box17503_5_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram205_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_5_gram205_run8 : Option (Grid 11) := box17503_5_gram205_run8Rows.map Grid.ofRows
private theorem box17503_5_gram205_run8_eq : (box17503_5_gram205_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_5_gram205_run8 := by decide +kernel

private theorem box17503_5_gram205_run : box17503_5_gram203_right.bind (run row17503Orientation.signs 12 0x927697a192a172a1a251a94121a0512091a851a850a8a081) = box17503_5_gram205_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a251a94121a0512091a851a850a8a081 box17503_5_gram205_run0_eq (box17503_5_gram205_run8_eq)

def box17503_5_gram205 : Tree 11 := .close 12 0x927697a192a172a1a251a94121a0512091a851a850a8a081
private theorem box17503_5_gram205_checked : box17503_5_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram203_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram205_run (by decide +kernel)

def box17503_5_gram203 : Tree 11 := .split 12 0x512050a8a04140314381a9419041a285918484a140a1a081 1 8 (184433201313025) box17503_5_gram204 box17503_5_gram205
private theorem box17503_5_gram203_checked : box17503_5_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram202_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram203_run box17503_5_gram203_left_eq box17503_5_gram203_right_eq box17503_5_gram204_checked box17503_5_gram205_checked

private def box17503_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram202_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1))).map Grid.toRows)
private def box17503_5_gram206_run0 : Option (Grid 11) := box17503_5_gram206_run0Rows.map Grid.ofRows
private theorem box17503_5_gram206_run0_eq : (box17503_5_gram202_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1)) = box17503_5_gram206_run0 := by decide +kernel

private theorem box17503_5_gram206_run : box17503_5_gram202_right.bind (run row17503Orientation.signs 6 0x512050a8a0414031438184a1) = box17503_5_gram206_run0 :=
  box17503_5_gram206_run0_eq

private def box17503_5_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram206_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram206_left : Option (Grid 11) := box17503_5_gram206_leftRows.map Grid.ofRows
private theorem box17503_5_gram206_left_eq : splitChild? row17503Orientation.signs box17503_5_gram206_run0 0 0 1 8 (184433201313025) false = box17503_5_gram206_left := by decide +kernel

private def box17503_5_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram206_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram206_right : Option (Grid 11) := box17503_5_gram206_rightRows.map Grid.ofRows
private theorem box17503_5_gram206_right_eq : splitChild? row17503Orientation.signs box17503_5_gram206_run0 0 0 1 8 (184433201313025) true = box17503_5_gram206_right := by decide +kernel

private def box17503_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram206_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram207_run0 : Option (Grid 11) := box17503_5_gram207_run0Rows.map Grid.ofRows
private theorem box17503_5_gram207_run0_eq : (box17503_5_gram206_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031)) = box17503_5_gram207_run0 := by decide +kernel

private def box17503_5_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram207_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1))).map Grid.toRows)
private def box17503_5_gram207_run8 : Option (Grid 11) := box17503_5_gram207_run8Rows.map Grid.ofRows
private theorem box17503_5_gram207_run8_eq : (box17503_5_gram207_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1)) = box17503_5_gram207_run8 := by decide +kernel

private theorem box17503_5_gram207_run : box17503_5_gram206_left.bind (run row17503Orientation.signs 13 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031) = box17503_5_gram207_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031 box17503_5_gram207_run0_eq (box17503_5_gram207_run8_eq)

def box17503_5_gram207 : Tree 11 := .close 13 0xa21021a9927697a172a1a251a94121a051a8918484a1a0818031
private theorem box17503_5_gram207_checked : box17503_5_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram206_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram207_run (by decide +kernel)

private def box17503_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram206_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031))).map Grid.toRows)
private def box17503_5_gram208_run0 : Option (Grid 11) := box17503_5_gram208_run0Rows.map Grid.ofRows
private theorem box17503_5_gram208_run0_eq : (box17503_5_gram206_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031)) = box17503_5_gram208_run0 := by decide +kernel

private def box17503_5_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram208_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a051a8a251a941a041403121a0))).map Grid.toRows)
private def box17503_5_gram208_run8 : Option (Grid 11) := box17503_5_gram208_run8Rows.map Grid.ofRows
private theorem box17503_5_gram208_run8_eq : (box17503_5_gram208_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a051a8a251a941a041403121a0)) = box17503_5_gram208_run8 := by decide +kernel

private def box17503_5_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram208_run8.bind (run row17503Orientation.signs 4 0x21a7729697a192a1))).map Grid.toRows)
private def box17503_5_gram208_run16 : Option (Grid 11) := box17503_5_gram208_run16Rows.map Grid.ofRows
private theorem box17503_5_gram208_run16_eq : (box17503_5_gram208_run8.bind (run row17503Orientation.signs 4 0x21a7729697a192a1)) = box17503_5_gram208_run16 := by decide +kernel

private theorem box17503_5_gram208_run : box17503_5_gram206_right.bind (run row17503Orientation.signs 20 0x21a7729697a192a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031) = box17503_5_gram208_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a7729697a192a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031 box17503_5_gram208_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7729697a192a1a25121a051a8a251a941a041403121a0 box17503_5_gram208_run8_eq (box17503_5_gram208_run16_eq))

def box17503_5_gram208 : Tree 11 := .close 20 0x21a7729697a192a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031
private theorem box17503_5_gram208_checked : box17503_5_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram206_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram208_run (by decide +kernel)

def box17503_5_gram206 : Tree 11 := .split 6 0x512050a8a0414031438184a1 1 8 (184433201313025) box17503_5_gram207 box17503_5_gram208
private theorem box17503_5_gram206_checked : box17503_5_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram202_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram206_run box17503_5_gram206_left_eq box17503_5_gram206_right_eq box17503_5_gram207_checked box17503_5_gram208_checked

def box17503_5_gram202 : Tree 11 := .split 1 0xa081 8 10 (-132957403678016) box17503_5_gram203 box17503_5_gram206
private theorem box17503_5_gram202_checked : box17503_5_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram194_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram202_run box17503_5_gram202_left_eq box17503_5_gram202_right_eq box17503_5_gram203_checked box17503_5_gram206_checked

def box17503_5_gram194 : Tree 11 := .split 3 0xa08184318031 1 10 (56349978900044) box17503_5_gram195 box17503_5_gram202
private theorem box17503_5_gram194_checked : box17503_5_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram188_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram194_run box17503_5_gram194_left_eq box17503_5_gram194_right_eq box17503_5_gram195_checked box17503_5_gram202_checked

def box17503_5_gram188 : Tree 11 := .split 2 0x75a8a285 1 8 (172069478299726) box17503_5_gram189 box17503_5_gram194
private theorem box17503_5_gram188_checked : box17503_5_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram187_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram188_run box17503_5_gram188_left_eq box17503_5_gram188_right_eq box17503_5_gram189_checked box17503_5_gram194_checked

private theorem box17503_5_gram209_run : box17503_5_gram187_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram187_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram187_right

private def box17503_5_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram187_right 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram209_left : Option (Grid 11) := box17503_5_gram209_leftRows.map Grid.ofRows
private theorem box17503_5_gram209_left_eq : splitChild? row17503Orientation.signs box17503_5_gram187_right 0 0 1 8 (172069478299726) false = box17503_5_gram209_left := by decide +kernel

private def box17503_5_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram187_right 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram209_right : Option (Grid 11) := box17503_5_gram209_rightRows.map Grid.ofRows
private theorem box17503_5_gram209_right_eq : splitChild? row17503Orientation.signs box17503_5_gram187_right 0 0 1 8 (172069478299726) true = box17503_5_gram209_right := by decide +kernel

private def box17503_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram209_left.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a851a85187a08791835183708387a19381a08175a853a887a3a08384a1a3818031))).map Grid.toRows)
private def box17503_5_gram210_run0 : Option (Grid 11) := box17503_5_gram210_run0Rows.map Grid.ofRows
private theorem box17503_5_gram210_run0_eq : (box17503_5_gram209_left.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a851a85187a08791835183708387a19381a08175a853a887a3a08384a1a3818031)) = box17503_5_gram210_run0 := by decide +kernel

private def box17503_5_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram210_run0.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a851a85187a08791835183708387a19381))).map Grid.toRows)
private def box17503_5_gram210_run8 : Option (Grid 11) := box17503_5_gram210_run8Rows.map Grid.ofRows
private theorem box17503_5_gram210_run8_eq : (box17503_5_gram210_run0.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a851a85187a08791835183708387a19381)) = box17503_5_gram210_run8 := by decide +kernel

private def box17503_5_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram210_run8.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a8))).map Grid.toRows)
private def box17503_5_gram210_run16 : Option (Grid 11) := box17503_5_gram210_run16Rows.map Grid.ofRows
private theorem box17503_5_gram210_run16_eq : (box17503_5_gram210_run8.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a8)) = box17503_5_gram210_run16 := by decide +kernel

private def box17503_5_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram210_run16.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a1))).map Grid.toRows)
private def box17503_5_gram210_run24 : Option (Grid 11) := box17503_5_gram210_run24Rows.map Grid.ofRows
private theorem box17503_5_gram210_run24_eq : (box17503_5_gram210_run16.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a1)) = box17503_5_gram210_run24 := by decide +kernel

private def box17503_5_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram210_run24.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251))).map Grid.toRows)
private def box17503_5_gram210_run32 : Option (Grid 11) := box17503_5_gram210_run32Rows.map Grid.ofRows
private theorem box17503_5_gram210_run32_eq : (box17503_5_gram210_run24.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a292a142a19781a2517251)) = box17503_5_gram210_run32 := by decide +kernel

private def box17503_5_gram210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram210_run32.bind (run row17503Orientation.signs 4 0x924121a021a94298))).map Grid.toRows)
private def box17503_5_gram210_run40 : Option (Grid 11) := box17503_5_gram210_run40Rows.map Grid.ofRows
private theorem box17503_5_gram210_run40_eq : (box17503_5_gram210_run32.bind (run row17503Orientation.signs 4 0x924121a021a94298)) = box17503_5_gram210_run40 := by decide +kernel

private theorem box17503_5_gram210_run : box17503_5_gram209_left.bind (run row17503Orientation.signs 44 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a851a85187a08791835183708387a19381a08175a853a887a3a08384a1a3818031) = box17503_5_gram210_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a851a85187a08791835183708387a19381a08175a853a887a3a08384a1a3818031 box17503_5_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a851a85187a08791835183708387a19381 box17503_5_gram210_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a8 box17503_5_gram210_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a1 box17503_5_gram210_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x924121a021a942989276a28591a292a142a19781a2517251 box17503_5_gram210_run32_eq (box17503_5_gram210_run40_eq)))))

def box17503_5_gram210 : Tree 11 := .close 44 0x924121a021a942989276a28591a292a142a19781a2517251425182a021a051879276a974918375a174a154a1978174819381a251725175a851a85187a08791835183708387a19381a08175a853a887a3a08384a1a3818031
private theorem box17503_5_gram210_checked : box17503_5_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram209_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram210_run (by decide +kernel)

private def box17503_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram209_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_5_gram211_run0 : Option (Grid 11) := box17503_5_gram211_run0Rows.map Grid.ofRows
private theorem box17503_5_gram211_run0_eq : (box17503_5_gram209_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_5_gram211_run0 := by decide +kernel

private theorem box17503_5_gram211_run : box17503_5_gram209_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_5_gram211_run0 :=
  box17503_5_gram211_run0_eq

private def box17503_5_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram211_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram211_left : Option (Grid 11) := box17503_5_gram211_leftRows.map Grid.ofRows
private theorem box17503_5_gram211_left_eq : splitChild? row17503Orientation.signs box17503_5_gram211_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram211_left := by decide +kernel

private def box17503_5_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram211_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram211_right : Option (Grid 11) := box17503_5_gram211_rightRows.map Grid.ofRows
private theorem box17503_5_gram211_right_eq : splitChild? row17503Orientation.signs box17503_5_gram211_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram211_right := by decide +kernel

private def box17503_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram211_left.bind (run row17503Orientation.signs 6 0x40315183438153a884a1a381))).map Grid.toRows)
private def box17503_5_gram212_run0 : Option (Grid 11) := box17503_5_gram212_run0Rows.map Grid.ofRows
private theorem box17503_5_gram212_run0_eq : (box17503_5_gram211_left.bind (run row17503Orientation.signs 6 0x40315183438153a884a1a381)) = box17503_5_gram212_run0 := by decide +kernel

private theorem box17503_5_gram212_run : box17503_5_gram211_left.bind (run row17503Orientation.signs 6 0x40315183438153a884a1a381) = box17503_5_gram212_run0 :=
  box17503_5_gram212_run0_eq

private def box17503_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram212_run0 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram212_left : Option (Grid 11) := box17503_5_gram212_leftRows.map Grid.ofRows
private theorem box17503_5_gram212_left_eq : splitChild? row17503Orientation.signs box17503_5_gram212_run0 0 0 1 10 (56349978900044) false = box17503_5_gram212_left := by decide +kernel

private def box17503_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram212_run0 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram212_right : Option (Grid 11) := box17503_5_gram212_rightRows.map Grid.ofRows
private theorem box17503_5_gram212_right_eq : splitChild? row17503Orientation.signs box17503_5_gram212_run0 0 0 1 10 (56349978900044) true = box17503_5_gram212_right := by decide +kernel

private def box17503_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram212_left.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a042989276a98597a4954374a17451a251725182a021a05187a08782a5938487a175a154a1a25151a887a384a1a381a081a041))).map Grid.toRows)
private def box17503_5_gram213_run0 : Option (Grid 11) := box17503_5_gram213_run0Rows.map Grid.ofRows
private theorem box17503_5_gram213_run0_eq : (box17503_5_gram212_left.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a042989276a98597a4954374a17451a251725182a021a05187a08782a5938487a175a154a1a25151a887a384a1a381a081a041)) = box17503_5_gram213_run0 := by decide +kernel

private def box17503_5_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram213_run0.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a042989276a98597a4954374a17451a251725182a021a05187a08782a5938487a175a1))).map Grid.toRows)
private def box17503_5_gram213_run8 : Option (Grid 11) := box17503_5_gram213_run8Rows.map Grid.ofRows
private theorem box17503_5_gram213_run8_eq : (box17503_5_gram213_run0.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a042989276a98597a4954374a17451a251725182a021a05187a08782a5938487a175a1)) = box17503_5_gram213_run8 := by decide +kernel

private def box17503_5_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram213_run8.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a042989276a98597a4954374a17451a2517251))).map Grid.toRows)
private def box17503_5_gram213_run16 : Option (Grid 11) := box17503_5_gram213_run16Rows.map Grid.ofRows
private theorem box17503_5_gram213_run16_eq : (box17503_5_gram213_run8.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a042989276a98597a4954374a17451a2517251)) = box17503_5_gram213_run16 := by decide +kernel

private def box17503_5_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram213_run16.bind (run row17503Orientation.signs 7 0xa192a94242a1a251425121a04298))).map Grid.toRows)
private def box17503_5_gram213_run24 : Option (Grid 11) := box17503_5_gram213_run24Rows.map Grid.ofRows
private theorem box17503_5_gram213_run24_eq : (box17503_5_gram213_run16.bind (run row17503Orientation.signs 7 0xa192a94242a1a251425121a04298)) = box17503_5_gram213_run24 := by decide +kernel

private theorem box17503_5_gram213_run : box17503_5_gram212_left.bind (run row17503Orientation.signs 31 0xa192a94242a1a251425121a042989276a98597a4954374a17451a251725182a021a05187a08782a5938487a175a154a1a25151a887a384a1a381a081a041) = box17503_5_gram213_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa192a94242a1a251425121a042989276a98597a4954374a17451a251725182a021a05187a08782a5938487a175a154a1a25151a887a384a1a381a081a041 box17503_5_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa192a94242a1a251425121a042989276a98597a4954374a17451a251725182a021a05187a08782a5938487a175a1 box17503_5_gram213_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa192a94242a1a251425121a042989276a98597a4954374a17451a2517251 box17503_5_gram213_run16_eq (box17503_5_gram213_run24_eq)))

def box17503_5_gram213 : Tree 11 := .close 31 0xa192a94242a1a251425121a042989276a98597a4954374a17451a251725182a021a05187a08782a5938487a175a154a1a25151a887a384a1a381a081a041
private theorem box17503_5_gram213_checked : box17503_5_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram212_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram213_run (by decide +kernel)

private def box17503_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram212_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram214_run0 : Option (Grid 11) := box17503_5_gram214_run0Rows.map Grid.ofRows
private theorem box17503_5_gram214_run0_eq : (box17503_5_gram212_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram214_run0 := by decide +kernel

private theorem box17503_5_gram214_run : box17503_5_gram212_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram214_run0 :=
  box17503_5_gram214_run0_eq

private def box17503_5_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram214_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram214_left : Option (Grid 11) := box17503_5_gram214_leftRows.map Grid.ofRows
private theorem box17503_5_gram214_left_eq : splitChild? row17503Orientation.signs box17503_5_gram214_run0 0 0 1 8 (184433201313025) false = box17503_5_gram214_left := by decide +kernel

private def box17503_5_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram214_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram214_right : Option (Grid 11) := box17503_5_gram214_rightRows.map Grid.ofRows
private theorem box17503_5_gram214_right_eq : splitChild? row17503Orientation.signs box17503_5_gram214_run0 0 0 1 8 (184433201313025) true = box17503_5_gram214_right := by decide +kernel

private def box17503_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram214_left.bind (run row17503Orientation.signs 8 0x21a921a7a2877296927682a597a187a192a172a1a981a251215051a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram215_run0 : Option (Grid 11) := box17503_5_gram215_run0Rows.map Grid.ofRows
private theorem box17503_5_gram215_run0_eq : (box17503_5_gram214_left.bind (run row17503Orientation.signs 8 0x21a921a7a2877296927682a597a187a192a172a1a981a251215051a850a8918487a384a1a381a0818031)) = box17503_5_gram215_run0 := by decide +kernel

private def box17503_5_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram215_run0.bind (run row17503Orientation.signs 8 0x21a921a7a2877296927682a597a187a192a172a1a981a2512150))).map Grid.toRows)
private def box17503_5_gram215_run8 : Option (Grid 11) := box17503_5_gram215_run8Rows.map Grid.ofRows
private theorem box17503_5_gram215_run8_eq : (box17503_5_gram215_run0.bind (run row17503Orientation.signs 8 0x21a921a7a2877296927682a597a187a192a172a1a981a2512150)) = box17503_5_gram215_run8 := by decide +kernel

private def box17503_5_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram215_run8.bind (run row17503Orientation.signs 5 0x21a921a7a28772969276))).map Grid.toRows)
private def box17503_5_gram215_run16 : Option (Grid 11) := box17503_5_gram215_run16Rows.map Grid.ofRows
private theorem box17503_5_gram215_run16_eq : (box17503_5_gram215_run8.bind (run row17503Orientation.signs 5 0x21a921a7a28772969276)) = box17503_5_gram215_run16 := by decide +kernel

private theorem box17503_5_gram215_run : box17503_5_gram214_left.bind (run row17503Orientation.signs 21 0x21a921a7a2877296927682a597a187a192a172a1a981a251215051a850a8918487a384a1a381a0818031) = box17503_5_gram215_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a921a7a2877296927682a597a187a192a172a1a981a251215051a850a8918487a384a1a381a0818031 box17503_5_gram215_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a7a2877296927682a597a187a192a172a1a981a2512150 box17503_5_gram215_run8_eq (box17503_5_gram215_run16_eq))

def box17503_5_gram215 : Tree 11 := .close 21 0x21a921a7a2877296927682a597a187a192a172a1a981a251215051a850a8918487a384a1a381a0818031
private theorem box17503_5_gram215_checked : box17503_5_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram214_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram215_run (by decide +kernel)

private def box17503_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram214_right.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a1a2517251a98051a89384908475a1438190412150512051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_5_gram216_run0 : Option (Grid 11) := box17503_5_gram216_run0Rows.map Grid.ofRows
private theorem box17503_5_gram216_run0_eq : (box17503_5_gram214_right.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a1a2517251a98051a89384908475a1438190412150512051a850a8918484a140a1a0818031)) = box17503_5_gram216_run0 := by decide +kernel

private def box17503_5_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram216_run0.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a1a2517251a98051a89384908475a1438190412150))).map Grid.toRows)
private def box17503_5_gram216_run8 : Option (Grid 11) := box17503_5_gram216_run8Rows.map Grid.ofRows
private theorem box17503_5_gram216_run8_eq : (box17503_5_gram216_run0.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a1a2517251a98051a89384908475a1438190412150)) = box17503_5_gram216_run8 := by decide +kernel

private def box17503_5_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram216_run8.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a1a2517251))).map Grid.toRows)
private def box17503_5_gram216_run16 : Option (Grid 11) := box17503_5_gram216_run16Rows.map Grid.ofRows
private theorem box17503_5_gram216_run16_eq : (box17503_5_gram216_run8.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a1a2517251)) = box17503_5_gram216_run16 := by decide +kernel

private def box17503_5_gram216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram216_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_5_gram216_run24 : Option (Grid 11) := box17503_5_gram216_run24Rows.map Grid.ofRows
private theorem box17503_5_gram216_run24_eq : (box17503_5_gram216_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_5_gram216_run24 := by decide +kernel

private theorem box17503_5_gram216_run : box17503_5_gram214_right.bind (run row17503Orientation.signs 25 0x512021a99276a985954397a154a1a2517251a98051a89384908475a1438190412150512051a850a8918484a140a1a0818031) = box17503_5_gram216_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a99276a985954397a154a1a2517251a98051a89384908475a1438190412150512051a850a8918484a140a1a0818031 box17503_5_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a99276a985954397a154a1a2517251a98051a89384908475a1438190412150 box17503_5_gram216_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a99276a985954397a154a1a2517251 box17503_5_gram216_run16_eq (box17503_5_gram216_run24_eq)))

def box17503_5_gram216 : Tree 11 := .close 25 0x512021a99276a985954397a154a1a2517251a98051a89384908475a1438190412150512051a850a8918484a140a1a0818031
private theorem box17503_5_gram216_checked : box17503_5_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram214_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram216_run (by decide +kernel)

def box17503_5_gram214 : Tree 11 := .split 1 0xa041 1 8 (184433201313025) box17503_5_gram215 box17503_5_gram216
private theorem box17503_5_gram214_checked : box17503_5_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram212_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram214_run box17503_5_gram214_left_eq box17503_5_gram214_right_eq box17503_5_gram215_checked box17503_5_gram216_checked

def box17503_5_gram212 : Tree 11 := .split 6 0x40315183438153a884a1a381 1 10 (56349978900044) box17503_5_gram213 box17503_5_gram214
private theorem box17503_5_gram212_checked : box17503_5_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram211_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram212_run box17503_5_gram212_left_eq box17503_5_gram212_right_eq box17503_5_gram213_checked box17503_5_gram214_checked

private def box17503_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram211_right.bind (run row17503Orientation.signs 8 0xa2515187a08787a1745187a575a154a1403151a85183438153a8a08384a1a381))).map Grid.toRows)
private def box17503_5_gram217_run0 : Option (Grid 11) := box17503_5_gram217_run0Rows.map Grid.ofRows
private theorem box17503_5_gram217_run0_eq : (box17503_5_gram211_right.bind (run row17503Orientation.signs 8 0xa2515187a08787a1745187a575a154a1403151a85183438153a8a08384a1a381)) = box17503_5_gram217_run0 := by decide +kernel

private def box17503_5_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram217_run0.bind (run row17503Orientation.signs 8 0xa2515187a08787a1745187a575a154a1))).map Grid.toRows)
private def box17503_5_gram217_run8 : Option (Grid 11) := box17503_5_gram217_run8Rows.map Grid.ofRows
private theorem box17503_5_gram217_run8_eq : (box17503_5_gram217_run0.bind (run row17503Orientation.signs 8 0xa2515187a08787a1745187a575a154a1)) = box17503_5_gram217_run8 := by decide +kernel

private theorem box17503_5_gram217_run : box17503_5_gram211_right.bind (run row17503Orientation.signs 16 0xa2515187a08787a1745187a575a154a1403151a85183438153a8a08384a1a381) = box17503_5_gram217_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa2515187a08787a1745187a575a154a1403151a85183438153a8a08384a1a381 box17503_5_gram217_run0_eq (box17503_5_gram217_run8_eq)

private def box17503_5_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram217_run8 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram217_left : Option (Grid 11) := box17503_5_gram217_leftRows.map Grid.ofRows
private theorem box17503_5_gram217_left_eq : splitChild? row17503Orientation.signs box17503_5_gram217_run8 0 0 1 10 (56349978900044) false = box17503_5_gram217_left := by decide +kernel

private def box17503_5_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram217_run8 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram217_right : Option (Grid 11) := box17503_5_gram217_rightRows.map Grid.ofRows
private theorem box17503_5_gram217_right_eq : splitChild? row17503Orientation.signs box17503_5_gram217_run8 0 0 1 10 (56349978900044) true = box17503_5_gram217_right := by decide +kernel

private def box17503_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram217_left.bind (run row17503Orientation.signs 8 0x21a992769785a9749543976275a154a192a14381a251725121a05187a087927697a4a9849384918487a175a184a174a1a081a2517251a04121a0))).map Grid.toRows)
private def box17503_5_gram218_run0 : Option (Grid 11) := box17503_5_gram218_run0Rows.map Grid.ofRows
private theorem box17503_5_gram218_run0_eq : (box17503_5_gram217_left.bind (run row17503Orientation.signs 8 0x21a992769785a9749543976275a154a192a14381a251725121a05187a087927697a4a9849384918487a175a184a174a1a081a2517251a04121a0)) = box17503_5_gram218_run0 := by decide +kernel

private def box17503_5_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram218_run0.bind (run row17503Orientation.signs 8 0x21a992769785a9749543976275a154a192a14381a251725121a05187a087927697a4a9849384918487a1))).map Grid.toRows)
private def box17503_5_gram218_run8 : Option (Grid 11) := box17503_5_gram218_run8Rows.map Grid.ofRows
private theorem box17503_5_gram218_run8_eq : (box17503_5_gram218_run0.bind (run row17503Orientation.signs 8 0x21a992769785a9749543976275a154a192a14381a251725121a05187a087927697a4a9849384918487a1)) = box17503_5_gram218_run8 := by decide +kernel

private def box17503_5_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram218_run8.bind (run row17503Orientation.signs 8 0x21a992769785a9749543976275a154a192a14381a251725121a0))).map Grid.toRows)
private def box17503_5_gram218_run16 : Option (Grid 11) := box17503_5_gram218_run16Rows.map Grid.ofRows
private theorem box17503_5_gram218_run16_eq : (box17503_5_gram218_run8.bind (run row17503Orientation.signs 8 0x21a992769785a9749543976275a154a192a14381a251725121a0)) = box17503_5_gram218_run16 := by decide +kernel

private def box17503_5_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram218_run16.bind (run row17503Orientation.signs 5 0x21a992769785a9749543))).map Grid.toRows)
private def box17503_5_gram218_run24 : Option (Grid 11) := box17503_5_gram218_run24Rows.map Grid.ofRows
private theorem box17503_5_gram218_run24_eq : (box17503_5_gram218_run16.bind (run row17503Orientation.signs 5 0x21a992769785a9749543)) = box17503_5_gram218_run24 := by decide +kernel

private theorem box17503_5_gram218_run : box17503_5_gram217_left.bind (run row17503Orientation.signs 29 0x21a992769785a9749543976275a154a192a14381a251725121a05187a087927697a4a9849384918487a175a184a174a1a081a2517251a04121a0) = box17503_5_gram218_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a992769785a9749543976275a154a192a14381a251725121a05187a087927697a4a9849384918487a175a184a174a1a081a2517251a04121a0 box17503_5_gram218_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a992769785a9749543976275a154a192a14381a251725121a05187a087927697a4a9849384918487a1 box17503_5_gram218_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a992769785a9749543976275a154a192a14381a251725121a0 box17503_5_gram218_run16_eq (box17503_5_gram218_run24_eq)))

def box17503_5_gram218 : Tree 11 := .close 29 0x21a992769785a9749543976275a154a192a14381a251725121a05187a087927697a4a9849384918487a175a184a174a1a081a2517251a04121a0
private theorem box17503_5_gram218_checked : box17503_5_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram217_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram218_run (by decide +kernel)

private def box17503_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram217_right.bind (run row17503Orientation.signs 8 0x439292a142a19381a94121a0321021a942989276a28591a27251425182a021a09276a97475a1a251725121a051a897a474a1a081))).map Grid.toRows)
private def box17503_5_gram219_run0 : Option (Grid 11) := box17503_5_gram219_run0Rows.map Grid.ofRows
private theorem box17503_5_gram219_run0_eq : (box17503_5_gram217_right.bind (run row17503Orientation.signs 8 0x439292a142a19381a94121a0321021a942989276a28591a27251425182a021a09276a97475a1a251725121a051a897a474a1a081)) = box17503_5_gram219_run0 := by decide +kernel

private def box17503_5_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram219_run0.bind (run row17503Orientation.signs 8 0x439292a142a19381a94121a0321021a942989276a28591a27251425182a021a09276a974))).map Grid.toRows)
private def box17503_5_gram219_run8 : Option (Grid 11) := box17503_5_gram219_run8Rows.map Grid.ofRows
private theorem box17503_5_gram219_run8_eq : (box17503_5_gram219_run0.bind (run row17503Orientation.signs 8 0x439292a142a19381a94121a0321021a942989276a28591a27251425182a021a09276a974)) = box17503_5_gram219_run8 := by decide +kernel

private def box17503_5_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram219_run8.bind (run row17503Orientation.signs 8 0x439292a142a19381a94121a0321021a942989276))).map Grid.toRows)
private def box17503_5_gram219_run16 : Option (Grid 11) := box17503_5_gram219_run16Rows.map Grid.ofRows
private theorem box17503_5_gram219_run16_eq : (box17503_5_gram219_run8.bind (run row17503Orientation.signs 8 0x439292a142a19381a94121a0321021a942989276)) = box17503_5_gram219_run16 := by decide +kernel

private def box17503_5_gram219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram219_run16.bind (run row17503Orientation.signs 2 0x439292a1))).map Grid.toRows)
private def box17503_5_gram219_run24 : Option (Grid 11) := box17503_5_gram219_run24Rows.map Grid.ofRows
private theorem box17503_5_gram219_run24_eq : (box17503_5_gram219_run16.bind (run row17503Orientation.signs 2 0x439292a1)) = box17503_5_gram219_run24 := by decide +kernel

private theorem box17503_5_gram219_run : box17503_5_gram217_right.bind (run row17503Orientation.signs 26 0x439292a142a19381a94121a0321021a942989276a28591a27251425182a021a09276a97475a1a251725121a051a897a474a1a081) = box17503_5_gram219_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x439292a142a19381a94121a0321021a942989276a28591a27251425182a021a09276a97475a1a251725121a051a897a474a1a081 box17503_5_gram219_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x439292a142a19381a94121a0321021a942989276a28591a27251425182a021a09276a974 box17503_5_gram219_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x439292a142a19381a94121a0321021a942989276 box17503_5_gram219_run16_eq (box17503_5_gram219_run24_eq)))

def box17503_5_gram219 : Tree 11 := .close 26 0x439292a142a19381a94121a0321021a942989276a28591a27251425182a021a09276a97475a1a251725121a051a897a474a1a081
private theorem box17503_5_gram219_checked : box17503_5_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram217_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram219_run (by decide +kernel)

def box17503_5_gram217 : Tree 11 := .split 16 0xa2515187a08787a1745187a575a154a1403151a85183438153a8a08384a1a381 1 10 (56349978900044) box17503_5_gram218 box17503_5_gram219
private theorem box17503_5_gram217_checked : box17503_5_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram211_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram217_run box17503_5_gram217_left_eq box17503_5_gram217_right_eq box17503_5_gram218_checked box17503_5_gram219_checked

def box17503_5_gram211 : Tree 11 := .split 3 0xa08184318031 8 10 (-107421595418692) box17503_5_gram212 box17503_5_gram217
private theorem box17503_5_gram211_checked : box17503_5_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram209_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram211_run box17503_5_gram211_left_eq box17503_5_gram211_right_eq box17503_5_gram212_checked box17503_5_gram217_checked

def box17503_5_gram209 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram210 box17503_5_gram211
private theorem box17503_5_gram209_checked : box17503_5_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram187_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram209_run box17503_5_gram209_left_eq box17503_5_gram209_right_eq box17503_5_gram210_checked box17503_5_gram211_checked

def box17503_5_gram187 : Tree 11 := .split 0 0x0 8 10 (-120189499548354) box17503_5_gram188 box17503_5_gram209
theorem box17503_5_gram187_checked : box17503_5_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram186_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram187_run box17503_5_gram187_left_eq box17503_5_gram187_right_eq box17503_5_gram188_checked box17503_5_gram209_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
