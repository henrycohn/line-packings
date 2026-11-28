module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram252_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75))).map Grid.toRows)
private def box30328_9_gram314_run0 : Option (Grid 12) := box30328_9_gram314_run0Rows.map Grid.ofRows
private theorem box30328_9_gram314_run0_eq : (box30328_9_gram252_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75)) = box30328_9_gram314_run0 := by decide +kernel

private theorem box30328_9_gram314_run : box30328_9_gram252_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75) = box30328_9_gram314_run0 :=
  box30328_9_gram314_run0_eq

private def box30328_9_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram314_run0 0 0 0 5 (158837298165003) false).map Grid.toRows)
private def box30328_9_gram314_left : Option (Grid 12) := box30328_9_gram314_leftRows.map Grid.ofRows
private theorem box30328_9_gram314_left_eq : splitChild? row30328Orientation.signs box30328_9_gram314_run0 0 0 0 5 (158837298165003) false = box30328_9_gram314_left := by decide +kernel

private def box30328_9_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram314_run0 0 0 0 5 (158837298165003) true).map Grid.toRows)
private def box30328_9_gram314_right : Option (Grid 12) := box30328_9_gram314_rightRows.map Grid.ofRows
private theorem box30328_9_gram314_right_eq : splitChild? row30328Orientation.signs box30328_9_gram314_run0 0 0 0 5 (158837298165003) true = box30328_9_gram314_right := by decide +kernel

private theorem box30328_9_gram315_run : box30328_9_gram314_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram314_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram314_left

private def box30328_9_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram314_left 0 0 0 7 (158837298165003) false).map Grid.toRows)
private def box30328_9_gram315_left : Option (Grid 12) := box30328_9_gram315_leftRows.map Grid.ofRows
private theorem box30328_9_gram315_left_eq : splitChild? row30328Orientation.signs box30328_9_gram314_left 0 0 0 7 (158837298165003) false = box30328_9_gram315_left := by decide +kernel

private def box30328_9_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram314_left 0 0 0 7 (158837298165003) true).map Grid.toRows)
private def box30328_9_gram315_right : Option (Grid 12) := box30328_9_gram315_rightRows.map Grid.ofRows
private theorem box30328_9_gram315_right_eq : splitChild? row30328Orientation.signs box30328_9_gram314_left 0 0 0 7 (158837298165003) true = box30328_9_gram315_right := by decide +kernel

private theorem box30328_9_gram316_run : box30328_9_gram315_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram315_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram315_left

private def box30328_9_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram315_left 0 0 5 7 (-75305738152450) false).map Grid.toRows)
private def box30328_9_gram316_left : Option (Grid 12) := box30328_9_gram316_leftRows.map Grid.ofRows
private theorem box30328_9_gram316_left_eq : splitChild? row30328Orientation.signs box30328_9_gram315_left 0 0 5 7 (-75305738152450) false = box30328_9_gram316_left := by decide +kernel

private def box30328_9_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram315_left 0 0 5 7 (-75305738152450) true).map Grid.toRows)
private def box30328_9_gram316_right : Option (Grid 12) := box30328_9_gram316_rightRows.map Grid.ofRows
private theorem box30328_9_gram316_right_eq : splitChild? row30328Orientation.signs box30328_9_gram315_left 0 0 5 7 (-75305738152450) true = box30328_9_gram316_right := by decide +kernel

private def box30328_9_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram316_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_9_gram317_run0 : Option (Grid 12) := box30328_9_gram317_run0Rows.map Grid.ofRows
private theorem box30328_9_gram317_run0_eq : (box30328_9_gram316_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75)) = box30328_9_gram317_run0 := by decide +kernel

private theorem box30328_9_gram317_run : box30328_9_gram316_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75) = box30328_9_gram317_run0 :=
  box30328_9_gram317_run0_eq

private def box30328_9_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram317_run0 0 0 0 5 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram317_left : Option (Grid 12) := box30328_9_gram317_leftRows.map Grid.ofRows
private theorem box30328_9_gram317_left_eq : splitChild? row30328Orientation.signs box30328_9_gram317_run0 0 0 0 5 (135438415910916) false = box30328_9_gram317_left := by decide +kernel

private def box30328_9_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram317_run0 0 0 0 5 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram317_right : Option (Grid 12) := box30328_9_gram317_rightRows.map Grid.ofRows
private theorem box30328_9_gram317_right_eq : splitChild? row30328Orientation.signs box30328_9_gram317_run0 0 0 0 5 (135438415910916) true = box30328_9_gram317_right := by decide +kernel

private def box30328_9_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram317_left.bind (run row30328Orientation.signs 12 0x763063b8b387873080528230321082b63180865081502150))).map Grid.toRows)
private def box30328_9_gram318_run0 : Option (Grid 12) := box30328_9_gram318_run0Rows.map Grid.ofRows
private theorem box30328_9_gram318_run0_eq : (box30328_9_gram317_left.bind (run row30328Orientation.signs 12 0x763063b8b387873080528230321082b63180865081502150)) = box30328_9_gram318_run0 := by decide +kernel

private theorem box30328_9_gram318_run : box30328_9_gram317_left.bind (run row30328Orientation.signs 12 0x763063b8b387873080528230321082b63180865081502150) = box30328_9_gram318_run0 :=
  box30328_9_gram318_run0_eq

def box30328_9_gram318 : Tree 12 := .close 12 0x763063b8b387873080528230321082b63180865081502150
private theorem box30328_9_gram318_checked : box30328_9_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram318_run (by decide +kernel)

private def box30328_9_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram317_right.bind (run row30328Orientation.signs 11 0x763063b8b38787308052821082b66052865081502150))).map Grid.toRows)
private def box30328_9_gram319_run0 : Option (Grid 12) := box30328_9_gram319_run0Rows.map Grid.ofRows
private theorem box30328_9_gram319_run0_eq : (box30328_9_gram317_right.bind (run row30328Orientation.signs 11 0x763063b8b38787308052821082b66052865081502150)) = box30328_9_gram319_run0 := by decide +kernel

private theorem box30328_9_gram319_run : box30328_9_gram317_right.bind (run row30328Orientation.signs 11 0x763063b8b38787308052821082b66052865081502150) = box30328_9_gram319_run0 :=
  box30328_9_gram319_run0_eq

def box30328_9_gram319 : Tree 12 := .close 11 0x763063b8b38787308052821082b66052865081502150
private theorem box30328_9_gram319_checked : box30328_9_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram319_run (by decide +kernel)

def box30328_9_gram317 : Tree 12 := .split 8 0xb2a680736052a6b765b7b3a787b5ba75 0 5 (135438415910916) box30328_9_gram318 box30328_9_gram319
private theorem box30328_9_gram317_checked : box30328_9_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram317_run box30328_9_gram317_left_eq box30328_9_gram317_right_eq box30328_9_gram318_checked box30328_9_gram319_checked

private def box30328_9_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram316_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_9_gram320_run0 : Option (Grid 12) := box30328_9_gram320_run0Rows.map Grid.ofRows
private theorem box30328_9_gram320_run0_eq : (box30328_9_gram316_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_9_gram320_run0 := by decide +kernel

private theorem box30328_9_gram320_run : box30328_9_gram316_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_9_gram320_run0 :=
  box30328_9_gram320_run0_eq

def box30328_9_gram320 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_9_gram320_checked : box30328_9_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram316_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram320_run (by decide +kernel)

def box30328_9_gram316 : Tree 12 := .split 0 0x0 5 7 (-75305738152450) box30328_9_gram317 box30328_9_gram320
private theorem box30328_9_gram316_checked : box30328_9_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram315_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram316_run box30328_9_gram316_left_eq box30328_9_gram316_right_eq box30328_9_gram317_checked box30328_9_gram320_checked

private def box30328_9_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram315_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a37272a6a67232707230))).map Grid.toRows)
private def box30328_9_gram321_run0 : Option (Grid 12) := box30328_9_gram321_run0Rows.map Grid.ofRows
private theorem box30328_9_gram321_run0_eq : (box30328_9_gram315_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a37272a6a67232707230)) = box30328_9_gram321_run0 := by decide +kernel

private theorem box30328_9_gram321_run : box30328_9_gram315_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a37272a6a67232707230) = box30328_9_gram321_run0 :=
  box30328_9_gram321_run0_eq

def box30328_9_gram321 : Tree 12 := .close 11 0xa27332707230a32032a7a073a37272a6a67232707230
private theorem box30328_9_gram321_checked : box30328_9_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram315_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram321_run (by decide +kernel)

def box30328_9_gram315 : Tree 12 := .split 0 0x0 0 7 (158837298165003) box30328_9_gram316 box30328_9_gram321
private theorem box30328_9_gram315_checked : box30328_9_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram315_run box30328_9_gram315_left_eq box30328_9_gram315_right_eq box30328_9_gram316_checked box30328_9_gram321_checked

private def box30328_9_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram314_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_9_gram322_run0 : Option (Grid 12) := box30328_9_gram322_run0Rows.map Grid.ofRows
private theorem box30328_9_gram322_run0_eq : (box30328_9_gram314_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_9_gram322_run0 := by decide +kernel

private theorem box30328_9_gram322_run : box30328_9_gram314_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_9_gram322_run0 :=
  box30328_9_gram322_run0_eq

private def box30328_9_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram322_run0 0 0 0 7 (158837298165003) false).map Grid.toRows)
private def box30328_9_gram322_left : Option (Grid 12) := box30328_9_gram322_leftRows.map Grid.ofRows
private theorem box30328_9_gram322_left_eq : splitChild? row30328Orientation.signs box30328_9_gram322_run0 0 0 0 7 (158837298165003) false = box30328_9_gram322_left := by decide +kernel

private def box30328_9_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram322_run0 0 0 0 7 (158837298165003) true).map Grid.toRows)
private def box30328_9_gram322_right : Option (Grid 12) := box30328_9_gram322_rightRows.map Grid.ofRows
private theorem box30328_9_gram322_right_eq : splitChild? row30328Orientation.signs box30328_9_gram322_run0 0 0 0 7 (158837298165003) true = box30328_9_gram322_right := by decide +kernel

private theorem box30328_9_gram323_run : box30328_9_gram322_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram322_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram322_left

private def box30328_9_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram322_left 0 0 5 7 (-75305738152450) false).map Grid.toRows)
private def box30328_9_gram323_left : Option (Grid 12) := box30328_9_gram323_leftRows.map Grid.ofRows
private theorem box30328_9_gram323_left_eq : splitChild? row30328Orientation.signs box30328_9_gram322_left 0 0 5 7 (-75305738152450) false = box30328_9_gram323_left := by decide +kernel

private def box30328_9_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram322_left 0 0 5 7 (-75305738152450) true).map Grid.toRows)
private def box30328_9_gram323_right : Option (Grid 12) := box30328_9_gram323_rightRows.map Grid.ofRows
private theorem box30328_9_gram323_right_eq : splitChild? row30328Orientation.signs box30328_9_gram322_left 0 0 5 7 (-75305738152450) true = box30328_9_gram323_right := by decide +kernel

private def box30328_9_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram323_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_9_gram324_run0 : Option (Grid 12) := box30328_9_gram324_run0Rows.map Grid.ofRows
private theorem box30328_9_gram324_run0_eq : (box30328_9_gram323_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75)) = box30328_9_gram324_run0 := by decide +kernel

private theorem box30328_9_gram324_run : box30328_9_gram323_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75) = box30328_9_gram324_run0 :=
  box30328_9_gram324_run0_eq

private def box30328_9_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram324_run0 0 0 0 5 (182236180419090) false).map Grid.toRows)
private def box30328_9_gram324_left : Option (Grid 12) := box30328_9_gram324_leftRows.map Grid.ofRows
private theorem box30328_9_gram324_left_eq : splitChild? row30328Orientation.signs box30328_9_gram324_run0 0 0 0 5 (182236180419090) false = box30328_9_gram324_left := by decide +kernel

private def box30328_9_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram324_run0 0 0 0 5 (182236180419090) true).map Grid.toRows)
private def box30328_9_gram324_right : Option (Grid 12) := box30328_9_gram324_rightRows.map Grid.ofRows
private theorem box30328_9_gram324_right_eq : splitChild? row30328Orientation.signs box30328_9_gram324_run0 0 0 0 5 (182236180419090) true = box30328_9_gram324_right := by decide +kernel

private def box30328_9_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram324_left.bind (run row30328Orientation.signs 3 0x8650b0766052))).map Grid.toRows)
private def box30328_9_gram325_run0 : Option (Grid 12) := box30328_9_gram325_run0Rows.map Grid.ofRows
private theorem box30328_9_gram325_run0_eq : (box30328_9_gram324_left.bind (run row30328Orientation.signs 3 0x8650b0766052)) = box30328_9_gram325_run0 := by decide +kernel

private theorem box30328_9_gram325_run : box30328_9_gram324_left.bind (run row30328Orientation.signs 3 0x8650b0766052) = box30328_9_gram325_run0 :=
  box30328_9_gram325_run0_eq

private def box30328_9_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram325_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram325_left : Option (Grid 12) := box30328_9_gram325_leftRows.map Grid.ofRows
private theorem box30328_9_gram325_left_eq : splitChild? row30328Orientation.signs box30328_9_gram325_run0 0 0 0 7 (135438415910916) false = box30328_9_gram325_left := by decide +kernel

private def box30328_9_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram325_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram325_right : Option (Grid 12) := box30328_9_gram325_rightRows.map Grid.ofRows
private theorem box30328_9_gram325_right_eq : splitChild? row30328Orientation.signs box30328_9_gram325_run0 0 0 0 7 (135438415910916) true = box30328_9_gram325_right := by decide +kernel

private def box30328_9_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram325_left.bind (run row30328Orientation.signs 12 0x8260865082508230652060b8b0a782b68073867032708760))).map Grid.toRows)
private def box30328_9_gram326_run0 : Option (Grid 12) := box30328_9_gram326_run0Rows.map Grid.ofRows
private theorem box30328_9_gram326_run0_eq : (box30328_9_gram325_left.bind (run row30328Orientation.signs 12 0x8260865082508230652060b8b0a782b68073867032708760)) = box30328_9_gram326_run0 := by decide +kernel

private theorem box30328_9_gram326_run : box30328_9_gram325_left.bind (run row30328Orientation.signs 12 0x8260865082508230652060b8b0a782b68073867032708760) = box30328_9_gram326_run0 :=
  box30328_9_gram326_run0_eq

def box30328_9_gram326 : Tree 12 := .close 12 0x8260865082508230652060b8b0a782b68073867032708760
private theorem box30328_9_gram326_checked : box30328_9_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram325_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram326_run (by decide +kernel)

private def box30328_9_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram325_right.bind (run row30328Orientation.signs 9 0x807380528760825082b68273807332707230))).map Grid.toRows)
private def box30328_9_gram327_run0 : Option (Grid 12) := box30328_9_gram327_run0Rows.map Grid.ofRows
private theorem box30328_9_gram327_run0_eq : (box30328_9_gram325_right.bind (run row30328Orientation.signs 9 0x807380528760825082b68273807332707230)) = box30328_9_gram327_run0 := by decide +kernel

private theorem box30328_9_gram327_run : box30328_9_gram325_right.bind (run row30328Orientation.signs 9 0x807380528760825082b68273807332707230) = box30328_9_gram327_run0 :=
  box30328_9_gram327_run0_eq

def box30328_9_gram327 : Tree 12 := .close 9 0x807380528760825082b68273807332707230
private theorem box30328_9_gram327_checked : box30328_9_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram325_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram327_run (by decide +kernel)

def box30328_9_gram325 : Tree 12 := .split 3 0x8650b0766052 0 7 (135438415910916) box30328_9_gram326 box30328_9_gram327
private theorem box30328_9_gram325_checked : box30328_9_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram324_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram325_run box30328_9_gram325_left_eq box30328_9_gram325_right_eq box30328_9_gram326_checked box30328_9_gram327_checked

private def box30328_9_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram324_right.bind (run row30328Orientation.signs 30 0x768087608730763063b8b3878052873082b686758052825087308073805282a08230a8b782b686758765807365208765605232a06520a05260526520))).map Grid.toRows)
private def box30328_9_gram328_run0 : Option (Grid 12) := box30328_9_gram328_run0Rows.map Grid.ofRows
private theorem box30328_9_gram328_run0_eq : (box30328_9_gram324_right.bind (run row30328Orientation.signs 30 0x768087608730763063b8b3878052873082b686758052825087308073805282a08230a8b782b686758765807365208765605232a06520a05260526520)) = box30328_9_gram328_run0 := by decide +kernel

private theorem box30328_9_gram328_run : box30328_9_gram324_right.bind (run row30328Orientation.signs 30 0x768087608730763063b8b3878052873082b686758052825087308073805282a08230a8b782b686758765807365208765605232a06520a05260526520) = box30328_9_gram328_run0 :=
  box30328_9_gram328_run0_eq

def box30328_9_gram328 : Tree 12 := .close 30 0x768087608730763063b8b3878052873082b686758052825087308073805282a08230a8b782b686758765807365208765605232a06520a05260526520
private theorem box30328_9_gram328_checked : box30328_9_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram324_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram328_run (by decide +kernel)

def box30328_9_gram324 : Tree 12 := .split 8 0xb2a680736052a6b765b7b3a787b5ba75 0 5 (182236180419090) box30328_9_gram325 box30328_9_gram328
private theorem box30328_9_gram324_checked : box30328_9_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram323_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram324_run box30328_9_gram324_left_eq box30328_9_gram324_right_eq box30328_9_gram325_checked box30328_9_gram328_checked

private def box30328_9_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram323_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_9_gram329_run0 : Option (Grid 12) := box30328_9_gram329_run0Rows.map Grid.ofRows
private theorem box30328_9_gram329_run0_eq : (box30328_9_gram323_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_9_gram329_run0 := by decide +kernel

private theorem box30328_9_gram329_run : box30328_9_gram323_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_9_gram329_run0 :=
  box30328_9_gram329_run0_eq

def box30328_9_gram329 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_9_gram329_checked : box30328_9_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram323_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram329_run (by decide +kernel)

def box30328_9_gram323 : Tree 12 := .split 0 0x0 5 7 (-75305738152450) box30328_9_gram324 box30328_9_gram329
private theorem box30328_9_gram323_checked : box30328_9_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram322_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram323_run box30328_9_gram323_left_eq box30328_9_gram323_right_eq box30328_9_gram324_checked box30328_9_gram329_checked

private def box30328_9_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram322_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230))).map Grid.toRows)
private def box30328_9_gram330_run0 : Option (Grid 12) := box30328_9_gram330_run0Rows.map Grid.ofRows
private theorem box30328_9_gram330_run0_eq : (box30328_9_gram322_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230)) = box30328_9_gram330_run0 := by decide +kernel

private theorem box30328_9_gram330_run : box30328_9_gram322_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230) = box30328_9_gram330_run0 :=
  box30328_9_gram330_run0_eq

def box30328_9_gram330 : Tree 12 := .close 9 0xa073a32032a7a37272a6a073a67232707230
private theorem box30328_9_gram330_checked : box30328_9_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram322_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram330_run (by decide +kernel)

def box30328_9_gram322 : Tree 12 := .split 1 0xa052 0 7 (158837298165003) box30328_9_gram323 box30328_9_gram330
private theorem box30328_9_gram322_checked : box30328_9_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram314_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram322_run box30328_9_gram322_left_eq box30328_9_gram322_right_eq box30328_9_gram323_checked box30328_9_gram330_checked

def box30328_9_gram314 : Tree 12 := .split 4 0x72a6a6b765a7ba75 0 5 (158837298165003) box30328_9_gram315 box30328_9_gram322
theorem box30328_9_gram314_checked : box30328_9_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram314_run box30328_9_gram314_left_eq box30328_9_gram314_right_eq box30328_9_gram315_checked box30328_9_gram322_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
