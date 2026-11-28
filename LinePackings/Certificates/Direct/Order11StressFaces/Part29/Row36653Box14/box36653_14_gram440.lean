module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_14_gram440_run : box36653_14_gram420_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram420_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram420_right

private def box36653_14_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram420_right 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram440_left : Option (Grid 11) := box36653_14_gram440_leftRows.map Grid.ofRows
private theorem box36653_14_gram440_left_eq : splitChild? row36653Orientation.signs box36653_14_gram420_right 0 0 0 8 (77382656350752) false = box36653_14_gram440_left := by decide +kernel

private def box36653_14_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram420_right 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram440_right : Option (Grid 11) := box36653_14_gram440_rightRows.map Grid.ofRows
private theorem box36653_14_gram440_right_eq : splitChild? row36653Orientation.signs box36653_14_gram420_right 0 0 0 8 (77382656350752) true = box36653_14_gram440_right := by decide +kernel

private theorem box36653_14_gram441_run : box36653_14_gram440_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram440_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram440_left

private def box36653_14_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram440_left 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram441_left : Option (Grid 11) := box36653_14_gram441_leftRows.map Grid.ofRows
private theorem box36653_14_gram441_left_eq : splitChild? row36653Orientation.signs box36653_14_gram440_left 0 0 5 8 (-77382656350752) false = box36653_14_gram441_left := by decide +kernel

private def box36653_14_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram440_left 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram441_right : Option (Grid 11) := box36653_14_gram441_rightRows.map Grid.ofRows
private theorem box36653_14_gram441_right_eq : splitChild? row36653Orientation.signs box36653_14_gram440_left 0 0 5 8 (-77382656350752) true = box36653_14_gram441_right := by decide +kernel

private theorem box36653_14_gram442_run : box36653_14_gram441_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram441_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram441_left

private def box36653_14_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram441_left 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram442_left : Option (Grid 11) := box36653_14_gram442_leftRows.map Grid.ofRows
private theorem box36653_14_gram442_left_eq : splitChild? row36653Orientation.signs box36653_14_gram441_left 0 0 0 5 (188337404563329) false = box36653_14_gram442_left := by decide +kernel

private def box36653_14_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram441_left 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram442_right : Option (Grid 11) := box36653_14_gram442_rightRows.map Grid.ofRows
private theorem box36653_14_gram442_right_eq : splitChild? row36653Orientation.signs box36653_14_gram441_left 0 0 0 5 (188337404563329) true = box36653_14_gram442_right := by decide +kernel

private def box36653_14_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram442_left.bind (run row36653Orientation.signs 8 0x6120a0525310a2853180825081502150))).map Grid.toRows)
private def box36653_14_gram443_run0 : Option (Grid 11) := box36653_14_gram443_run0Rows.map Grid.ofRows
private theorem box36653_14_gram443_run0_eq : (box36653_14_gram442_left.bind (run row36653Orientation.signs 8 0x6120a0525310a2853180825081502150)) = box36653_14_gram443_run0 := by decide +kernel

private theorem box36653_14_gram443_run : box36653_14_gram442_left.bind (run row36653Orientation.signs 8 0x6120a0525310a2853180825081502150) = box36653_14_gram443_run0 :=
  box36653_14_gram443_run0_eq

private def box36653_14_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram443_run0 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram443_left : Option (Grid 11) := box36653_14_gram443_leftRows.map Grid.ofRows
private theorem box36653_14_gram443_left_eq : splitChild? row36653Orientation.signs box36653_14_gram443_run0 0 0 0 8 (65054350993799) false = box36653_14_gram443_left := by decide +kernel

private def box36653_14_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram443_run0 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram443_right : Option (Grid 11) := box36653_14_gram443_rightRows.map Grid.ofRows
private theorem box36653_14_gram443_right_eq : splitChild? row36653Orientation.signs box36653_14_gram443_run0 0 0 0 8 (65054350993799) true = box36653_14_gram443_right := by decide +kernel

private def box36653_14_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram443_left.bind (run row36653Orientation.signs 8 0x6032326163216120321060a46184a0833162615264a0a3403210a685a085618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram444_run0 : Option (Grid 11) := box36653_14_gram444_run0Rows.map Grid.ofRows
private theorem box36653_14_gram444_run0_eq : (box36653_14_gram443_left.bind (run row36653Orientation.signs 8 0x6032326163216120321060a46184a0833162615264a0a3403210a685a085618464536582408153804380318082508150)) = box36653_14_gram444_run0 := by decide +kernel

private def box36653_14_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram444_run0.bind (run row36653Orientation.signs 8 0x6032326163216120321060a46184a0833162615264a0a3403210a685a0856184))).map Grid.toRows)
private def box36653_14_gram444_run8 : Option (Grid 11) := box36653_14_gram444_run8Rows.map Grid.ofRows
private theorem box36653_14_gram444_run8_eq : (box36653_14_gram444_run0.bind (run row36653Orientation.signs 8 0x6032326163216120321060a46184a0833162615264a0a3403210a685a0856184)) = box36653_14_gram444_run8 := by decide +kernel

private def box36653_14_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram444_run8.bind (run row36653Orientation.signs 8 0x6032326163216120321060a46184a083))).map Grid.toRows)
private def box36653_14_gram444_run16 : Option (Grid 11) := box36653_14_gram444_run16Rows.map Grid.ofRows
private theorem box36653_14_gram444_run16_eq : (box36653_14_gram444_run8.bind (run row36653Orientation.signs 8 0x6032326163216120321060a46184a083)) = box36653_14_gram444_run16 := by decide +kernel

private theorem box36653_14_gram444_run : box36653_14_gram443_left.bind (run row36653Orientation.signs 24 0x6032326163216120321060a46184a0833162615264a0a3403210a685a085618464536582408153804380318082508150) = box36653_14_gram444_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x6032326163216120321060a46184a0833162615264a0a3403210a685a085618464536582408153804380318082508150 box36653_14_gram444_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6032326163216120321060a46184a0833162615264a0a3403210a685a0856184 box36653_14_gram444_run8_eq (box36653_14_gram444_run16_eq))

def box36653_14_gram444 : Tree 11 := .close 24 0x6032326163216120321060a46184a0833162615264a0a3403210a685a085618464536582408153804380318082508150
private theorem box36653_14_gram444_checked : box36653_14_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram443_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram444_run (by decide +kernel)

private def box36653_14_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram443_right.bind (run row36653Orientation.signs 8 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a05260323261548043803210a685a285618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram445_run0 : Option (Grid 11) := box36653_14_gram445_run0Rows.map Grid.ofRows
private theorem box36653_14_gram445_run0_eq : (box36653_14_gram443_right.bind (run row36653Orientation.signs 8 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a05260323261548043803210a685a285618464536582408153804380318082508150)) = box36653_14_gram445_run0 := by decide +kernel

private def box36653_14_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram445_run0.bind (run row36653Orientation.signs 8 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a05260323261548043803210a685a2856184))).map Grid.toRows)
private def box36653_14_gram445_run8 : Option (Grid 11) := box36653_14_gram445_run8Rows.map Grid.ofRows
private theorem box36653_14_gram445_run8_eq : (box36653_14_gram445_run0.bind (run row36653Orientation.signs 8 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a05260323261548043803210a685a2856184)) = box36653_14_gram445_run8 := by decide +kernel

private def box36653_14_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram445_run8.bind (run row36653Orientation.signs 8 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a052))).map Grid.toRows)
private def box36653_14_gram445_run16 : Option (Grid 11) := box36653_14_gram445_run16Rows.map Grid.ofRows
private theorem box36653_14_gram445_run16_eq : (box36653_14_gram445_run8.bind (run row36653Orientation.signs 8 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a052)) = box36653_14_gram445_run16 := by decide +kernel

private def box36653_14_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram445_run16.bind (run row36653Orientation.signs 8 0x6052605165206120651060a46184a083645360323261))).map Grid.toRows)
private def box36653_14_gram445_run24 : Option (Grid 11) := box36653_14_gram445_run24Rows.map Grid.ofRows
private theorem box36653_14_gram445_run24_eq : (box36653_14_gram445_run16.bind (run row36653Orientation.signs 8 0x6052605165206120651060a46184a083645360323261)) = box36653_14_gram445_run24 := by decide +kernel

private def box36653_14_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram445_run24.bind (run row36653Orientation.signs 3 0x605260516520))).map Grid.toRows)
private def box36653_14_gram445_run32 : Option (Grid 11) := box36653_14_gram445_run32Rows.map Grid.ofRows
private theorem box36653_14_gram445_run32_eq : (box36653_14_gram445_run24.bind (run row36653Orientation.signs 3 0x605260516520)) = box36653_14_gram445_run32 := by decide +kernel

private theorem box36653_14_gram445_run : box36653_14_gram443_right.bind (run row36653Orientation.signs 35 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a05260323261548043803210a685a285618464536582408153804380318082508150) = box36653_14_gram445_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a05260323261548043803210a685a285618464536582408153804380318082508150 box36653_14_gram445_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a05260323261548043803210a685a2856184 box36653_14_gram445_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a052 box36653_14_gram445_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x6052605165206120651060a46184a083645360323261 box36653_14_gram445_run24_eq (box36653_14_gram445_run32_eq))))

def box36653_14_gram445 : Tree 11 := .close 35 0x6052605165206120651060a46184a083645360323261a340612053a8a085a36561846453a05260323261548043803210a685a285618464536582408153804380318082508150
private theorem box36653_14_gram445_checked : box36653_14_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram443_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram445_run (by decide +kernel)

def box36653_14_gram443 : Tree 11 := .split 8 0x6120a0525310a2853180825081502150 0 8 (65054350993799) box36653_14_gram444 box36653_14_gram445
private theorem box36653_14_gram443_checked : box36653_14_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram442_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram443_run box36653_14_gram443_left_eq box36653_14_gram443_right_eq box36653_14_gram444_checked box36653_14_gram445_checked

private def box36653_14_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram442_right.bind (run row36653Orientation.signs 5 0x42515310318081502150))).map Grid.toRows)
private def box36653_14_gram446_run0 : Option (Grid 11) := box36653_14_gram446_run0Rows.map Grid.ofRows
private theorem box36653_14_gram446_run0_eq : (box36653_14_gram442_right.bind (run row36653Orientation.signs 5 0x42515310318081502150)) = box36653_14_gram446_run0 := by decide +kernel

private theorem box36653_14_gram446_run : box36653_14_gram442_right.bind (run row36653Orientation.signs 5 0x42515310318081502150) = box36653_14_gram446_run0 :=
  box36653_14_gram446_run0_eq

private def box36653_14_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram446_run0 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram446_left : Option (Grid 11) := box36653_14_gram446_leftRows.map Grid.ofRows
private theorem box36653_14_gram446_left_eq : splitChild? row36653Orientation.signs box36653_14_gram446_run0 0 0 0 8 (65054350993799) false = box36653_14_gram446_left := by decide +kernel

private def box36653_14_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram446_run0 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram446_right : Option (Grid 11) := box36653_14_gram446_rightRows.map Grid.ofRows
private theorem box36653_14_gram446_right_eq : splitChild? row36653Orientation.signs box36653_14_gram446_run0 0 0 0 8 (65054350993799) true = box36653_14_gram446_right := by decide +kernel

private def box36653_14_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram446_left.bind (run row36653Orientation.signs 3 0x438040818150))).map Grid.toRows)
private def box36653_14_gram447_run0 : Option (Grid 11) := box36653_14_gram447_run0Rows.map Grid.ofRows
private theorem box36653_14_gram447_run0_eq : (box36653_14_gram446_left.bind (run row36653Orientation.signs 3 0x438040818150)) = box36653_14_gram447_run0 := by decide +kernel

private theorem box36653_14_gram447_run : box36653_14_gram446_left.bind (run row36653Orientation.signs 3 0x438040818150) = box36653_14_gram447_run0 :=
  box36653_14_gram447_run0_eq

private def box36653_14_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram447_run0 0 0 5 8 (-89710961707705) false).map Grid.toRows)
private def box36653_14_gram447_left : Option (Grid 11) := box36653_14_gram447_leftRows.map Grid.ofRows
private theorem box36653_14_gram447_left_eq : splitChild? row36653Orientation.signs box36653_14_gram447_run0 0 0 5 8 (-89710961707705) false = box36653_14_gram447_left := by decide +kernel

private def box36653_14_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram447_run0 0 0 5 8 (-89710961707705) true).map Grid.toRows)
private def box36653_14_gram447_right : Option (Grid 11) := box36653_14_gram447_rightRows.map Grid.ofRows
private theorem box36653_14_gram447_right_eq : splitChild? row36653Orientation.signs box36653_14_gram447_run0 0 0 5 8 (-89710961707705) true = box36653_14_gram447_right := by decide +kernel

private def box36653_14_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram447_left.bind (run row36653Orientation.signs 8 0x50626051653161206184608464536582408154805380318082508150))).map Grid.toRows)
private def box36653_14_gram448_run0 : Option (Grid 11) := box36653_14_gram448_run0Rows.map Grid.ofRows
private theorem box36653_14_gram448_run0_eq : (box36653_14_gram447_left.bind (run row36653Orientation.signs 8 0x50626051653161206184608464536582408154805380318082508150)) = box36653_14_gram448_run0 := by decide +kernel

private def box36653_14_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram448_run0.bind (run row36653Orientation.signs 6 0x506260516531612061846084))).map Grid.toRows)
private def box36653_14_gram448_run8 : Option (Grid 11) := box36653_14_gram448_run8Rows.map Grid.ofRows
private theorem box36653_14_gram448_run8_eq : (box36653_14_gram448_run0.bind (run row36653Orientation.signs 6 0x506260516531612061846084)) = box36653_14_gram448_run8 := by decide +kernel

private theorem box36653_14_gram448_run : box36653_14_gram447_left.bind (run row36653Orientation.signs 14 0x50626051653161206184608464536582408154805380318082508150) = box36653_14_gram448_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x50626051653161206184608464536582408154805380318082508150 box36653_14_gram448_run0_eq (box36653_14_gram448_run8_eq)

def box36653_14_gram448 : Tree 11 := .close 14 0x50626051653161206184608464536582408154805380318082508150
private theorem box36653_14_gram448_checked : box36653_14_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram447_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram448_run (by decide +kernel)

private def box36653_14_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram447_right.bind (run row36653Orientation.signs 8 0x316231526132326161203210618460846453658240815380318082508150))).map Grid.toRows)
private def box36653_14_gram449_run0 : Option (Grid 11) := box36653_14_gram449_run0Rows.map Grid.ofRows
private theorem box36653_14_gram449_run0_eq : (box36653_14_gram447_right.bind (run row36653Orientation.signs 8 0x316231526132326161203210618460846453658240815380318082508150)) = box36653_14_gram449_run0 := by decide +kernel

private def box36653_14_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram449_run0.bind (run row36653Orientation.signs 7 0x3162315261323261612032106184))).map Grid.toRows)
private def box36653_14_gram449_run8 : Option (Grid 11) := box36653_14_gram449_run8Rows.map Grid.ofRows
private theorem box36653_14_gram449_run8_eq : (box36653_14_gram449_run0.bind (run row36653Orientation.signs 7 0x3162315261323261612032106184)) = box36653_14_gram449_run8 := by decide +kernel

private theorem box36653_14_gram449_run : box36653_14_gram447_right.bind (run row36653Orientation.signs 15 0x316231526132326161203210618460846453658240815380318082508150) = box36653_14_gram449_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x316231526132326161203210618460846453658240815380318082508150 box36653_14_gram449_run0_eq (box36653_14_gram449_run8_eq)

def box36653_14_gram449 : Tree 11 := .close 15 0x316231526132326161203210618460846453658240815380318082508150
private theorem box36653_14_gram449_checked : box36653_14_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram447_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram449_run (by decide +kernel)

def box36653_14_gram447 : Tree 11 := .split 3 0x438040818150 5 8 (-89710961707705) box36653_14_gram448 box36653_14_gram449
private theorem box36653_14_gram447_checked : box36653_14_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram446_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram447_run box36653_14_gram447_left_eq box36653_14_gram447_right_eq box36653_14_gram448_checked box36653_14_gram449_checked

private def box36653_14_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram446_right.bind (run row36653Orientation.signs 5 0x43806120321031808150))).map Grid.toRows)
private def box36653_14_gram450_run0 : Option (Grid 11) := box36653_14_gram450_run0Rows.map Grid.ofRows
private theorem box36653_14_gram450_run0_eq : (box36653_14_gram446_right.bind (run row36653Orientation.signs 5 0x43806120321031808150)) = box36653_14_gram450_run0 := by decide +kernel

private theorem box36653_14_gram450_run : box36653_14_gram446_right.bind (run row36653Orientation.signs 5 0x43806120321031808150) = box36653_14_gram450_run0 :=
  box36653_14_gram450_run0_eq

private def box36653_14_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram450_run0 0 0 5 8 (-89710961707705) false).map Grid.toRows)
private def box36653_14_gram450_left : Option (Grid 11) := box36653_14_gram450_leftRows.map Grid.ofRows
private theorem box36653_14_gram450_left_eq : splitChild? row36653Orientation.signs box36653_14_gram450_run0 0 0 5 8 (-89710961707705) false = box36653_14_gram450_left := by decide +kernel

private def box36653_14_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram450_run0 0 0 5 8 (-89710961707705) true).map Grid.toRows)
private def box36653_14_gram450_right : Option (Grid 11) := box36653_14_gram450_rightRows.map Grid.ofRows
private theorem box36653_14_gram450_right_eq : splitChild? row36653Orientation.signs box36653_14_gram450_run0 0 0 5 8 (-89710961707705) true = box36653_14_gram450_right := by decide +kernel

private def box36653_14_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram450_left.bind (run row36653Orientation.signs 8 0x42104286218640866184825364a281626152605232616531423143804286a685a2856184645361536582408154805380318082508150))).map Grid.toRows)
private def box36653_14_gram451_run0 : Option (Grid 11) := box36653_14_gram451_run0Rows.map Grid.ofRows
private theorem box36653_14_gram451_run0_eq : (box36653_14_gram450_left.bind (run row36653Orientation.signs 8 0x42104286218640866184825364a281626152605232616531423143804286a685a2856184645361536582408154805380318082508150)) = box36653_14_gram451_run0 := by decide +kernel

private def box36653_14_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram451_run0.bind (run row36653Orientation.signs 8 0x42104286218640866184825364a281626152605232616531423143804286a685a28561846453))).map Grid.toRows)
private def box36653_14_gram451_run8 : Option (Grid 11) := box36653_14_gram451_run8Rows.map Grid.ofRows
private theorem box36653_14_gram451_run8_eq : (box36653_14_gram451_run0.bind (run row36653Orientation.signs 8 0x42104286218640866184825364a281626152605232616531423143804286a685a28561846453)) = box36653_14_gram451_run8 := by decide +kernel

private def box36653_14_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram451_run8.bind (run row36653Orientation.signs 8 0x42104286218640866184825364a28162615260523261))).map Grid.toRows)
private def box36653_14_gram451_run16 : Option (Grid 11) := box36653_14_gram451_run16Rows.map Grid.ofRows
private theorem box36653_14_gram451_run16_eq : (box36653_14_gram451_run8.bind (run row36653Orientation.signs 8 0x42104286218640866184825364a28162615260523261)) = box36653_14_gram451_run16 := by decide +kernel

private def box36653_14_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram451_run16.bind (run row36653Orientation.signs 3 0x421042862186))).map Grid.toRows)
private def box36653_14_gram451_run24 : Option (Grid 11) := box36653_14_gram451_run24Rows.map Grid.ofRows
private theorem box36653_14_gram451_run24_eq : (box36653_14_gram451_run16.bind (run row36653Orientation.signs 3 0x421042862186)) = box36653_14_gram451_run24 := by decide +kernel

private theorem box36653_14_gram451_run : box36653_14_gram450_left.bind (run row36653Orientation.signs 27 0x42104286218640866184825364a281626152605232616531423143804286a685a2856184645361536582408154805380318082508150) = box36653_14_gram451_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x42104286218640866184825364a281626152605232616531423143804286a685a2856184645361536582408154805380318082508150 box36653_14_gram451_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x42104286218640866184825364a281626152605232616531423143804286a685a28561846453 box36653_14_gram451_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x42104286218640866184825364a28162615260523261 box36653_14_gram451_run16_eq (box36653_14_gram451_run24_eq)))

def box36653_14_gram451 : Tree 11 := .close 27 0x42104286218640866184825364a281626152605232616531423143804286a685a2856184645361536582408154805380318082508150
private theorem box36653_14_gram451_checked : box36653_14_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram450_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram451_run (by decide +kernel)

private def box36653_14_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram450_right.bind (run row36653Orientation.signs 8 0x421042862186408681a560a46184645382536582a1626152a0526052824132416531423154804380612043a64286a685a285a085618464536582603240815380318082508150))).map Grid.toRows)
private def box36653_14_gram452_run0 : Option (Grid 11) := box36653_14_gram452_run0Rows.map Grid.ofRows
private theorem box36653_14_gram452_run0_eq : (box36653_14_gram450_right.bind (run row36653Orientation.signs 8 0x421042862186408681a560a46184645382536582a1626152a0526052824132416531423154804380612043a64286a685a285a085618464536582603240815380318082508150)) = box36653_14_gram452_run0 := by decide +kernel

private def box36653_14_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram452_run0.bind (run row36653Orientation.signs 8 0x421042862186408681a560a46184645382536582a1626152a0526052824132416531423154804380612043a64286a685a285a0856184))).map Grid.toRows)
private def box36653_14_gram452_run8 : Option (Grid 11) := box36653_14_gram452_run8Rows.map Grid.ofRows
private theorem box36653_14_gram452_run8_eq : (box36653_14_gram452_run0.bind (run row36653Orientation.signs 8 0x421042862186408681a560a46184645382536582a1626152a0526052824132416531423154804380612043a64286a685a285a0856184)) = box36653_14_gram452_run8 := by decide +kernel

private def box36653_14_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram452_run8.bind (run row36653Orientation.signs 8 0x421042862186408681a560a46184645382536582a1626152a052605282413241653142315480))).map Grid.toRows)
private def box36653_14_gram452_run16 : Option (Grid 11) := box36653_14_gram452_run16Rows.map Grid.ofRows
private theorem box36653_14_gram452_run16_eq : (box36653_14_gram452_run8.bind (run row36653Orientation.signs 8 0x421042862186408681a560a46184645382536582a1626152a052605282413241653142315480)) = box36653_14_gram452_run16 := by decide +kernel

private def box36653_14_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram452_run16.bind (run row36653Orientation.signs 8 0x421042862186408681a560a46184645382536582a162))).map Grid.toRows)
private def box36653_14_gram452_run24 : Option (Grid 11) := box36653_14_gram452_run24Rows.map Grid.ofRows
private theorem box36653_14_gram452_run24_eq : (box36653_14_gram452_run16.bind (run row36653Orientation.signs 8 0x421042862186408681a560a46184645382536582a162)) = box36653_14_gram452_run24 := by decide +kernel

private def box36653_14_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram452_run24.bind (run row36653Orientation.signs 3 0x421042862186))).map Grid.toRows)
private def box36653_14_gram452_run32 : Option (Grid 11) := box36653_14_gram452_run32Rows.map Grid.ofRows
private theorem box36653_14_gram452_run32_eq : (box36653_14_gram452_run24.bind (run row36653Orientation.signs 3 0x421042862186)) = box36653_14_gram452_run32 := by decide +kernel

private theorem box36653_14_gram452_run : box36653_14_gram450_right.bind (run row36653Orientation.signs 35 0x421042862186408681a560a46184645382536582a1626152a0526052824132416531423154804380612043a64286a685a285a085618464536582603240815380318082508150) = box36653_14_gram452_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x421042862186408681a560a46184645382536582a1626152a0526052824132416531423154804380612043a64286a685a285a085618464536582603240815380318082508150 box36653_14_gram452_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x421042862186408681a560a46184645382536582a1626152a0526052824132416531423154804380612043a64286a685a285a0856184 box36653_14_gram452_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x421042862186408681a560a46184645382536582a1626152a052605282413241653142315480 box36653_14_gram452_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x421042862186408681a560a46184645382536582a162 box36653_14_gram452_run24_eq (box36653_14_gram452_run32_eq))))

def box36653_14_gram452 : Tree 11 := .close 35 0x421042862186408681a560a46184645382536582a1626152a0526052824132416531423154804380612043a64286a685a285a085618464536582603240815380318082508150
private theorem box36653_14_gram452_checked : box36653_14_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram450_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram452_run (by decide +kernel)

def box36653_14_gram450 : Tree 11 := .split 5 0x43806120321031808150 5 8 (-89710961707705) box36653_14_gram451 box36653_14_gram452
private theorem box36653_14_gram450_checked : box36653_14_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram446_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram450_run box36653_14_gram450_left_eq box36653_14_gram450_right_eq box36653_14_gram451_checked box36653_14_gram452_checked

def box36653_14_gram446 : Tree 11 := .split 5 0x42515310318081502150 0 8 (65054350993799) box36653_14_gram447 box36653_14_gram450
private theorem box36653_14_gram446_checked : box36653_14_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram442_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram446_run box36653_14_gram446_left_eq box36653_14_gram446_right_eq box36653_14_gram447_checked box36653_14_gram450_checked

def box36653_14_gram442 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram443 box36653_14_gram446
private theorem box36653_14_gram442_checked : box36653_14_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram441_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram442_run box36653_14_gram442_left_eq box36653_14_gram442_right_eq box36653_14_gram443_checked box36653_14_gram446_checked

private theorem box36653_14_gram453_run : box36653_14_gram441_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram441_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram441_right

private def box36653_14_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram441_right 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram453_left : Option (Grid 11) := box36653_14_gram453_leftRows.map Grid.ofRows
private theorem box36653_14_gram453_left_eq : splitChild? row36653Orientation.signs box36653_14_gram441_right 0 0 0 5 (188337404563329) false = box36653_14_gram453_left := by decide +kernel

private def box36653_14_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram441_right 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram453_right : Option (Grid 11) := box36653_14_gram453_rightRows.map Grid.ofRows
private theorem box36653_14_gram453_right_eq : splitChild? row36653Orientation.signs box36653_14_gram441_right 0 0 0 5 (188337404563329) true = box36653_14_gram453_right := by decide +kernel

private def box36653_14_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram453_left.bind (run row36653Orientation.signs 7 0x5310a18540814251318081502150))).map Grid.toRows)
private def box36653_14_gram454_run0 : Option (Grid 11) := box36653_14_gram454_run0Rows.map Grid.ofRows
private theorem box36653_14_gram454_run0_eq : (box36653_14_gram453_left.bind (run row36653Orientation.signs 7 0x5310a18540814251318081502150)) = box36653_14_gram454_run0 := by decide +kernel

private theorem box36653_14_gram454_run : box36653_14_gram453_left.bind (run row36653Orientation.signs 7 0x5310a18540814251318081502150) = box36653_14_gram454_run0 :=
  box36653_14_gram454_run0_eq

private def box36653_14_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram454_run0 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram454_left : Option (Grid 11) := box36653_14_gram454_leftRows.map Grid.ofRows
private theorem box36653_14_gram454_left_eq : splitChild? row36653Orientation.signs box36653_14_gram454_run0 0 0 0 8 (65054350993799) false = box36653_14_gram454_left := by decide +kernel

private def box36653_14_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram454_run0 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram454_right : Option (Grid 11) := box36653_14_gram454_rightRows.map Grid.ofRows
private theorem box36653_14_gram454_right_eq : splitChild? row36653Orientation.signs box36653_14_gram454_run0 0 0 0 8 (65054350993799) true = box36653_14_gram454_right := by decide +kernel

private def box36653_14_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram454_left.bind (run row36653Orientation.signs 8 0x6032326160516321652061203210618460846453658254a14051548053804380318082508150))).map Grid.toRows)
private def box36653_14_gram455_run0 : Option (Grid 11) := box36653_14_gram455_run0Rows.map Grid.ofRows
private theorem box36653_14_gram455_run0_eq : (box36653_14_gram454_left.bind (run row36653Orientation.signs 8 0x6032326160516321652061203210618460846453658254a14051548053804380318082508150)) = box36653_14_gram455_run0 := by decide +kernel

private def box36653_14_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram455_run0.bind (run row36653Orientation.signs 8 0x60323261605163216520612032106184608464536582))).map Grid.toRows)
private def box36653_14_gram455_run8 : Option (Grid 11) := box36653_14_gram455_run8Rows.map Grid.ofRows
private theorem box36653_14_gram455_run8_eq : (box36653_14_gram455_run0.bind (run row36653Orientation.signs 8 0x60323261605163216520612032106184608464536582)) = box36653_14_gram455_run8 := by decide +kernel

private def box36653_14_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram455_run8.bind (run row36653Orientation.signs 3 0x603232616051))).map Grid.toRows)
private def box36653_14_gram455_run16 : Option (Grid 11) := box36653_14_gram455_run16Rows.map Grid.ofRows
private theorem box36653_14_gram455_run16_eq : (box36653_14_gram455_run8.bind (run row36653Orientation.signs 3 0x603232616051)) = box36653_14_gram455_run16 := by decide +kernel

private theorem box36653_14_gram455_run : box36653_14_gram454_left.bind (run row36653Orientation.signs 19 0x6032326160516321652061203210618460846453658254a14051548053804380318082508150) = box36653_14_gram455_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6032326160516321652061203210618460846453658254a14051548053804380318082508150 box36653_14_gram455_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x60323261605163216520612032106184608464536582 box36653_14_gram455_run8_eq (box36653_14_gram455_run16_eq))

def box36653_14_gram455 : Tree 11 := .close 19 0x6032326160516321652061203210618460846453658254a14051548053804380318082508150
private theorem box36653_14_gram455_checked : box36653_14_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram454_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram455_run (by decide +kernel)

private def box36653_14_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram454_right.bind (run row36653Orientation.signs 8 0x4086608464326032326140514231438054206120321042866184608454636453658254a1408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram456_run0 : Option (Grid 11) := box36653_14_gram456_run0Rows.map Grid.ofRows
private theorem box36653_14_gram456_run0_eq : (box36653_14_gram454_right.bind (run row36653Orientation.signs 8 0x4086608464326032326140514231438054206120321042866184608454636453658254a1408153804380318082508150)) = box36653_14_gram456_run0 := by decide +kernel

private def box36653_14_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram456_run0.bind (run row36653Orientation.signs 8 0x4086608464326032326140514231438054206120321042866184608454636453))).map Grid.toRows)
private def box36653_14_gram456_run8 : Option (Grid 11) := box36653_14_gram456_run8Rows.map Grid.ofRows
private theorem box36653_14_gram456_run8_eq : (box36653_14_gram456_run0.bind (run row36653Orientation.signs 8 0x4086608464326032326140514231438054206120321042866184608454636453)) = box36653_14_gram456_run8 := by decide +kernel

private def box36653_14_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram456_run8.bind (run row36653Orientation.signs 8 0x40866084643260323261405142314380))).map Grid.toRows)
private def box36653_14_gram456_run16 : Option (Grid 11) := box36653_14_gram456_run16Rows.map Grid.ofRows
private theorem box36653_14_gram456_run16_eq : (box36653_14_gram456_run8.bind (run row36653Orientation.signs 8 0x40866084643260323261405142314380)) = box36653_14_gram456_run16 := by decide +kernel

private theorem box36653_14_gram456_run : box36653_14_gram454_right.bind (run row36653Orientation.signs 24 0x4086608464326032326140514231438054206120321042866184608454636453658254a1408153804380318082508150) = box36653_14_gram456_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x4086608464326032326140514231438054206120321042866184608454636453658254a1408153804380318082508150 box36653_14_gram456_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4086608464326032326140514231438054206120321042866184608454636453 box36653_14_gram456_run8_eq (box36653_14_gram456_run16_eq))

def box36653_14_gram456 : Tree 11 := .close 24 0x4086608464326032326140514231438054206120321042866184608454636453658254a1408153804380318082508150
private theorem box36653_14_gram456_checked : box36653_14_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram454_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram456_run (by decide +kernel)

def box36653_14_gram454 : Tree 11 := .split 7 0x5310a18540814251318081502150 0 8 (65054350993799) box36653_14_gram455 box36653_14_gram456
private theorem box36653_14_gram454_checked : box36653_14_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram453_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram454_run box36653_14_gram454_left_eq box36653_14_gram454_right_eq box36653_14_gram455_checked box36653_14_gram456_checked

private def box36653_14_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram453_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_14_gram457_run0 : Option (Grid 11) := box36653_14_gram457_run0Rows.map Grid.ofRows
private theorem box36653_14_gram457_run0_eq : (box36653_14_gram453_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_14_gram457_run0 := by decide +kernel

private theorem box36653_14_gram457_run : box36653_14_gram453_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_14_gram457_run0 :=
  box36653_14_gram457_run0_eq

private def box36653_14_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram457_run0 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram457_left : Option (Grid 11) := box36653_14_gram457_leftRows.map Grid.ofRows
private theorem box36653_14_gram457_left_eq : splitChild? row36653Orientation.signs box36653_14_gram457_run0 0 0 0 8 (65054350993799) false = box36653_14_gram457_left := by decide +kernel

private def box36653_14_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram457_run0 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram457_right : Option (Grid 11) := box36653_14_gram457_rightRows.map Grid.ofRows
private theorem box36653_14_gram457_right_eq : splitChild? row36653Orientation.signs box36653_14_gram457_run0 0 0 0 8 (65054350993799) true = box36653_14_gram457_right := by decide +kernel

private def box36653_14_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram457_left.bind (run row36653Orientation.signs 8 0x31623152613232616321612032106184608464533162615260526532438053103210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram458_run0 : Option (Grid 11) := box36653_14_gram458_run0Rows.map Grid.ofRows
private theorem box36653_14_gram458_run0_eq : (box36653_14_gram457_left.bind (run row36653Orientation.signs 8 0x31623152613232616321612032106184608464533162615260526532438053103210618464536582408153804380318082508150)) = box36653_14_gram458_run0 := by decide +kernel

private def box36653_14_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram458_run0.bind (run row36653Orientation.signs 8 0x316231526132326163216120321061846084645331626152605265324380531032106184))).map Grid.toRows)
private def box36653_14_gram458_run8 : Option (Grid 11) := box36653_14_gram458_run8Rows.map Grid.ofRows
private theorem box36653_14_gram458_run8_eq : (box36653_14_gram458_run0.bind (run row36653Orientation.signs 8 0x316231526132326163216120321061846084645331626152605265324380531032106184)) = box36653_14_gram458_run8 := by decide +kernel

private def box36653_14_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram458_run8.bind (run row36653Orientation.signs 8 0x3162315261323261632161203210618460846453))).map Grid.toRows)
private def box36653_14_gram458_run16 : Option (Grid 11) := box36653_14_gram458_run16Rows.map Grid.ofRows
private theorem box36653_14_gram458_run16_eq : (box36653_14_gram458_run8.bind (run row36653Orientation.signs 8 0x3162315261323261632161203210618460846453)) = box36653_14_gram458_run16 := by decide +kernel

private def box36653_14_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram458_run16.bind (run row36653Orientation.signs 2 0x31623152))).map Grid.toRows)
private def box36653_14_gram458_run24 : Option (Grid 11) := box36653_14_gram458_run24Rows.map Grid.ofRows
private theorem box36653_14_gram458_run24_eq : (box36653_14_gram458_run16.bind (run row36653Orientation.signs 2 0x31623152)) = box36653_14_gram458_run24 := by decide +kernel

private theorem box36653_14_gram458_run : box36653_14_gram457_left.bind (run row36653Orientation.signs 26 0x31623152613232616321612032106184608464533162615260526532438053103210618464536582408153804380318082508150) = box36653_14_gram458_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x31623152613232616321612032106184608464533162615260526532438053103210618464536582408153804380318082508150 box36653_14_gram458_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x316231526132326163216120321061846084645331626152605265324380531032106184 box36653_14_gram458_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x3162315261323261632161203210618460846453 box36653_14_gram458_run16_eq (box36653_14_gram458_run24_eq)))

def box36653_14_gram458 : Tree 11 := .close 26 0x31623152613232616321612032106184608464533162615260526532438053103210618464536582408153804380318082508150
private theorem box36653_14_gram458_checked : box36653_14_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram457_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram458_run (by decide +kernel)

private def box36653_14_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram457_right.bind (run row36653Orientation.signs 8 0x321021633162326161203120321031626032326161846453615254a143803210a185658240815380318082508150))).map Grid.toRows)
private def box36653_14_gram459_run0 : Option (Grid 11) := box36653_14_gram459_run0Rows.map Grid.ofRows
private theorem box36653_14_gram459_run0_eq : (box36653_14_gram457_right.bind (run row36653Orientation.signs 8 0x321021633162326161203120321031626032326161846453615254a143803210a185658240815380318082508150)) = box36653_14_gram459_run0 := by decide +kernel

private def box36653_14_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram459_run0.bind (run row36653Orientation.signs 8 0x321021633162326161203120321031626032326161846453615254a14380))).map Grid.toRows)
private def box36653_14_gram459_run8 : Option (Grid 11) := box36653_14_gram459_run8Rows.map Grid.ofRows
private theorem box36653_14_gram459_run8_eq : (box36653_14_gram459_run0.bind (run row36653Orientation.signs 8 0x321021633162326161203120321031626032326161846453615254a14380)) = box36653_14_gram459_run8 := by decide +kernel

private def box36653_14_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram459_run8.bind (run row36653Orientation.signs 7 0x3210216331623261612031203210))).map Grid.toRows)
private def box36653_14_gram459_run16 : Option (Grid 11) := box36653_14_gram459_run16Rows.map Grid.ofRows
private theorem box36653_14_gram459_run16_eq : (box36653_14_gram459_run8.bind (run row36653Orientation.signs 7 0x3210216331623261612031203210)) = box36653_14_gram459_run16 := by decide +kernel

private theorem box36653_14_gram459_run : box36653_14_gram457_right.bind (run row36653Orientation.signs 23 0x321021633162326161203120321031626032326161846453615254a143803210a185658240815380318082508150) = box36653_14_gram459_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x321021633162326161203120321031626032326161846453615254a143803210a185658240815380318082508150 box36653_14_gram459_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x321021633162326161203120321031626032326161846453615254a14380 box36653_14_gram459_run8_eq (box36653_14_gram459_run16_eq))

def box36653_14_gram459 : Tree 11 := .close 23 0x321021633162326161203120321031626032326161846453615254a143803210a185658240815380318082508150
private theorem box36653_14_gram459_checked : box36653_14_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram457_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram459_run (by decide +kernel)

def box36653_14_gram457 : Tree 11 := .split 4 0x5310318081502150 0 8 (65054350993799) box36653_14_gram458 box36653_14_gram459
private theorem box36653_14_gram457_checked : box36653_14_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram453_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram457_run box36653_14_gram457_left_eq box36653_14_gram457_right_eq box36653_14_gram458_checked box36653_14_gram459_checked

def box36653_14_gram453 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram454 box36653_14_gram457
private theorem box36653_14_gram453_checked : box36653_14_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram441_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram453_run box36653_14_gram453_left_eq box36653_14_gram453_right_eq box36653_14_gram454_checked box36653_14_gram457_checked

def box36653_14_gram441 : Tree 11 := .split 0 0x0 5 8 (-77382656350752) box36653_14_gram442 box36653_14_gram453
private theorem box36653_14_gram441_checked : box36653_14_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram440_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram441_run box36653_14_gram441_left_eq box36653_14_gram441_right_eq box36653_14_gram442_checked box36653_14_gram453_checked

private theorem box36653_14_gram460_run : box36653_14_gram440_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram440_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram440_right

private def box36653_14_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram440_right 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram460_left : Option (Grid 11) := box36653_14_gram460_leftRows.map Grid.ofRows
private theorem box36653_14_gram460_left_eq : splitChild? row36653Orientation.signs box36653_14_gram440_right 0 0 5 8 (-77382656350752) false = box36653_14_gram460_left := by decide +kernel

private def box36653_14_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram440_right 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram460_right : Option (Grid 11) := box36653_14_gram460_rightRows.map Grid.ofRows
private theorem box36653_14_gram460_right_eq : splitChild? row36653Orientation.signs box36653_14_gram440_right 0 0 5 8 (-77382656350752) true = box36653_14_gram460_right := by decide +kernel

private theorem box36653_14_gram461_run : box36653_14_gram460_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram460_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram460_left

private def box36653_14_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram460_left 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram461_left : Option (Grid 11) := box36653_14_gram461_leftRows.map Grid.ofRows
private theorem box36653_14_gram461_left_eq : splitChild? row36653Orientation.signs box36653_14_gram460_left 0 0 0 5 (188337404563329) false = box36653_14_gram461_left := by decide +kernel

private def box36653_14_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram460_left 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram461_right : Option (Grid 11) := box36653_14_gram461_rightRows.map Grid.ofRows
private theorem box36653_14_gram461_right_eq : splitChild? row36653Orientation.signs box36653_14_gram460_left 0 0 0 5 (188337404563329) true = box36653_14_gram461_right := by decide +kernel

private def box36653_14_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram461_left.bind (run row36653Orientation.signs 8 0x61206032531032104251318081502150))).map Grid.toRows)
private def box36653_14_gram462_run0 : Option (Grid 11) := box36653_14_gram462_run0Rows.map Grid.ofRows
private theorem box36653_14_gram462_run0_eq : (box36653_14_gram461_left.bind (run row36653Orientation.signs 8 0x61206032531032104251318081502150)) = box36653_14_gram462_run0 := by decide +kernel

private theorem box36653_14_gram462_run : box36653_14_gram461_left.bind (run row36653Orientation.signs 8 0x61206032531032104251318081502150) = box36653_14_gram462_run0 :=
  box36653_14_gram462_run0_eq

private def box36653_14_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram462_run0 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram462_left : Option (Grid 11) := box36653_14_gram462_leftRows.map Grid.ofRows
private theorem box36653_14_gram462_left_eq : splitChild? row36653Orientation.signs box36653_14_gram462_run0 0 0 0 8 (89710961707705) false = box36653_14_gram462_left := by decide +kernel

private def box36653_14_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram462_run0 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram462_right : Option (Grid 11) := box36653_14_gram462_rightRows.map Grid.ofRows
private theorem box36653_14_gram462_right_eq : splitChild? row36653Orientation.signs box36653_14_gram462_run0 0 0 0 8 (89710961707705) true = box36653_14_gram462_right := by decide +kernel

private def box36653_14_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram462_left.bind (run row36653Orientation.signs 8 0x504154204210428640864083605264314321823061203120651042866184603232616431423161206184603232616431326061206184603232616431612061846032643143803210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram463_run0 : Option (Grid 11) := box36653_14_gram463_run0Rows.map Grid.ofRows
private theorem box36653_14_gram463_run0_eq : (box36653_14_gram462_left.bind (run row36653Orientation.signs 8 0x504154204210428640864083605264314321823061203120651042866184603232616431423161206184603232616431326061206184603232616431612061846032643143803210618464536582408153804380318082508150)) = box36653_14_gram463_run0 := by decide +kernel

private def box36653_14_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram463_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052643143218230612031206510428661846032326164314231612061846032326164313260612061846032326164316120618460326431438032106184))).map Grid.toRows)
private def box36653_14_gram463_run8 : Option (Grid 11) := box36653_14_gram463_run8Rows.map Grid.ofRows
private theorem box36653_14_gram463_run8_eq : (box36653_14_gram463_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052643143218230612031206510428661846032326164314231612061846032326164313260612061846032326164316120618460326431438032106184)) = box36653_14_gram463_run8 := by decide +kernel

private def box36653_14_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram463_run8.bind (run row36653Orientation.signs 8 0x50415420421042864086408360526431432182306120312065104286618460323261643142316120618460323261643132606120618460323261))).map Grid.toRows)
private def box36653_14_gram463_run16 : Option (Grid 11) := box36653_14_gram463_run16Rows.map Grid.ofRows
private theorem box36653_14_gram463_run16_eq : (box36653_14_gram463_run8.bind (run row36653Orientation.signs 8 0x50415420421042864086408360526431432182306120312065104286618460323261643142316120618460323261643132606120618460323261)) = box36653_14_gram463_run16 := by decide +kernel

private def box36653_14_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram463_run16.bind (run row36653Orientation.signs 8 0x504154204210428640864083605264314321823061203120651042866184603232616431423161206184))).map Grid.toRows)
private def box36653_14_gram463_run24 : Option (Grid 11) := box36653_14_gram463_run24Rows.map Grid.ofRows
private theorem box36653_14_gram463_run24_eq : (box36653_14_gram463_run16.bind (run row36653Orientation.signs 8 0x504154204210428640864083605264314321823061203120651042866184603232616431423161206184)) = box36653_14_gram463_run24 := by decide +kernel

private def box36653_14_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram463_run24.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052643143218230612031206510))).map Grid.toRows)
private def box36653_14_gram463_run32 : Option (Grid 11) := box36653_14_gram463_run32Rows.map Grid.ofRows
private theorem box36653_14_gram463_run32_eq : (box36653_14_gram463_run24.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052643143218230612031206510)) = box36653_14_gram463_run32 := by decide +kernel

private def box36653_14_gram463_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram463_run32.bind (run row36653Orientation.signs 5 0x50415420421042864086))).map Grid.toRows)
private def box36653_14_gram463_run40 : Option (Grid 11) := box36653_14_gram463_run40Rows.map Grid.ofRows
private theorem box36653_14_gram463_run40_eq : (box36653_14_gram463_run32.bind (run row36653Orientation.signs 5 0x50415420421042864086)) = box36653_14_gram463_run40 := by decide +kernel

private theorem box36653_14_gram463_run : box36653_14_gram462_left.bind (run row36653Orientation.signs 45 0x504154204210428640864083605264314321823061203120651042866184603232616431423161206184603232616431326061206184603232616431612061846032643143803210618464536582408153804380318082508150) = box36653_14_gram463_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x504154204210428640864083605264314321823061203120651042866184603232616431423161206184603232616431326061206184603232616431612061846032643143803210618464536582408153804380318082508150 box36653_14_gram463_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x5041542042104286408640836052643143218230612031206510428661846032326164314231612061846032326164313260612061846032326164316120618460326431438032106184 box36653_14_gram463_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x50415420421042864086408360526431432182306120312065104286618460323261643142316120618460323261643132606120618460323261 box36653_14_gram463_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x504154204210428640864083605264314321823061203120651042866184603232616431423161206184 box36653_14_gram463_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x5041542042104286408640836052643143218230612031206510 box36653_14_gram463_run32_eq (box36653_14_gram463_run40_eq)))))

def box36653_14_gram463 : Tree 11 := .close 45 0x504154204210428640864083605264314321823061203120651042866184603232616431423161206184603232616431326061206184603232616431612061846032643143803210618464536582408153804380318082508150
private theorem box36653_14_gram463_checked : box36653_14_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram462_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram463_run (by decide +kernel)

private def box36653_14_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram462_right.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431423143216520612042866184603264315380438053103210a28561846483405154314231548053804380318082508150))).map Grid.toRows)
private def box36653_14_gram464_run0 : Option (Grid 11) := box36653_14_gram464_run0Rows.map Grid.ofRows
private theorem box36653_14_gram464_run0_eq : (box36653_14_gram462_right.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431423143216520612042866184603264315380438053103210a28561846483405154314231548053804380318082508150)) = box36653_14_gram464_run0 := by decide +kernel

private def box36653_14_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram464_run0.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431423143216520612042866184603264315380438053103210a285618464834051))).map Grid.toRows)
private def box36653_14_gram464_run8 : Option (Grid 11) := box36653_14_gram464_run8Rows.map Grid.ofRows
private theorem box36653_14_gram464_run8_eq : (box36653_14_gram464_run0.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431423143216520612042866184603264315380438053103210a285618464834051)) = box36653_14_gram464_run8 := by decide +kernel

private def box36653_14_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram464_run8.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a342405165316431543142314321652061204286618460326431))).map Grid.toRows)
private def box36653_14_gram464_run16 : Option (Grid 11) := box36653_14_gram464_run16Rows.map Grid.ofRows
private theorem box36653_14_gram464_run16_eq : (box36653_14_gram464_run8.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a342405165316431543142314321652061204286618460326431)) = box36653_14_gram464_run16 := by decide +kernel

private def box36653_14_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram464_run16.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431))).map Grid.toRows)
private def box36653_14_gram464_run24 : Option (Grid 11) := box36653_14_gram464_run24Rows.map Grid.ofRows
private theorem box36653_14_gram464_run24_eq : (box36653_14_gram464_run16.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431)) = box36653_14_gram464_run24 := by decide +kernel

private def box36653_14_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram464_run24.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184))).map Grid.toRows)
private def box36653_14_gram464_run32 : Option (Grid 11) := box36653_14_gram464_run32Rows.map Grid.ofRows
private theorem box36653_14_gram464_run32_eq : (box36653_14_gram464_run24.bind (run row36653Orientation.signs 8 0x612061846084406364536052405165315431432143806520612053a842866184)) = box36653_14_gram464_run32 := by decide +kernel

private def box36653_14_gram464_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram464_run32.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531))).map Grid.toRows)
private def box36653_14_gram464_run40 : Option (Grid 11) := box36653_14_gram464_run40Rows.map Grid.ofRows
private theorem box36653_14_gram464_run40_eq : (box36653_14_gram464_run32.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531)) = box36653_14_gram464_run40 := by decide +kernel

private theorem box36653_14_gram464_run : box36653_14_gram462_right.bind (run row36653Orientation.signs 48 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431423143216520612042866184603264315380438053103210a28561846483405154314231548053804380318082508150) = box36653_14_gram464_run40 :=
  run_from_eq row36653Orientation.signs 8 40 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431423143216520612042866184603264315380438053103210a28561846483405154314231548053804380318082508150 box36653_14_gram464_run0_eq (run_from_eq row36653Orientation.signs 8 32 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431423143216520612042866184603264315380438053103210a285618464834051 box36653_14_gram464_run8_eq (run_from_eq row36653Orientation.signs 8 24 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a342405165316431543142314321652061204286618460326431 box36653_14_gram464_run16_eq (run_from_eq row36653Orientation.signs 8 16 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431 box36653_14_gram464_run24_eq (run_from_eq row36653Orientation.signs 8 8 0x612061846084406364536052405165315431432143806520612053a842866184 box36653_14_gram464_run32_eq (box36653_14_gram464_run40_eq)))))

def box36653_14_gram464 : Tree 11 := .close 48 0x612061846084406364536052405165315431432143806520612053a842866184a35440836052a3424051653164315431423143216520612042866184603264315380438053103210a28561846483405154314231548053804380318082508150
private theorem box36653_14_gram464_checked : box36653_14_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram462_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram464_run (by decide +kernel)

def box36653_14_gram462 : Tree 11 := .split 8 0x61206032531032104251318081502150 0 8 (89710961707705) box36653_14_gram463 box36653_14_gram464
private theorem box36653_14_gram462_checked : box36653_14_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram461_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram462_run box36653_14_gram462_left_eq box36653_14_gram462_right_eq box36653_14_gram463_checked box36653_14_gram464_checked

private def box36653_14_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram461_right.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_14_gram465_run0 : Option (Grid 11) := box36653_14_gram465_run0Rows.map Grid.ofRows
private theorem box36653_14_gram465_run0_eq : (box36653_14_gram461_right.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_14_gram465_run0 := by decide +kernel

private theorem box36653_14_gram465_run : box36653_14_gram461_right.bind (run row36653Orientation.signs 2 0x42512150) = box36653_14_gram465_run0 :=
  box36653_14_gram465_run0_eq

private def box36653_14_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram465_run0 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram465_left : Option (Grid 11) := box36653_14_gram465_leftRows.map Grid.ofRows
private theorem box36653_14_gram465_left_eq : splitChild? row36653Orientation.signs box36653_14_gram465_run0 0 0 0 8 (89710961707705) false = box36653_14_gram465_left := by decide +kernel

private def box36653_14_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram465_run0 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram465_right : Option (Grid 11) := box36653_14_gram465_rightRows.map Grid.ofRows
private theorem box36653_14_gram465_right_eq : splitChild? row36653Orientation.signs box36653_14_gram465_run0 0 0 0 8 (89710961707705) true = box36653_14_gram465_right := by decide +kernel

private def box36653_14_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram465_left.bind (run row36653Orientation.signs 8 0x65206120a384603243805310321031808150))).map Grid.toRows)
private def box36653_14_gram466_run0 : Option (Grid 11) := box36653_14_gram466_run0Rows.map Grid.ofRows
private theorem box36653_14_gram466_run0_eq : (box36653_14_gram465_left.bind (run row36653Orientation.signs 8 0x65206120a384603243805310321031808150)) = box36653_14_gram466_run0 := by decide +kernel

private def box36653_14_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram466_run0.bind (run row36653Orientation.signs 1 0x6520))).map Grid.toRows)
private def box36653_14_gram466_run8 : Option (Grid 11) := box36653_14_gram466_run8Rows.map Grid.ofRows
private theorem box36653_14_gram466_run8_eq : (box36653_14_gram466_run0.bind (run row36653Orientation.signs 1 0x6520)) = box36653_14_gram466_run8 := by decide +kernel

private theorem box36653_14_gram466_run : box36653_14_gram465_left.bind (run row36653Orientation.signs 9 0x65206120a384603243805310321031808150) = box36653_14_gram466_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x65206120a384603243805310321031808150 box36653_14_gram466_run0_eq (box36653_14_gram466_run8_eq)

private def box36653_14_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram466_run8 0 0 5 8 (-89710961707705) false).map Grid.toRows)
private def box36653_14_gram466_left : Option (Grid 11) := box36653_14_gram466_leftRows.map Grid.ofRows
private theorem box36653_14_gram466_left_eq : splitChild? row36653Orientation.signs box36653_14_gram466_run8 0 0 5 8 (-89710961707705) false = box36653_14_gram466_left := by decide +kernel

private def box36653_14_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram466_run8 0 0 5 8 (-89710961707705) true).map Grid.toRows)
private def box36653_14_gram466_right : Option (Grid 11) := box36653_14_gram466_rightRows.map Grid.ofRows
private theorem box36653_14_gram466_right_eq : splitChild? row36653Orientation.signs box36653_14_gram466_run8 0 0 5 8 (-89710961707705) true = box36653_14_gram466_right := by decide +kernel

private def box36653_14_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram466_left.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380652053a8428640856184a3546453605240515431423165805380318082508150))).map Grid.toRows)
private def box36653_14_gram467_run0 : Option (Grid 11) := box36653_14_gram467_run0Rows.map Grid.ofRows
private theorem box36653_14_gram467_run0_eq : (box36653_14_gram466_left.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380652053a8428640856184a3546453605240515431423165805380318082508150)) = box36653_14_gram467_run0 := by decide +kernel

private def box36653_14_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram467_run0.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380652053a8428640856184a35464536052))).map Grid.toRows)
private def box36653_14_gram467_run8 : Option (Grid 11) := box36653_14_gram467_run8Rows.map Grid.ofRows
private theorem box36653_14_gram467_run8_eq : (box36653_14_gram467_run0.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380652053a8428640856184a35464536052)) = box36653_14_gram467_run8 := by decide +kernel

private def box36653_14_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram467_run8.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380))).map Grid.toRows)
private def box36653_14_gram467_run16 : Option (Grid 11) := box36653_14_gram467_run16Rows.map Grid.ofRows
private theorem box36653_14_gram467_run16_eq : (box36653_14_gram467_run8.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380)) = box36653_14_gram467_run16 := by decide +kernel

private def box36653_14_gram467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram467_run16.bind (run row36653Orientation.signs 3 0x612061846084))).map Grid.toRows)
private def box36653_14_gram467_run24 : Option (Grid 11) := box36653_14_gram467_run24Rows.map Grid.ofRows
private theorem box36653_14_gram467_run24_eq : (box36653_14_gram467_run16.bind (run row36653Orientation.signs 3 0x612061846084)) = box36653_14_gram467_run24 := by decide +kernel

private theorem box36653_14_gram467_run : box36653_14_gram466_left.bind (run row36653Orientation.signs 27 0x61206184608440636453605240516531543143214380652053a8428640856184a3546453605240515431423165805380318082508150) = box36653_14_gram467_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x61206184608440636453605240516531543143214380652053a8428640856184a3546453605240515431423165805380318082508150 box36653_14_gram467_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x61206184608440636453605240516531543143214380652053a8428640856184a35464536052 box36653_14_gram467_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x61206184608440636453605240516531543143214380 box36653_14_gram467_run16_eq (box36653_14_gram467_run24_eq)))

def box36653_14_gram467 : Tree 11 := .close 27 0x61206184608440636453605240516531543143214380652053a8428640856184a3546453605240515431423165805380318082508150
private theorem box36653_14_gram467_checked : box36653_14_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram466_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram467_run (by decide +kernel)

private def box36653_14_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram466_right.bind (run row36653Orientation.signs 8 0x8143816261523142824165314231432143804286618464536582408154315380318082508150))).map Grid.toRows)
private def box36653_14_gram468_run0 : Option (Grid 11) := box36653_14_gram468_run0Rows.map Grid.ofRows
private theorem box36653_14_gram468_run0_eq : (box36653_14_gram466_right.bind (run row36653Orientation.signs 8 0x8143816261523142824165314231432143804286618464536582408154315380318082508150)) = box36653_14_gram468_run0 := by decide +kernel

private def box36653_14_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram468_run0.bind (run row36653Orientation.signs 8 0x81438162615231428241653142314321438042866184))).map Grid.toRows)
private def box36653_14_gram468_run8 : Option (Grid 11) := box36653_14_gram468_run8Rows.map Grid.ofRows
private theorem box36653_14_gram468_run8_eq : (box36653_14_gram468_run0.bind (run row36653Orientation.signs 8 0x81438162615231428241653142314321438042866184)) = box36653_14_gram468_run8 := by decide +kernel

private def box36653_14_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram468_run8.bind (run row36653Orientation.signs 3 0x814381626152))).map Grid.toRows)
private def box36653_14_gram468_run16 : Option (Grid 11) := box36653_14_gram468_run16Rows.map Grid.ofRows
private theorem box36653_14_gram468_run16_eq : (box36653_14_gram468_run8.bind (run row36653Orientation.signs 3 0x814381626152)) = box36653_14_gram468_run16 := by decide +kernel

private theorem box36653_14_gram468_run : box36653_14_gram466_right.bind (run row36653Orientation.signs 19 0x8143816261523142824165314231432143804286618464536582408154315380318082508150) = box36653_14_gram468_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x8143816261523142824165314231432143804286618464536582408154315380318082508150 box36653_14_gram468_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x81438162615231428241653142314321438042866184 box36653_14_gram468_run8_eq (box36653_14_gram468_run16_eq))

def box36653_14_gram468 : Tree 11 := .close 19 0x8143816261523142824165314231432143804286618464536582408154315380318082508150
private theorem box36653_14_gram468_checked : box36653_14_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram466_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram468_run (by decide +kernel)

def box36653_14_gram466 : Tree 11 := .split 9 0x65206120a384603243805310321031808150 5 8 (-89710961707705) box36653_14_gram467 box36653_14_gram468
private theorem box36653_14_gram466_checked : box36653_14_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram465_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram466_run box36653_14_gram466_left_eq box36653_14_gram466_right_eq box36653_14_gram467_checked box36653_14_gram468_checked

private def box36653_14_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram465_right.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a354605265316431543153804380532061203120618460524051643154314231438032606520532061203210408561846483605240516580548053804380318082508150))).map Grid.toRows)
private def box36653_14_gram469_run0 : Option (Grid 11) := box36653_14_gram469_run0Rows.map Grid.ofRows
private theorem box36653_14_gram469_run0_eq : (box36653_14_gram465_right.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a354605265316431543153804380532061203120618460524051643154314231438032606520532061203210408561846483605240516580548053804380318082508150)) = box36653_14_gram469_run0 := by decide +kernel

private def box36653_14_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram469_run0.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a3546052653164315431538043805320612031206184605240516431543142314380326065205320612032104085618464836052))).map Grid.toRows)
private def box36653_14_gram469_run8 : Option (Grid 11) := box36653_14_gram469_run8Rows.map Grid.ofRows
private theorem box36653_14_gram469_run8_eq : (box36653_14_gram469_run0.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a3546052653164315431538043805320612031206184605240516431543142314380326065205320612032104085618464836052)) = box36653_14_gram469_run8 := by decide +kernel

private def box36653_14_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram469_run8.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a35460526531643154315380438053206120312061846052405164315431423143803260))).map Grid.toRows)
private def box36653_14_gram469_run16 : Option (Grid 11) := box36653_14_gram469_run16Rows.map Grid.ofRows
private theorem box36653_14_gram469_run16_eq : (box36653_14_gram469_run8.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a35460526531643154315380438053206120312061846052405164315431423143803260)) = box36653_14_gram469_run16 := by decide +kernel

private def box36653_14_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram469_run16.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a354605265316431543153804380532061203120))).map Grid.toRows)
private def box36653_14_gram469_run24 : Option (Grid 11) := box36653_14_gram469_run24Rows.map Grid.ofRows
private theorem box36653_14_gram469_run24_eq : (box36653_14_gram469_run16.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a354605265316431543153804380532061203120)) = box36653_14_gram469_run24 := by decide +kernel

private def box36653_14_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram469_run24.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a3546052))).map Grid.toRows)
private def box36653_14_gram469_run32 : Option (Grid 11) := box36653_14_gram469_run32Rows.map Grid.ofRows
private theorem box36653_14_gram469_run32_eq : (box36653_14_gram469_run24.bind (run row36653Orientation.signs 8 0x50414086406360526531643143216520612053a842866184a3546052)) = box36653_14_gram469_run32 := by decide +kernel

private def box36653_14_gram469_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram469_run32.bind (run row36653Orientation.signs 6 0x504140864063605265316431))).map Grid.toRows)
private def box36653_14_gram469_run40 : Option (Grid 11) := box36653_14_gram469_run40Rows.map Grid.ofRows
private theorem box36653_14_gram469_run40_eq : (box36653_14_gram469_run32.bind (run row36653Orientation.signs 6 0x504140864063605265316431)) = box36653_14_gram469_run40 := by decide +kernel

private theorem box36653_14_gram469_run : box36653_14_gram465_right.bind (run row36653Orientation.signs 46 0x50414086406360526531643143216520612053a842866184a354605265316431543153804380532061203120618460524051643154314231438032606520532061203210408561846483605240516580548053804380318082508150) = box36653_14_gram469_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x50414086406360526531643143216520612053a842866184a354605265316431543153804380532061203120618460524051643154314231438032606520532061203210408561846483605240516580548053804380318082508150 box36653_14_gram469_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x50414086406360526531643143216520612053a842866184a3546052653164315431538043805320612031206184605240516431543142314380326065205320612032104085618464836052 box36653_14_gram469_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x50414086406360526531643143216520612053a842866184a35460526531643154315380438053206120312061846052405164315431423143803260 box36653_14_gram469_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x50414086406360526531643143216520612053a842866184a354605265316431543153804380532061203120 box36653_14_gram469_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x50414086406360526531643143216520612053a842866184a3546052 box36653_14_gram469_run32_eq (box36653_14_gram469_run40_eq)))))

def box36653_14_gram469 : Tree 11 := .close 46 0x50414086406360526531643143216520612053a842866184a354605265316431543153804380532061203120618460524051643154314231438032606520532061203210408561846483605240516580548053804380318082508150
private theorem box36653_14_gram469_checked : box36653_14_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram465_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram469_run (by decide +kernel)

def box36653_14_gram465 : Tree 11 := .split 2 0x42512150 0 8 (89710961707705) box36653_14_gram466 box36653_14_gram469
private theorem box36653_14_gram465_checked : box36653_14_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram461_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram465_run box36653_14_gram465_left_eq box36653_14_gram465_right_eq box36653_14_gram466_checked box36653_14_gram469_checked

def box36653_14_gram461 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram462 box36653_14_gram465
private theorem box36653_14_gram461_checked : box36653_14_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram460_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram461_run box36653_14_gram461_left_eq box36653_14_gram461_right_eq box36653_14_gram462_checked box36653_14_gram465_checked

private theorem box36653_14_gram470_run : box36653_14_gram460_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram460_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram460_right

private def box36653_14_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram460_right 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram470_left : Option (Grid 11) := box36653_14_gram470_leftRows.map Grid.ofRows
private theorem box36653_14_gram470_left_eq : splitChild? row36653Orientation.signs box36653_14_gram460_right 0 0 0 5 (188337404563329) false = box36653_14_gram470_left := by decide +kernel

private def box36653_14_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram460_right 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram470_right : Option (Grid 11) := box36653_14_gram470_rightRows.map Grid.ofRows
private theorem box36653_14_gram470_right_eq : splitChild? row36653Orientation.signs box36653_14_gram460_right 0 0 0 5 (188337404563329) true = box36653_14_gram470_right := by decide +kernel

private def box36653_14_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram470_left.bind (run row36653Orientation.signs 6 0x425140515310318081502150))).map Grid.toRows)
private def box36653_14_gram471_run0 : Option (Grid 11) := box36653_14_gram471_run0Rows.map Grid.ofRows
private theorem box36653_14_gram471_run0_eq : (box36653_14_gram470_left.bind (run row36653Orientation.signs 6 0x425140515310318081502150)) = box36653_14_gram471_run0 := by decide +kernel

private theorem box36653_14_gram471_run : box36653_14_gram470_left.bind (run row36653Orientation.signs 6 0x425140515310318081502150) = box36653_14_gram471_run0 :=
  box36653_14_gram471_run0_eq

private def box36653_14_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram471_run0 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram471_left : Option (Grid 11) := box36653_14_gram471_leftRows.map Grid.ofRows
private theorem box36653_14_gram471_left_eq : splitChild? row36653Orientation.signs box36653_14_gram471_run0 0 0 0 8 (89710961707705) false = box36653_14_gram471_left := by decide +kernel

private def box36653_14_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram471_run0 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram471_right : Option (Grid 11) := box36653_14_gram471_rightRows.map Grid.ofRows
private theorem box36653_14_gram471_right_eq : splitChild? row36653Orientation.signs box36653_14_gram471_run0 0 0 0 8 (89710961707705) true = box36653_14_gram471_right := by decide +kernel

private def box36653_14_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram471_left.bind (run row36653Orientation.signs 8 0x504254a1405154636582a14282414231438032104286a285a18564536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram472_run0 : Option (Grid 11) := box36653_14_gram472_run0Rows.map Grid.ofRows
private theorem box36653_14_gram472_run0_eq : (box36653_14_gram471_left.bind (run row36653Orientation.signs 8 0x504254a1405154636582a14282414231438032104286a285a18564536582408153804380318082508150)) = box36653_14_gram472_run0 := by decide +kernel

private def box36653_14_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram472_run0.bind (run row36653Orientation.signs 8 0x504254a1405154636582a14282414231438032104286a285a185))).map Grid.toRows)
private def box36653_14_gram472_run8 : Option (Grid 11) := box36653_14_gram472_run8Rows.map Grid.ofRows
private theorem box36653_14_gram472_run8_eq : (box36653_14_gram472_run0.bind (run row36653Orientation.signs 8 0x504254a1405154636582a14282414231438032104286a285a185)) = box36653_14_gram472_run8 := by decide +kernel

private def box36653_14_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram472_run8.bind (run row36653Orientation.signs 5 0x504254a1405154636582))).map Grid.toRows)
private def box36653_14_gram472_run16 : Option (Grid 11) := box36653_14_gram472_run16Rows.map Grid.ofRows
private theorem box36653_14_gram472_run16_eq : (box36653_14_gram472_run8.bind (run row36653Orientation.signs 5 0x504254a1405154636582)) = box36653_14_gram472_run16 := by decide +kernel

private theorem box36653_14_gram472_run : box36653_14_gram471_left.bind (run row36653Orientation.signs 21 0x504254a1405154636582a14282414231438032104286a285a18564536582408153804380318082508150) = box36653_14_gram472_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x504254a1405154636582a14282414231438032104286a285a18564536582408153804380318082508150 box36653_14_gram472_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x504254a1405154636582a14282414231438032104286a285a185 box36653_14_gram472_run8_eq (box36653_14_gram472_run16_eq))

def box36653_14_gram472 : Tree 11 := .close 21 0x504254a1405154636582a14282414231438032104286a285a18564536582408153804380318082508150
private theorem box36653_14_gram472_checked : box36653_14_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram471_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram472_run (by decide +kernel)

private def box36653_14_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram471_right.bind (run row36653Orientation.signs 8 0x425154314321312053a84286a365a38454636453a6436582824132414231438032104286a68564536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram473_run0 : Option (Grid 11) := box36653_14_gram473_run0Rows.map Grid.ofRows
private theorem box36653_14_gram473_run0_eq : (box36653_14_gram471_right.bind (run row36653Orientation.signs 8 0x425154314321312053a84286a365a38454636453a6436582824132414231438032104286a68564536582408153804380318082508150)) = box36653_14_gram473_run0 := by decide +kernel

private def box36653_14_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram473_run0.bind (run row36653Orientation.signs 8 0x425154314321312053a84286a365a38454636453a6436582824132414231438032104286a685))).map Grid.toRows)
private def box36653_14_gram473_run8 : Option (Grid 11) := box36653_14_gram473_run8Rows.map Grid.ofRows
private theorem box36653_14_gram473_run8_eq : (box36653_14_gram473_run0.bind (run row36653Orientation.signs 8 0x425154314321312053a84286a365a38454636453a6436582824132414231438032104286a685)) = box36653_14_gram473_run8 := by decide +kernel

private def box36653_14_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram473_run8.bind (run row36653Orientation.signs 8 0x425154314321312053a84286a365a38454636453a643))).map Grid.toRows)
private def box36653_14_gram473_run16 : Option (Grid 11) := box36653_14_gram473_run16Rows.map Grid.ofRows
private theorem box36653_14_gram473_run16_eq : (box36653_14_gram473_run8.bind (run row36653Orientation.signs 8 0x425154314321312053a84286a365a38454636453a643)) = box36653_14_gram473_run16 := by decide +kernel

private def box36653_14_gram473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram473_run16.bind (run row36653Orientation.signs 3 0x425154314321))).map Grid.toRows)
private def box36653_14_gram473_run24 : Option (Grid 11) := box36653_14_gram473_run24Rows.map Grid.ofRows
private theorem box36653_14_gram473_run24_eq : (box36653_14_gram473_run16.bind (run row36653Orientation.signs 3 0x425154314321)) = box36653_14_gram473_run24 := by decide +kernel

private theorem box36653_14_gram473_run : box36653_14_gram471_right.bind (run row36653Orientation.signs 27 0x425154314321312053a84286a365a38454636453a6436582824132414231438032104286a68564536582408153804380318082508150) = box36653_14_gram473_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x425154314321312053a84286a365a38454636453a6436582824132414231438032104286a68564536582408153804380318082508150 box36653_14_gram473_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x425154314321312053a84286a365a38454636453a6436582824132414231438032104286a685 box36653_14_gram473_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x425154314321312053a84286a365a38454636453a643 box36653_14_gram473_run16_eq (box36653_14_gram473_run24_eq)))

def box36653_14_gram473 : Tree 11 := .close 27 0x425154314321312053a84286a365a38454636453a6436582824132414231438032104286a68564536582408153804380318082508150
private theorem box36653_14_gram473_checked : box36653_14_gram473.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram471_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram473_run (by decide +kernel)

def box36653_14_gram471 : Tree 11 := .split 6 0x425140515310318081502150 0 8 (89710961707705) box36653_14_gram472 box36653_14_gram473
private theorem box36653_14_gram471_checked : box36653_14_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram470_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram471_run box36653_14_gram471_left_eq box36653_14_gram471_right_eq box36653_14_gram472_checked box36653_14_gram473_checked

private def box36653_14_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram470_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150))).map Grid.toRows)
private def box36653_14_gram474_run0 : Option (Grid 11) := box36653_14_gram474_run0Rows.map Grid.ofRows
private theorem box36653_14_gram474_run0_eq : (box36653_14_gram470_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150)) = box36653_14_gram474_run0 := by decide +kernel

private theorem box36653_14_gram474_run : box36653_14_gram470_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150) = box36653_14_gram474_run0 :=
  box36653_14_gram474_run0_eq

private def box36653_14_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram474_run0 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram474_left : Option (Grid 11) := box36653_14_gram474_leftRows.map Grid.ofRows
private theorem box36653_14_gram474_left_eq : splitChild? row36653Orientation.signs box36653_14_gram474_run0 0 0 0 8 (89710961707705) false = box36653_14_gram474_left := by decide +kernel

private def box36653_14_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram474_run0 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram474_right : Option (Grid 11) := box36653_14_gram474_rightRows.map Grid.ofRows
private theorem box36653_14_gram474_right_eq : splitChild? row36653Orientation.signs box36653_14_gram474_run0 0 0 0 8 (89710961707705) true = box36653_14_gram474_right := by decide +kernel

private def box36653_14_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram474_left.bind (run row36653Orientation.signs 3 0x438040818150))).map Grid.toRows)
private def box36653_14_gram475_run0 : Option (Grid 11) := box36653_14_gram475_run0Rows.map Grid.ofRows
private theorem box36653_14_gram475_run0_eq : (box36653_14_gram474_left.bind (run row36653Orientation.signs 3 0x438040818150)) = box36653_14_gram475_run0 := by decide +kernel

private theorem box36653_14_gram475_run : box36653_14_gram474_left.bind (run row36653Orientation.signs 3 0x438040818150) = box36653_14_gram475_run0 :=
  box36653_14_gram475_run0_eq

private def box36653_14_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram475_run0 0 0 5 8 (-65054350993799) false).map Grid.toRows)
private def box36653_14_gram475_left : Option (Grid 11) := box36653_14_gram475_leftRows.map Grid.ofRows
private theorem box36653_14_gram475_left_eq : splitChild? row36653Orientation.signs box36653_14_gram475_run0 0 0 5 8 (-65054350993799) false = box36653_14_gram475_left := by decide +kernel

private def box36653_14_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram475_run0 0 0 5 8 (-65054350993799) true).map Grid.toRows)
private def box36653_14_gram475_right : Option (Grid 11) := box36653_14_gram475_rightRows.map Grid.ofRows
private theorem box36653_14_gram475_right_eq : splitChild? row36653Orientation.signs box36653_14_gram475_run0 0 0 5 8 (-65054350993799) true = box36653_14_gram475_right := by decide +kernel

private def box36653_14_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram475_left.bind (run row36653Orientation.signs 8 0x10844083438240518241324142314380428654636453658240815380318082508150))).map Grid.toRows)
private def box36653_14_gram476_run0 : Option (Grid 11) := box36653_14_gram476_run0Rows.map Grid.ofRows
private theorem box36653_14_gram476_run0_eq : (box36653_14_gram475_left.bind (run row36653Orientation.signs 8 0x10844083438240518241324142314380428654636453658240815380318082508150)) = box36653_14_gram476_run0 := by decide +kernel

private def box36653_14_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram476_run0.bind (run row36653Orientation.signs 8 0x108440834382405182413241423143804286))).map Grid.toRows)
private def box36653_14_gram476_run8 : Option (Grid 11) := box36653_14_gram476_run8Rows.map Grid.ofRows
private theorem box36653_14_gram476_run8_eq : (box36653_14_gram476_run0.bind (run row36653Orientation.signs 8 0x108440834382405182413241423143804286)) = box36653_14_gram476_run8 := by decide +kernel

private def box36653_14_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram476_run8.bind (run row36653Orientation.signs 1 0x1084))).map Grid.toRows)
private def box36653_14_gram476_run16 : Option (Grid 11) := box36653_14_gram476_run16Rows.map Grid.ofRows
private theorem box36653_14_gram476_run16_eq : (box36653_14_gram476_run8.bind (run row36653Orientation.signs 1 0x1084)) = box36653_14_gram476_run16 := by decide +kernel

private theorem box36653_14_gram476_run : box36653_14_gram475_left.bind (run row36653Orientation.signs 17 0x10844083438240518241324142314380428654636453658240815380318082508150) = box36653_14_gram476_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x10844083438240518241324142314380428654636453658240815380318082508150 box36653_14_gram476_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x108440834382405182413241423143804286 box36653_14_gram476_run8_eq (box36653_14_gram476_run16_eq))

def box36653_14_gram476 : Tree 11 := .close 17 0x10844083438240518241324142314380428654636453658240815380318082508150
private theorem box36653_14_gram476_checked : box36653_14_gram476.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram475_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram476_run (by decide +kernel)

private def box36653_14_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram475_right.bind (run row36653Orientation.signs 8 0x60434382603240324051824132414231438032405420321042866453658240815380318082508150))).map Grid.toRows)
private def box36653_14_gram477_run0 : Option (Grid 11) := box36653_14_gram477_run0Rows.map Grid.ofRows
private theorem box36653_14_gram477_run0_eq : (box36653_14_gram475_right.bind (run row36653Orientation.signs 8 0x60434382603240324051824132414231438032405420321042866453658240815380318082508150)) = box36653_14_gram477_run0 := by decide +kernel

private def box36653_14_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram477_run0.bind (run row36653Orientation.signs 8 0x604343826032403240518241324142314380324054203210))).map Grid.toRows)
private def box36653_14_gram477_run8 : Option (Grid 11) := box36653_14_gram477_run8Rows.map Grid.ofRows
private theorem box36653_14_gram477_run8_eq : (box36653_14_gram477_run0.bind (run row36653Orientation.signs 8 0x604343826032403240518241324142314380324054203210)) = box36653_14_gram477_run8 := by decide +kernel

private def box36653_14_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram477_run8.bind (run row36653Orientation.signs 4 0x6043438260324032))).map Grid.toRows)
private def box36653_14_gram477_run16 : Option (Grid 11) := box36653_14_gram477_run16Rows.map Grid.ofRows
private theorem box36653_14_gram477_run16_eq : (box36653_14_gram477_run8.bind (run row36653Orientation.signs 4 0x6043438260324032)) = box36653_14_gram477_run16 := by decide +kernel

private theorem box36653_14_gram477_run : box36653_14_gram475_right.bind (run row36653Orientation.signs 20 0x60434382603240324051824132414231438032405420321042866453658240815380318082508150) = box36653_14_gram477_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x60434382603240324051824132414231438032405420321042866453658240815380318082508150 box36653_14_gram477_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x604343826032403240518241324142314380324054203210 box36653_14_gram477_run8_eq (box36653_14_gram477_run16_eq))

def box36653_14_gram477 : Tree 11 := .close 20 0x60434382603240324051824132414231438032405420321042866453658240815380318082508150
private theorem box36653_14_gram477_checked : box36653_14_gram477.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram475_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram477_run (by decide +kernel)

def box36653_14_gram475 : Tree 11 := .split 3 0x438040818150 5 8 (-65054350993799) box36653_14_gram476 box36653_14_gram477
private theorem box36653_14_gram475_checked : box36653_14_gram475.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram474_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram475_run box36653_14_gram475_left_eq box36653_14_gram475_right_eq box36653_14_gram476_checked box36653_14_gram477_checked

private def box36653_14_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram474_right.bind (run row36653Orientation.signs 8 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051643161206184603254a164313210a18561846453658253804380318082508150))).map Grid.toRows)
private def box36653_14_gram478_run0 : Option (Grid 11) := box36653_14_gram478_run0Rows.map Grid.ofRows
private theorem box36653_14_gram478_run0_eq : (box36653_14_gram474_right.bind (run row36653Orientation.signs 8 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051643161206184603254a164313210a18561846453658253804380318082508150)) = box36653_14_gram478_run0 := by decide +kernel

private def box36653_14_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram478_run0.bind (run row36653Orientation.signs 8 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051643161206184603254a164313210a185))).map Grid.toRows)
private def box36653_14_gram478_run8 : Option (Grid 11) := box36653_14_gram478_run8Rows.map Grid.ofRows
private theorem box36653_14_gram478_run8_eq : (box36653_14_gram478_run0.bind (run row36653Orientation.signs 8 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051643161206184603254a164313210a185)) = box36653_14_gram478_run8 := by decide +kernel

private def box36653_14_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram478_run8.bind (run row36653Orientation.signs 8 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051))).map Grid.toRows)
private def box36653_14_gram478_run16 : Option (Grid 11) := box36653_14_gram478_run16Rows.map Grid.ofRows
private theorem box36653_14_gram478_run16_eq : (box36653_14_gram478_run8.bind (run row36653Orientation.signs 8 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051)) = box36653_14_gram478_run16 := by decide +kernel

private def box36653_14_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram478_run16.bind (run row36653Orientation.signs 8 0x108440834321428664536582824132414286645365828241428682416431428682414286))).map Grid.toRows)
private def box36653_14_gram478_run24 : Option (Grid 11) := box36653_14_gram478_run24Rows.map Grid.ofRows
private theorem box36653_14_gram478_run24_eq : (box36653_14_gram478_run16.bind (run row36653Orientation.signs 8 0x108440834321428664536582824132414286645365828241428682416431428682414286)) = box36653_14_gram478_run24 := by decide +kernel

private def box36653_14_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram478_run24.bind (run row36653Orientation.signs 8 0x1084408343214286645365828241324142866453))).map Grid.toRows)
private def box36653_14_gram478_run32 : Option (Grid 11) := box36653_14_gram478_run32Rows.map Grid.ofRows
private theorem box36653_14_gram478_run32_eq : (box36653_14_gram478_run24.bind (run row36653Orientation.signs 8 0x1084408343214286645365828241324142866453)) = box36653_14_gram478_run32 := by decide +kernel

private def box36653_14_gram478_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram478_run32.bind (run row36653Orientation.signs 2 0x10844083))).map Grid.toRows)
private def box36653_14_gram478_run40 : Option (Grid 11) := box36653_14_gram478_run40Rows.map Grid.ofRows
private theorem box36653_14_gram478_run40_eq : (box36653_14_gram478_run32.bind (run row36653Orientation.signs 2 0x10844083)) = box36653_14_gram478_run40 := by decide +kernel

private theorem box36653_14_gram478_run : box36653_14_gram474_right.bind (run row36653Orientation.signs 42 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051643161206184603254a164313210a18561846453658253804380318082508150) = box36653_14_gram478_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051643161206184603254a164313210a18561846453658253804380318082508150 box36653_14_gram478_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051643161206184603254a164313210a185 box36653_14_gram478_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051 box36653_14_gram478_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x108440834321428664536582824132414286645365828241428682416431428682414286 box36653_14_gram478_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x1084408343214286645365828241324142866453 box36653_14_gram478_run32_eq (box36653_14_gram478_run40_eq)))))

def box36653_14_gram478 : Tree 11 := .close 42 0x10844083432142866453658282413241428664536582824142868241643142868241428661846431618464314231438061844051643161206184603254a164313210a18561846453658253804380318082508150
private theorem box36653_14_gram478_checked : box36653_14_gram478.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram474_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram478_run (by decide +kernel)

def box36653_14_gram474 : Tree 11 := .split 6 0x425161205310318081502150 0 8 (89710961707705) box36653_14_gram475 box36653_14_gram478
private theorem box36653_14_gram474_checked : box36653_14_gram474.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram470_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram474_run box36653_14_gram474_left_eq box36653_14_gram474_right_eq box36653_14_gram475_checked box36653_14_gram478_checked

def box36653_14_gram470 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram471 box36653_14_gram474
private theorem box36653_14_gram470_checked : box36653_14_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram460_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram470_run box36653_14_gram470_left_eq box36653_14_gram470_right_eq box36653_14_gram471_checked box36653_14_gram474_checked

def box36653_14_gram460 : Tree 11 := .split 0 0x0 5 8 (-77382656350752) box36653_14_gram461 box36653_14_gram470
private theorem box36653_14_gram460_checked : box36653_14_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram440_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram460_run box36653_14_gram460_left_eq box36653_14_gram460_right_eq box36653_14_gram461_checked box36653_14_gram470_checked

def box36653_14_gram440 : Tree 11 := .split 0 0x0 0 8 (77382656350752) box36653_14_gram441 box36653_14_gram460
theorem box36653_14_gram440_checked : box36653_14_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram420_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram440_run box36653_14_gram440_left_eq box36653_14_gram440_right_eq box36653_14_gram441_checked box36653_14_gram460_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
