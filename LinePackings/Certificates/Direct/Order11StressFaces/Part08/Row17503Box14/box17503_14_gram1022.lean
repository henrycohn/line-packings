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
private theorem box17503_14_gram1022_run : box17503_14_gram984_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram984_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram984_right

private def box17503_14_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram984_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1022_left : Option (Grid 11) := box17503_14_gram1022_leftRows.map Grid.ofRows
private theorem box17503_14_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_14_gram984_right 0 0 1 8 (128795131357800) false = box17503_14_gram1022_left := by decide +kernel

private def box17503_14_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram984_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1022_right : Option (Grid 11) := box17503_14_gram1022_rightRows.map Grid.ofRows
private theorem box17503_14_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_14_gram984_right 0 0 1 8 (128795131357800) true = box17503_14_gram1022_right := by decide +kernel

private def box17503_14_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1022_left.bind (run row17503Orientation.signs 4 0xa041408187318031))).map Grid.toRows)
private def box17503_14_gram1023_run0 : Option (Grid 11) := box17503_14_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1023_run0_eq : (box17503_14_gram1022_left.bind (run row17503Orientation.signs 4 0xa041408187318031)) = box17503_14_gram1023_run0 := by decide +kernel

private theorem box17503_14_gram1023_run : box17503_14_gram1022_left.bind (run row17503Orientation.signs 4 0xa041408187318031) = box17503_14_gram1023_run0 :=
  box17503_14_gram1023_run0_eq

private def box17503_14_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1023_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1023_left : Option (Grid 11) := box17503_14_gram1023_leftRows.map Grid.ofRows
private theorem box17503_14_gram1023_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1023_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1023_left := by decide +kernel

private def box17503_14_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1023_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1023_right : Option (Grid 11) := box17503_14_gram1023_rightRows.map Grid.ofRows
private theorem box17503_14_gram1023_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1023_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1023_right := by decide +kernel

private def box17503_14_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1023_left.bind (run row17503Orientation.signs 3 0x408184a1a081))).map Grid.toRows)
private def box17503_14_gram1024_run0 : Option (Grid 11) := box17503_14_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1024_run0_eq : (box17503_14_gram1023_left.bind (run row17503Orientation.signs 3 0x408184a1a081)) = box17503_14_gram1024_run0 := by decide +kernel

private theorem box17503_14_gram1024_run : box17503_14_gram1023_left.bind (run row17503Orientation.signs 3 0x408184a1a081) = box17503_14_gram1024_run0 :=
  box17503_14_gram1024_run0_eq

private def box17503_14_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1024_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1024_left : Option (Grid 11) := box17503_14_gram1024_leftRows.map Grid.ofRows
private theorem box17503_14_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1024_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1024_left := by decide +kernel

private def box17503_14_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1024_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1024_right : Option (Grid 11) := box17503_14_gram1024_rightRows.map Grid.ofRows
private theorem box17503_14_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1024_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1024_right := by decide +kernel

private def box17503_14_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1024_left.bind (run row17503Orientation.signs 8 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a082a5718387a175a174a1a251743075a851a870a887a3a3814381a081408184a0))).map Grid.toRows)
private def box17503_14_gram1025_run0 : Option (Grid 11) := box17503_14_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1025_run0_eq : (box17503_14_gram1024_left.bind (run row17503Orientation.signs 8 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a082a5718387a175a174a1a251743075a851a870a887a3a3814381a081408184a0)) = box17503_14_gram1025_run0 := by decide +kernel

private def box17503_14_gram1025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1025_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a082a5718387a175a174a1a251743075a8))).map Grid.toRows)
private def box17503_14_gram1025_run8 : Option (Grid 11) := box17503_14_gram1025_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1025_run8_eq : (box17503_14_gram1025_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a082a5718387a175a174a1a251743075a8)) = box17503_14_gram1025_run8 := by decide +kernel

private def box17503_14_gram1025_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1025_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a0))).map Grid.toRows)
private def box17503_14_gram1025_run16 : Option (Grid 11) := box17503_14_gram1025_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1025_run16_eq : (box17503_14_gram1025_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a0)) = box17503_14_gram1025_run16 := by decide +kernel

private def box17503_14_gram1025_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1025_run16.bind (run row17503Orientation.signs 8 0x429842a772969276a285728592a1a981))).map Grid.toRows)
private def box17503_14_gram1025_run24 : Option (Grid 11) := box17503_14_gram1025_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1025_run24_eq : (box17503_14_gram1025_run16.bind (run row17503Orientation.signs 8 0x429842a772969276a285728592a1a981)) = box17503_14_gram1025_run24 := by decide +kernel

private theorem box17503_14_gram1025_run : box17503_14_gram1024_left.bind (run row17503Orientation.signs 32 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a082a5718387a175a174a1a251743075a851a870a887a3a3814381a081408184a0) = box17503_14_gram1025_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a082a5718387a175a174a1a251743075a851a870a887a3a3814381a081408184a0 box17503_14_gram1025_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a082a5718387a175a174a1a251743075a8 box17503_14_gram1025_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a0 box17503_14_gram1025_run16_eq (box17503_14_gram1025_run24_eq)))

def box17503_14_gram1025 : Tree 11 := .close 32 0x429842a772969276a285728592a1a981978182a042a021a0a285918484a082a082a5718387a175a174a1a251743075a851a870a887a3a3814381a081408184a0
private theorem box17503_14_gram1025_checked : box17503_14_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1024_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1025_run (by decide +kernel)

private def box17503_14_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1024_right.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a285728575a1a9819781873182a0a0879184718387a1a25184a075a851a870a887a384a1a381a081408184a0))).map Grid.toRows)
private def box17503_14_gram1026_run0 : Option (Grid 11) := box17503_14_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1026_run0_eq : (box17503_14_gram1024_right.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a285728575a1a9819781873182a0a0879184718387a1a25184a075a851a870a887a384a1a381a081408184a0)) = box17503_14_gram1026_run0 := by decide +kernel

private def box17503_14_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1026_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a285728575a1a9819781873182a0a0879184718387a1a25184a075a8))).map Grid.toRows)
private def box17503_14_gram1026_run8 : Option (Grid 11) := box17503_14_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1026_run8_eq : (box17503_14_gram1026_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a285728575a1a9819781873182a0a0879184718387a1a25184a075a8)) = box17503_14_gram1026_run8 := by decide +kernel

private def box17503_14_gram1026_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1026_run8.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a285728575a1a98197818731))).map Grid.toRows)
private def box17503_14_gram1026_run16 : Option (Grid 11) := box17503_14_gram1026_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1026_run16_eq : (box17503_14_gram1026_run8.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321021a99276a285728575a1a98197818731)) = box17503_14_gram1026_run16 := by decide +kernel

private def box17503_14_gram1026_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1026_run16.bind (run row17503Orientation.signs 5 0x92a1a291a92121303210))).map Grid.toRows)
private def box17503_14_gram1026_run24 : Option (Grid 11) := box17503_14_gram1026_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1026_run24_eq : (box17503_14_gram1026_run16.bind (run row17503Orientation.signs 5 0x92a1a291a92121303210)) = box17503_14_gram1026_run24 := by decide +kernel

private theorem box17503_14_gram1026_run : box17503_14_gram1024_right.bind (run row17503Orientation.signs 29 0x92a1a291a9212130321021a99276a285728575a1a9819781873182a0a0879184718387a1a25184a075a851a870a887a384a1a381a081408184a0) = box17503_14_gram1026_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x92a1a291a9212130321021a99276a285728575a1a9819781873182a0a0879184718387a1a25184a075a851a870a887a384a1a381a081408184a0 box17503_14_gram1026_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a291a9212130321021a99276a285728575a1a9819781873182a0a0879184718387a1a25184a075a8 box17503_14_gram1026_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a291a9212130321021a99276a285728575a1a98197818731 box17503_14_gram1026_run16_eq (box17503_14_gram1026_run24_eq)))

def box17503_14_gram1026 : Tree 11 := .close 29 0x92a1a291a9212130321021a99276a285728575a1a9819781873182a0a0879184718387a1a25184a075a851a870a887a384a1a381a081408184a0
private theorem box17503_14_gram1026_checked : box17503_14_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1024_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1026_run (by decide +kernel)

def box17503_14_gram1024 : Tree 11 := .split 3 0x408184a1a081 8 10 (-114367572421611) box17503_14_gram1025 box17503_14_gram1026
private theorem box17503_14_gram1024_checked : box17503_14_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1023_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1024_run box17503_14_gram1024_left_eq box17503_14_gram1024_right_eq box17503_14_gram1025_checked box17503_14_gram1026_checked

private def box17503_14_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1023_right.bind (run row17503Orientation.signs 2 0x51a484a1))).map Grid.toRows)
private def box17503_14_gram1027_run0 : Option (Grid 11) := box17503_14_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1027_run0_eq : (box17503_14_gram1023_right.bind (run row17503Orientation.signs 2 0x51a484a1)) = box17503_14_gram1027_run0 := by decide +kernel

private theorem box17503_14_gram1027_run : box17503_14_gram1023_right.bind (run row17503Orientation.signs 2 0x51a484a1) = box17503_14_gram1027_run0 :=
  box17503_14_gram1027_run0_eq

private def box17503_14_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1027_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1027_left : Option (Grid 11) := box17503_14_gram1027_leftRows.map Grid.ofRows
private theorem box17503_14_gram1027_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1027_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1027_left := by decide +kernel

private def box17503_14_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1027_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1027_right : Option (Grid 11) := box17503_14_gram1027_rightRows.map Grid.ofRows
private theorem box17503_14_gram1027_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1027_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1027_right := by decide +kernel

private def box17503_14_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1027_left.bind (run row17503Orientation.signs 8 0x4098809490a292a19081a94191a2a94121a0a28591a282a021a0a980a2854081904182a0a285918484a082a082a54081a25151a8a081))).map Grid.toRows)
private def box17503_14_gram1028_run0 : Option (Grid 11) := box17503_14_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1028_run0_eq : (box17503_14_gram1027_left.bind (run row17503Orientation.signs 8 0x4098809490a292a19081a94191a2a94121a0a28591a282a021a0a980a2854081904182a0a285918484a082a082a54081a25151a8a081)) = box17503_14_gram1028_run0 := by decide +kernel

private def box17503_14_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1028_run0.bind (run row17503Orientation.signs 8 0x4098809490a292a19081a94191a2a94121a0a28591a282a021a0a980a2854081904182a0a285))).map Grid.toRows)
private def box17503_14_gram1028_run8 : Option (Grid 11) := box17503_14_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1028_run8_eq : (box17503_14_gram1028_run0.bind (run row17503Orientation.signs 8 0x4098809490a292a19081a94191a2a94121a0a28591a282a021a0a980a2854081904182a0a285)) = box17503_14_gram1028_run8 := by decide +kernel

private def box17503_14_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1028_run8.bind (run row17503Orientation.signs 8 0x4098809490a292a19081a94191a2a94121a0a28591a2))).map Grid.toRows)
private def box17503_14_gram1028_run16 : Option (Grid 11) := box17503_14_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1028_run16_eq : (box17503_14_gram1028_run8.bind (run row17503Orientation.signs 8 0x4098809490a292a19081a94191a2a94121a0a28591a2)) = box17503_14_gram1028_run16 := by decide +kernel

private def box17503_14_gram1028_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1028_run16.bind (run row17503Orientation.signs 3 0x4098809490a2))).map Grid.toRows)
private def box17503_14_gram1028_run24 : Option (Grid 11) := box17503_14_gram1028_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1028_run24_eq : (box17503_14_gram1028_run16.bind (run row17503Orientation.signs 3 0x4098809490a2)) = box17503_14_gram1028_run24 := by decide +kernel

private theorem box17503_14_gram1028_run : box17503_14_gram1027_left.bind (run row17503Orientation.signs 27 0x4098809490a292a19081a94191a2a94121a0a28591a282a021a0a980a2854081904182a0a285918484a082a082a54081a25151a8a081) = box17503_14_gram1028_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4098809490a292a19081a94191a2a94121a0a28591a282a021a0a980a2854081904182a0a285918484a082a082a54081a25151a8a081 box17503_14_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4098809490a292a19081a94191a2a94121a0a28591a282a021a0a980a2854081904182a0a285 box17503_14_gram1028_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4098809490a292a19081a94191a2a94121a0a28591a2 box17503_14_gram1028_run16_eq (box17503_14_gram1028_run24_eq)))

def box17503_14_gram1028 : Tree 11 := .close 27 0x4098809490a292a19081a94191a2a94121a0a28591a282a021a0a980a2854081904182a0a285918484a082a082a54081a25151a8a081
private theorem box17503_14_gram1028_checked : box17503_14_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1027_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1028_run (by decide +kernel)

private def box17503_14_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1027_right.bind (run row17503Orientation.signs 8 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1408182a087a575a1a251904184a075a851a850a8918487a384a1a381a0814081))).map Grid.toRows)
private def box17503_14_gram1029_run0 : Option (Grid 11) := box17503_14_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1029_run0_eq : (box17503_14_gram1027_right.bind (run row17503Orientation.signs 8 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1408182a087a575a1a251904184a075a851a850a8918487a384a1a381a0814081)) = box17503_14_gram1029_run0 := by decide +kernel

private def box17503_14_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1029_run0.bind (run row17503Orientation.signs 8 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1408182a087a575a1a251904184a075a8))).map Grid.toRows)
private def box17503_14_gram1029_run8 : Option (Grid 11) := box17503_14_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1029_run8_eq : (box17503_14_gram1029_run0.bind (run row17503Orientation.signs 8 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1408182a087a575a1a251904184a075a8)) = box17503_14_gram1029_run8 := by decide +kernel

private def box17503_14_gram1029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1029_run8.bind (run row17503Orientation.signs 8 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1))).map Grid.toRows)
private def box17503_14_gram1029_run16 : Option (Grid 11) := box17503_14_gram1029_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1029_run16_eq : (box17503_14_gram1029_run8.bind (run row17503Orientation.signs 8 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1)) = box17503_14_gram1029_run16 := by decide +kernel

private def box17503_14_gram1029_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1029_run16.bind (run row17503Orientation.signs 8 0xa940a9209276a28590a2905292a172a1a981978182a021a09580))).map Grid.toRows)
private def box17503_14_gram1029_run24 : Option (Grid 11) := box17503_14_gram1029_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1029_run24_eq : (box17503_14_gram1029_run16.bind (run row17503Orientation.signs 8 0xa940a9209276a28590a2905292a172a1a981978182a021a09580)) = box17503_14_gram1029_run24 := by decide +kernel

private def box17503_14_gram1029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1029_run24.bind (run row17503Orientation.signs 5 0xa940a9209276a28590a2))).map Grid.toRows)
private def box17503_14_gram1029_run32 : Option (Grid 11) := box17503_14_gram1029_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1029_run32_eq : (box17503_14_gram1029_run24.bind (run row17503Orientation.signs 5 0xa940a9209276a28590a2)) = box17503_14_gram1029_run32 := by decide +kernel

private theorem box17503_14_gram1029_run : box17503_14_gram1027_right.bind (run row17503Orientation.signs 37 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1408182a087a575a1a251904184a075a851a850a8918487a384a1a381a0814081) = box17503_14_gram1029_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1408182a087a575a1a251904184a075a851a850a8918487a384a1a381a0814081 box17503_14_gram1029_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1408182a087a575a1a251904184a075a8 box17503_14_gram1029_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1 box17503_14_gram1029_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a9209276a28590a2905292a172a1a981978182a021a09580 box17503_14_gram1029_run24_eq (box17503_14_gram1029_run32_eq))))

def box17503_14_gram1029 : Tree 11 := .close 37 0xa940a9209276a28590a2905292a172a1a981978182a021a09580a2859184908484a082a0a285718387a1408182a087a575a1a251904184a075a851a850a8918487a384a1a381a0814081
private theorem box17503_14_gram1029_checked : box17503_14_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1027_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1029_run (by decide +kernel)

def box17503_14_gram1027 : Tree 11 := .split 2 0x51a484a1 8 10 (-114367572421611) box17503_14_gram1028 box17503_14_gram1029
private theorem box17503_14_gram1027_checked : box17503_14_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1023_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1027_run box17503_14_gram1027_left_eq box17503_14_gram1027_right_eq box17503_14_gram1028_checked box17503_14_gram1029_checked

def box17503_14_gram1023 : Tree 11 := .split 4 0xa041408187318031 1 10 (114367572421611) box17503_14_gram1024 box17503_14_gram1027
private theorem box17503_14_gram1023_checked : box17503_14_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1022_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1023_run box17503_14_gram1023_left_eq box17503_14_gram1023_right_eq box17503_14_gram1024_checked box17503_14_gram1027_checked

private def box17503_14_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1022_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram1030_run0 : Option (Grid 11) := box17503_14_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1030_run0_eq : (box17503_14_gram1022_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram1030_run0 := by decide +kernel

private theorem box17503_14_gram1030_run : box17503_14_gram1022_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram1030_run0 :=
  box17503_14_gram1030_run0_eq

private def box17503_14_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1030_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1030_left : Option (Grid 11) := box17503_14_gram1030_leftRows.map Grid.ofRows
private theorem box17503_14_gram1030_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1030_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1030_left := by decide +kernel

private def box17503_14_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1030_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1030_right : Option (Grid 11) := box17503_14_gram1030_rightRows.map Grid.ofRows
private theorem box17503_14_gram1030_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1030_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1030_right := by decide +kernel

private def box17503_14_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1030_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_14_gram1031_run0 : Option (Grid 11) := box17503_14_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1031_run0_eq : (box17503_14_gram1030_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_14_gram1031_run0 := by decide +kernel

private theorem box17503_14_gram1031_run : box17503_14_gram1030_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_14_gram1031_run0 :=
  box17503_14_gram1031_run0_eq

private def box17503_14_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1031_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1031_left : Option (Grid 11) := box17503_14_gram1031_leftRows.map Grid.ofRows
private theorem box17503_14_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1031_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1031_left := by decide +kernel

private def box17503_14_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1031_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1031_right : Option (Grid 11) := box17503_14_gram1031_rightRows.map Grid.ofRows
private theorem box17503_14_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1031_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1031_right := by decide +kernel

private def box17503_14_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1031_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_14_gram1032_run0 : Option (Grid 11) := box17503_14_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1032_run0_eq : (box17503_14_gram1031_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_14_gram1032_run0 := by decide +kernel

private theorem box17503_14_gram1032_run : box17503_14_gram1031_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_14_gram1032_run0 :=
  box17503_14_gram1032_run0_eq

private def box17503_14_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1032_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1032_left : Option (Grid 11) := box17503_14_gram1032_leftRows.map Grid.ofRows
private theorem box17503_14_gram1032_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1032_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1032_left := by decide +kernel

private def box17503_14_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1032_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1032_right : Option (Grid 11) := box17503_14_gram1032_rightRows.map Grid.ofRows
private theorem box17503_14_gram1032_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1032_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1032_right := by decide +kernel

private def box17503_14_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1032_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a1938143819081a2519031215075a853a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram1033_run0 : Option (Grid 11) := box17503_14_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1033_run0_eq : (box17503_14_gram1032_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a1938143819081a2519031215075a853a851a850a89384918484a1a3814381a0818031)) = box17503_14_gram1033_run0 := by decide +kernel

private def box17503_14_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1033_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a1938143819081a2519031215075a853a851a8))).map Grid.toRows)
private def box17503_14_gram1033_run8 : Option (Grid 11) := box17503_14_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1033_run8_eq : (box17503_14_gram1033_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a1938143819081a2519031215075a853a851a8)) = box17503_14_gram1033_run8 := by decide +kernel

private def box17503_14_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1033_run8.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a19381))).map Grid.toRows)
private def box17503_14_gram1033_run16 : Option (Grid 11) := box17503_14_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1033_run16_eq : (box17503_14_gram1033_run8.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a19381)) = box17503_14_gram1033_run16 := by decide +kernel

private def box17503_14_gram1033_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1033_run16.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a09276a285954397a1))).map Grid.toRows)
private def box17503_14_gram1033_run24 : Option (Grid 11) := box17503_14_gram1033_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1033_run24_eq : (box17503_14_gram1033_run16.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a09276a285954397a1)) = box17503_14_gram1033_run24 := by decide +kernel

private def box17503_14_gram1033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1033_run24.bind (run row17503Orientation.signs 4 0x50a2a09250929582))).map Grid.toRows)
private def box17503_14_gram1033_run32 : Option (Grid 11) := box17503_14_gram1033_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1033_run32_eq : (box17503_14_gram1033_run24.bind (run row17503Orientation.signs 4 0x50a2a09250929582)) = box17503_14_gram1033_run32 := by decide +kernel

private theorem box17503_14_gram1033_run : box17503_14_gram1032_left.bind (run row17503Orientation.signs 36 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a1938143819081a2519031215075a853a851a850a89384918484a1a3814381a0818031) = box17503_14_gram1033_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a1938143819081a2519031215075a853a851a850a89384918484a1a3814381a0818031 box17503_14_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a1938143819081a2519031215075a853a851a8 box17503_14_gram1033_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a19381 box17503_14_gram1033_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x50a2a09250929582905292a182a021a09276a285954397a1 box17503_14_gram1033_run24_eq (box17503_14_gram1033_run32_eq))))

def box17503_14_gram1033 : Tree 11 := .close 36 0x50a2a09250929582905292a182a021a09276a285954397a1725182a021a0a98082a575a154a1938143819081a2519031215075a853a851a850a89384918484a1a3814381a0818031
private theorem box17503_14_gram1033_checked : box17503_14_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1032_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1033_run (by decide +kernel)

private def box17503_14_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1032_right.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a121a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a89184908384a19381a0818031))).map Grid.toRows)
private def box17503_14_gram1034_run0 : Option (Grid 11) := box17503_14_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1034_run0_eq : (box17503_14_gram1032_right.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a121a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a89184908384a19381a0818031)) = box17503_14_gram1034_run0 := by decide +kernel

private def box17503_14_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1034_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a121a0a28582a0a9809084954354a190a1a98143814081a251215053a8))).map Grid.toRows)
private def box17503_14_gram1034_run8 : Option (Grid 11) := box17503_14_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1034_run8_eq : (box17503_14_gram1034_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a121a0a28582a0a9809084954354a190a1a98143814081a251215053a8)) = box17503_14_gram1034_run8 := by decide +kernel

private def box17503_14_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1034_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a121a0a28582a0a98090849543))).map Grid.toRows)
private def box17503_14_gram1034_run16 : Option (Grid 11) := box17503_14_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1034_run16_eq : (box17503_14_gram1034_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a121a0a28582a0a98090849543)) = box17503_14_gram1034_run16 := by decide +kernel

private def box17503_14_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1034_run16.bind (run row17503Orientation.signs 7 0x809490a2a941a0419180409890a2))).map Grid.toRows)
private def box17503_14_gram1034_run24 : Option (Grid 11) := box17503_14_gram1034_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1034_run24_eq : (box17503_14_gram1034_run16.bind (run row17503Orientation.signs 7 0x809490a2a941a0419180409890a2)) = box17503_14_gram1034_run24 := by decide +kernel

private theorem box17503_14_gram1034_run : box17503_14_gram1032_right.bind (run row17503Orientation.signs 31 0x809490a2a941a0419180409890a2905292a121a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a89184908384a19381a0818031) = box17503_14_gram1034_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809490a2a941a0419180409890a2905292a121a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a89184908384a19381a0818031 box17503_14_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2a941a0419180409890a2905292a121a0a28582a0a9809084954354a190a1a98143814081a251215053a8 box17503_14_gram1034_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2a941a0419180409890a2905292a121a0a28582a0a98090849543 box17503_14_gram1034_run16_eq (box17503_14_gram1034_run24_eq)))

def box17503_14_gram1034 : Tree 11 := .close 31 0x809490a2a941a0419180409890a2905292a121a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a89184908384a19381a0818031
private theorem box17503_14_gram1034_checked : box17503_14_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1032_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1034_run (by decide +kernel)

def box17503_14_gram1032 : Tree 11 := .split 1 0x84a1 1 8 (140773561118213) box17503_14_gram1033 box17503_14_gram1034
private theorem box17503_14_gram1032_checked : box17503_14_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1031_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1032_run box17503_14_gram1032_left_eq box17503_14_gram1032_right_eq box17503_14_gram1033_checked box17503_14_gram1034_checked

private def box17503_14_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1031_right.bind (run row17503Orientation.signs 8 0x53a8927672a121a0a28582a0a28582a0a28582a0a28582a054a1a25151a884a1a081))).map Grid.toRows)
private def box17503_14_gram1035_run0 : Option (Grid 11) := box17503_14_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1035_run0_eq : (box17503_14_gram1031_right.bind (run row17503Orientation.signs 8 0x53a8927672a121a0a28582a0a28582a0a28582a0a28582a054a1a25151a884a1a081)) = box17503_14_gram1035_run0 := by decide +kernel

private def box17503_14_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1035_run0.bind (run row17503Orientation.signs 8 0x53a8927672a121a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1035_run8 : Option (Grid 11) := box17503_14_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1035_run8_eq : (box17503_14_gram1035_run0.bind (run row17503Orientation.signs 8 0x53a8927672a121a0a28582a0a28582a0a285)) = box17503_14_gram1035_run8 := by decide +kernel

private def box17503_14_gram1035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1035_run8.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_14_gram1035_run16 : Option (Grid 11) := box17503_14_gram1035_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1035_run16_eq : (box17503_14_gram1035_run8.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_14_gram1035_run16 := by decide +kernel

private theorem box17503_14_gram1035_run : box17503_14_gram1031_right.bind (run row17503Orientation.signs 17 0x53a8927672a121a0a28582a0a28582a0a28582a0a28582a054a1a25151a884a1a081) = box17503_14_gram1035_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x53a8927672a121a0a28582a0a28582a0a28582a0a28582a054a1a25151a884a1a081 box17503_14_gram1035_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x53a8927672a121a0a28582a0a28582a0a285 box17503_14_gram1035_run8_eq (box17503_14_gram1035_run16_eq))

private def box17503_14_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1035_run16 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1035_left : Option (Grid 11) := box17503_14_gram1035_leftRows.map Grid.ofRows
private theorem box17503_14_gram1035_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1035_run16 0 0 1 8 (140773561118213) false = box17503_14_gram1035_left := by decide +kernel

private def box17503_14_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1035_run16 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1035_right : Option (Grid 11) := box17503_14_gram1035_rightRows.map Grid.ofRows
private theorem box17503_14_gram1035_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1035_run16 0 0 1 8 (140773561118213) true = box17503_14_gram1035_right := by decide +kernel

private def box17503_14_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1035_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98150a8918484a1a08140818031))).map Grid.toRows)
private def box17503_14_gram1036_run0 : Option (Grid 11) := box17503_14_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1036_run0_eq : (box17503_14_gram1035_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98150a8918484a1a08140818031)) = box17503_14_gram1036_run0 := by decide +kernel

private def box17503_14_gram1036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1036_run0.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_14_gram1036_run8 : Option (Grid 11) := box17503_14_gram1036_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1036_run8_eq : (box17503_14_gram1036_run0.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_14_gram1036_run8 := by decide +kernel

private theorem box17503_14_gram1036_run : box17503_14_gram1035_left.bind (run row17503Orientation.signs 11 0x809490a2905292a1a98150a8918484a1a08140818031) = box17503_14_gram1036_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a98150a8918484a1a08140818031 box17503_14_gram1036_run0_eq (box17503_14_gram1036_run8_eq)

def box17503_14_gram1036 : Tree 11 := .close 11 0x809490a2905292a1a98150a8918484a1a08140818031
private theorem box17503_14_gram1036_checked : box17503_14_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1035_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1036_run (by decide +kernel)

private def box17503_14_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1035_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9814081903121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram1037_run0 : Option (Grid 11) := box17503_14_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1037_run0_eq : (box17503_14_gram1035_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9814081903121a050a89184954384a193814381a0818031)) = box17503_14_gram1037_run0 := by decide +kernel

private def box17503_14_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1037_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9814081903121a0))).map Grid.toRows)
private def box17503_14_gram1037_run8 : Option (Grid 11) := box17503_14_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1037_run8_eq : (box17503_14_gram1037_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9814081903121a0)) = box17503_14_gram1037_run8 := by decide +kernel

private theorem box17503_14_gram1037_run : box17503_14_gram1035_right.bind (run row17503Orientation.signs 16 0x409890a2905292a1a9814081903121a050a89184954384a193814381a0818031) = box17503_14_gram1037_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x409890a2905292a1a9814081903121a050a89184954384a193814381a0818031 box17503_14_gram1037_run0_eq (box17503_14_gram1037_run8_eq)

def box17503_14_gram1037 : Tree 11 := .close 16 0x409890a2905292a1a9814081903121a050a89184954384a193814381a0818031
private theorem box17503_14_gram1037_checked : box17503_14_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1035_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1037_run (by decide +kernel)

def box17503_14_gram1035 : Tree 11 := .split 17 0x53a8927672a121a0a28582a0a28582a0a28582a0a28582a054a1a25151a884a1a081 1 8 (140773561118213) box17503_14_gram1036 box17503_14_gram1037
private theorem box17503_14_gram1035_checked : box17503_14_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1031_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1035_run box17503_14_gram1035_left_eq box17503_14_gram1035_right_eq box17503_14_gram1036_checked box17503_14_gram1037_checked

def box17503_14_gram1031 : Tree 11 := .split 2 0xa031a381 8 10 (-114367572421611) box17503_14_gram1032 box17503_14_gram1035
private theorem box17503_14_gram1031_checked : box17503_14_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1030_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1031_run box17503_14_gram1031_left_eq box17503_14_gram1031_right_eq box17503_14_gram1032_checked box17503_14_gram1035_checked

private def box17503_14_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1030_right.bind (run row17503Orientation.signs 6 0xa0419381408191a451a484a1))).map Grid.toRows)
private def box17503_14_gram1038_run0 : Option (Grid 11) := box17503_14_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1038_run0_eq : (box17503_14_gram1030_right.bind (run row17503Orientation.signs 6 0xa0419381408191a451a484a1)) = box17503_14_gram1038_run0 := by decide +kernel

private theorem box17503_14_gram1038_run : box17503_14_gram1030_right.bind (run row17503Orientation.signs 6 0xa0419381408191a451a484a1) = box17503_14_gram1038_run0 :=
  box17503_14_gram1038_run0_eq

private def box17503_14_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1038_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1038_left : Option (Grid 11) := box17503_14_gram1038_leftRows.map Grid.ofRows
private theorem box17503_14_gram1038_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1038_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1038_left := by decide +kernel

private def box17503_14_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1038_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1038_right : Option (Grid 11) := box17503_14_gram1038_rightRows.map Grid.ofRows
private theorem box17503_14_gram1038_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1038_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1038_right := by decide +kernel

private def box17503_14_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1038_left.bind (run row17503Orientation.signs 3 0x903191a8a285))).map Grid.toRows)
private def box17503_14_gram1039_run0 : Option (Grid 11) := box17503_14_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1039_run0_eq : (box17503_14_gram1038_left.bind (run row17503Orientation.signs 3 0x903191a8a285)) = box17503_14_gram1039_run0 := by decide +kernel

private theorem box17503_14_gram1039_run : box17503_14_gram1038_left.bind (run row17503Orientation.signs 3 0x903191a8a285) = box17503_14_gram1039_run0 :=
  box17503_14_gram1039_run0_eq

private def box17503_14_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1039_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1039_left : Option (Grid 11) := box17503_14_gram1039_leftRows.map Grid.ofRows
private theorem box17503_14_gram1039_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1039_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1039_left := by decide +kernel

private def box17503_14_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1039_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1039_right : Option (Grid 11) := box17503_14_gram1039_rightRows.map Grid.ofRows
private theorem box17503_14_gram1039_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1039_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1039_right := by decide +kernel

private def box17503_14_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1039_left.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0a980a2859084408182a0958050a8908484a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram1040_run0 : Option (Grid 11) := box17503_14_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1040_run0_eq : (box17503_14_gram1039_left.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0a980a2859084408182a0958050a8908484a190a1a981a0818031)) = box17503_14_gram1040_run0 := by decide +kernel

private def box17503_14_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1040_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0a980a2859084408182a0))).map Grid.toRows)
private def box17503_14_gram1040_run8 : Option (Grid 11) := box17503_14_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1040_run8_eq : (box17503_14_gram1040_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0a980a2859084408182a0)) = box17503_14_gram1040_run8 := by decide +kernel

private def box17503_14_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1040_run8.bind (run row17503Orientation.signs 6 0xa8408410409890a2905292a1))).map Grid.toRows)
private def box17503_14_gram1040_run16 : Option (Grid 11) := box17503_14_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1040_run16_eq : (box17503_14_gram1040_run8.bind (run row17503Orientation.signs 6 0xa8408410409890a2905292a1)) = box17503_14_gram1040_run16 := by decide +kernel

private theorem box17503_14_gram1040_run : box17503_14_gram1039_left.bind (run row17503Orientation.signs 22 0xa8408410409890a2905292a121a0a28582a0a980a2859084408182a0958050a8908484a190a1a981a0818031) = box17503_14_gram1040_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa8408410409890a2905292a121a0a28582a0a980a2859084408182a0958050a8908484a190a1a981a0818031 box17503_14_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa8408410409890a2905292a121a0a28582a0a980a2859084408182a0 box17503_14_gram1040_run8_eq (box17503_14_gram1040_run16_eq))

def box17503_14_gram1040 : Tree 11 := .close 22 0xa8408410409890a2905292a121a0a28582a0a980a2859084408182a0958050a8908484a190a1a981a0818031
private theorem box17503_14_gram1040_checked : box17503_14_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1039_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1040_run (by decide +kernel)

private def box17503_14_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1039_right.bind (run row17503Orientation.signs 8 0x87a5a28575a182a0a285718382a04381a25175a853a851a887a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram1041_run0 : Option (Grid 11) := box17503_14_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1041_run0_eq : (box17503_14_gram1039_right.bind (run row17503Orientation.signs 8 0x87a5a28575a182a0a285718382a04381a25175a853a851a887a190a1a981a381a0818031)) = box17503_14_gram1041_run0 := by decide +kernel

private def box17503_14_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1041_run0.bind (run row17503Orientation.signs 8 0x87a5a28575a182a0a285718382a04381a25175a8))).map Grid.toRows)
private def box17503_14_gram1041_run8 : Option (Grid 11) := box17503_14_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1041_run8_eq : (box17503_14_gram1041_run0.bind (run row17503Orientation.signs 8 0x87a5a28575a182a0a285718382a04381a25175a8)) = box17503_14_gram1041_run8 := by decide +kernel

private def box17503_14_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1041_run8.bind (run row17503Orientation.signs 2 0x87a5a285))).map Grid.toRows)
private def box17503_14_gram1041_run16 : Option (Grid 11) := box17503_14_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1041_run16_eq : (box17503_14_gram1041_run8.bind (run row17503Orientation.signs 2 0x87a5a285)) = box17503_14_gram1041_run16 := by decide +kernel

private theorem box17503_14_gram1041_run : box17503_14_gram1039_right.bind (run row17503Orientation.signs 18 0x87a5a28575a182a0a285718382a04381a25175a853a851a887a190a1a981a381a0818031) = box17503_14_gram1041_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x87a5a28575a182a0a285718382a04381a25175a853a851a887a190a1a981a381a0818031 box17503_14_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x87a5a28575a182a0a285718382a04381a25175a8 box17503_14_gram1041_run8_eq (box17503_14_gram1041_run16_eq))

private def box17503_14_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1041_run16 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1041_left : Option (Grid 11) := box17503_14_gram1041_leftRows.map Grid.ofRows
private theorem box17503_14_gram1041_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1041_run16 0 0 1 10 (120531725100087) false = box17503_14_gram1041_left := by decide +kernel

private def box17503_14_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1041_run16 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1041_right : Option (Grid 11) := box17503_14_gram1041_rightRows.map Grid.ofRows
private theorem box17503_14_gram1041_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1041_run16 0 0 1 10 (120531725100087) true = box17503_14_gram1041_right := by decide +kernel

private def box17503_14_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1041_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381725182a021a0a98053a851a89184908487a3954375a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1042_run0 : Option (Grid 11) := box17503_14_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1042_run0_eq : (box17503_14_gram1041_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381725182a021a0a98053a851a89184908487a3954375a184a154a140a1a381a081)) = box17503_14_gram1042_run0 := by decide +kernel

private def box17503_14_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1042_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381725182a021a0a98053a851a891849084))).map Grid.toRows)
private def box17503_14_gram1042_run8 : Option (Grid 11) := box17503_14_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1042_run8_eq : (box17503_14_gram1042_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381725182a021a0a98053a851a891849084)) = box17503_14_gram1042_run8 := by decide +kernel

private def box17503_14_gram1042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1042_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381))).map Grid.toRows)
private def box17503_14_gram1042_run16 : Option (Grid 11) := box17503_14_gram1042_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1042_run16_eq : (box17503_14_gram1042_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381)) = box17503_14_gram1042_run16 := by decide +kernel

private def box17503_14_gram1042_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1042_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121a0321072969276a285))).map Grid.toRows)
private def box17503_14_gram1042_run24 : Option (Grid 11) := box17503_14_gram1042_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1042_run24_eq : (box17503_14_gram1042_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a172a121a0321072969276a285)) = box17503_14_gram1042_run24 := by decide +kernel

private def box17503_14_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1042_run24.bind (run row17503Orientation.signs 5 0x21766194645391a26592))).map Grid.toRows)
private def box17503_14_gram1042_run32 : Option (Grid 11) := box17503_14_gram1042_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1042_run32_eq : (box17503_14_gram1042_run24.bind (run row17503Orientation.signs 5 0x21766194645391a26592)) = box17503_14_gram1042_run32 := by decide +kernel

private theorem box17503_14_gram1042_run : box17503_14_gram1041_left.bind (run row17503Orientation.signs 37 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381725182a021a0a98053a851a89184908487a3954375a184a154a140a1a381a081) = box17503_14_gram1042_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381725182a021a0a98053a851a89184908487a3954375a184a154a140a1a381a081 box17503_14_gram1042_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381725182a021a0a98053a851a891849084 box17503_14_gram1042_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381 box17503_14_gram1042_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21766194645391a26592637292a172a121a0321072969276a285 box17503_14_gram1042_run24_eq (box17503_14_gram1042_run32_eq))))

def box17503_14_gram1042 : Tree 11 := .close 37 0x21766194645391a26592637292a172a121a0321072969276a28571839762615297a187a154a192a14381725182a021a0a98053a851a89184908487a3954375a184a154a140a1a381a081
private theorem box17503_14_gram1042_checked : box17503_14_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1041_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1042_run (by decide +kernel)

private def box17503_14_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1041_right.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a190817251a94182a021a091a851a850a891a487a37183954387a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram1043_run0 : Option (Grid 11) := box17503_14_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1043_run0_eq : (box17503_14_gram1041_right.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a190817251a94182a021a091a851a850a891a487a37183954387a154a1a381a081)) = box17503_14_gram1043_run0 := by decide +kernel

private def box17503_14_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1043_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a190817251a94182a021a091a851a850a8))).map Grid.toRows)
private def box17503_14_gram1043_run8 : Option (Grid 11) := box17503_14_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1043_run8_eq : (box17503_14_gram1043_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a190817251a94182a021a091a851a850a8)) = box17503_14_gram1043_run8 := by decide +kernel

private def box17503_14_gram1043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1043_run8.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a1))).map Grid.toRows)
private def box17503_14_gram1043_run16 : Option (Grid 11) := box17503_14_gram1043_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1043_run16_eq : (box17503_14_gram1043_run8.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a1)) = box17503_14_gram1043_run16 := by decide +kernel

private def box17503_14_gram1043_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1043_run16.bind (run row17503Orientation.signs 7 0xa941a9219180a92021a921a77296))).map Grid.toRows)
private def box17503_14_gram1043_run24 : Option (Grid 11) := box17503_14_gram1043_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1043_run24_eq : (box17503_14_gram1043_run16.bind (run row17503Orientation.signs 7 0xa941a9219180a92021a921a77296)) = box17503_14_gram1043_run24 := by decide +kernel

private theorem box17503_14_gram1043_run : box17503_14_gram1041_right.bind (run row17503Orientation.signs 31 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a190817251a94182a021a091a851a850a891a487a37183954387a154a1a381a081) = box17503_14_gram1043_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a190817251a94182a021a091a851a850a891a487a37183954387a154a1a381a081 box17503_14_gram1043_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a190817251a94182a021a091a851a850a8 box17503_14_gram1043_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a1 box17503_14_gram1043_run16_eq (box17503_14_gram1043_run24_eq)))

def box17503_14_gram1043 : Tree 11 := .close 31 0xa941a9219180a92021a921a772969276a28571839762905297a187a192a190817251a94182a021a091a851a850a891a487a37183954387a154a1a381a081
private theorem box17503_14_gram1043_checked : box17503_14_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1041_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1043_run (by decide +kernel)

def box17503_14_gram1041 : Tree 11 := .split 18 0x87a5a28575a182a0a285718382a04381a25175a853a851a887a190a1a981a381a0818031 1 10 (120531725100087) box17503_14_gram1042 box17503_14_gram1043
private theorem box17503_14_gram1041_checked : box17503_14_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1039_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1041_run box17503_14_gram1041_left_eq box17503_14_gram1041_right_eq box17503_14_gram1042_checked box17503_14_gram1043_checked

def box17503_14_gram1039 : Tree 11 := .split 3 0x903191a8a285 1 8 (140773561118213) box17503_14_gram1040 box17503_14_gram1041
private theorem box17503_14_gram1039_checked : box17503_14_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1038_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1039_run box17503_14_gram1039_left_eq box17503_14_gram1039_right_eq box17503_14_gram1040_checked box17503_14_gram1041_checked

private def box17503_14_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1038_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285903182a09381a25191a851a884a1a081))).map Grid.toRows)
private def box17503_14_gram1044_run0 : Option (Grid 11) := box17503_14_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1044_run0_eq : (box17503_14_gram1038_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285903182a09381a25191a851a884a1a081)) = box17503_14_gram1044_run0 := by decide +kernel

private def box17503_14_gram1044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1044_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1044_run8 : Option (Grid 11) := box17503_14_gram1044_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1044_run8_eq : (box17503_14_gram1044_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_14_gram1044_run8 := by decide +kernel

private def box17503_14_gram1044_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1044_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1044_run16 : Option (Grid 11) := box17503_14_gram1044_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1044_run16_eq : (box17503_14_gram1044_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_14_gram1044_run16 := by decide +kernel

private theorem box17503_14_gram1044_run : box17503_14_gram1038_right.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285903182a09381a25191a851a884a1a081) = box17503_14_gram1044_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285903182a09381a25191a851a884a1a081 box17503_14_gram1044_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_14_gram1044_run8_eq (box17503_14_gram1044_run16_eq))

private def box17503_14_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1044_run16 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1044_left : Option (Grid 11) := box17503_14_gram1044_leftRows.map Grid.ofRows
private theorem box17503_14_gram1044_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1044_run16 0 0 1 8 (140773561118213) false = box17503_14_gram1044_left := by decide +kernel

private def box17503_14_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1044_run16 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1044_right : Option (Grid 11) := box17503_14_gram1044_rightRows.map Grid.ofRows
private theorem box17503_14_gram1044_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1044_run16 0 0 1 8 (140773561118213) true = box17503_14_gram1044_right := by decide +kernel

private def box17503_14_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1044_left.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a1908182a021a0a980958050a891849084908384a19381a08140818031))).map Grid.toRows)
private def box17503_14_gram1045_run0 : Option (Grid 11) := box17503_14_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1045_run0_eq : (box17503_14_gram1044_left.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a1908182a021a0a980958050a891849084908384a19381a08140818031)) = box17503_14_gram1045_run0 := by decide +kernel

private def box17503_14_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1045_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a1908182a021a0a980958050a8))).map Grid.toRows)
private def box17503_14_gram1045_run8 : Option (Grid 11) := box17503_14_gram1045_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1045_run8_eq : (box17503_14_gram1045_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a1908182a021a0a980958050a8)) = box17503_14_gram1045_run8 := by decide +kernel

private def box17503_14_gram1045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1045_run8.bind (run row17503Orientation.signs 5 0xa9419180a920a28590a2))).map Grid.toRows)
private def box17503_14_gram1045_run16 : Option (Grid 11) := box17503_14_gram1045_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1045_run16_eq : (box17503_14_gram1045_run8.bind (run row17503Orientation.signs 5 0xa9419180a920a28590a2)) = box17503_14_gram1045_run16 := by decide +kernel

private theorem box17503_14_gram1045_run : box17503_14_gram1044_left.bind (run row17503Orientation.signs 21 0xa9419180a920a28590a2905292a1908182a021a0a980958050a891849084908384a19381a08140818031) = box17503_14_gram1045_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa9419180a920a28590a2905292a1908182a021a0a980958050a891849084908384a19381a08140818031 box17503_14_gram1045_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa9419180a920a28590a2905292a1908182a021a0a980958050a8 box17503_14_gram1045_run8_eq (box17503_14_gram1045_run16_eq))

def box17503_14_gram1045 : Tree 11 := .close 21 0xa9419180a920a28590a2905292a1908182a021a0a980958050a891849084908384a19381a08140818031
private theorem box17503_14_gram1045_checked : box17503_14_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1044_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1045_run (by decide +kernel)

private def box17503_14_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1044_right.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180905292a121a0a980a285954354a1938143819081408182a053a891a850a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram1046_run0 : Option (Grid 11) := box17503_14_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1046_run0_eq : (box17503_14_gram1044_right.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180905292a121a0a980a285954354a1938143819081408182a053a891a850a8918484a190a1a981a0818031)) = box17503_14_gram1046_run0 := by decide +kernel

private def box17503_14_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1046_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180905292a121a0a980a285954354a1938143819081408182a053a8))).map Grid.toRows)
private def box17503_14_gram1046_run8 : Option (Grid 11) := box17503_14_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1046_run8_eq : (box17503_14_gram1046_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180905292a121a0a980a285954354a1938143819081408182a053a8)) = box17503_14_gram1046_run8 := by decide +kernel

private def box17503_14_gram1046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1046_run8.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180905292a121a0a980a285))).map Grid.toRows)
private def box17503_14_gram1046_run16 : Option (Grid 11) := box17503_14_gram1046_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1046_run16_eq : (box17503_14_gram1046_run8.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180905292a121a0a980a285)) = box17503_14_gram1046_run16 := by decide +kernel

private def box17503_14_gram1046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1046_run16.bind (run row17503Orientation.signs 3 0x841040988094))).map Grid.toRows)
private def box17503_14_gram1046_run24 : Option (Grid 11) := box17503_14_gram1046_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1046_run24_eq : (box17503_14_gram1046_run16.bind (run row17503Orientation.signs 3 0x841040988094)) = box17503_14_gram1046_run24 := by decide +kernel

private theorem box17503_14_gram1046_run : box17503_14_gram1044_right.bind (run row17503Orientation.signs 27 0x84104098809490a2a9419180905292a121a0a980a285954354a1938143819081408182a053a891a850a8918484a190a1a981a0818031) = box17503_14_gram1046_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x84104098809490a2a9419180905292a121a0a980a285954354a1938143819081408182a053a891a850a8918484a190a1a981a0818031 box17503_14_gram1046_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x84104098809490a2a9419180905292a121a0a980a285954354a1938143819081408182a053a8 box17503_14_gram1046_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098809490a2a9419180905292a121a0a980a285 box17503_14_gram1046_run16_eq (box17503_14_gram1046_run24_eq)))

def box17503_14_gram1046 : Tree 11 := .close 27 0x84104098809490a2a9419180905292a121a0a980a285954354a1938143819081408182a053a891a850a8918484a190a1a981a0818031
private theorem box17503_14_gram1046_checked : box17503_14_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1044_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1046_run (by decide +kernel)

def box17503_14_gram1044 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285903182a09381a25191a851a884a1a081 1 8 (140773561118213) box17503_14_gram1045 box17503_14_gram1046
private theorem box17503_14_gram1044_checked : box17503_14_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1038_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1044_run box17503_14_gram1044_left_eq box17503_14_gram1044_right_eq box17503_14_gram1045_checked box17503_14_gram1046_checked

def box17503_14_gram1038 : Tree 11 := .split 6 0xa0419381408191a451a484a1 8 10 (-114367572421611) box17503_14_gram1039 box17503_14_gram1044
private theorem box17503_14_gram1038_checked : box17503_14_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1030_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1038_run box17503_14_gram1038_left_eq box17503_14_gram1038_right_eq box17503_14_gram1039_checked box17503_14_gram1044_checked

def box17503_14_gram1030 : Tree 11 := .split 1 0x8031 1 10 (114367572421611) box17503_14_gram1031 box17503_14_gram1038
private theorem box17503_14_gram1030_checked : box17503_14_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1022_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1030_run box17503_14_gram1030_left_eq box17503_14_gram1030_right_eq box17503_14_gram1031_checked box17503_14_gram1038_checked

def box17503_14_gram1022 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram1023 box17503_14_gram1030
theorem box17503_14_gram1022_checked : box17503_14_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram984_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1022_run box17503_14_gram1022_left_eq box17503_14_gram1022_right_eq box17503_14_gram1023_checked box17503_14_gram1030_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
