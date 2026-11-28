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
private theorem box17503_5_gram839_run : box17503_5_gram811_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram811_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram811_right

private def box17503_5_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram811_right 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram839_left : Option (Grid 11) := box17503_5_gram839_leftRows.map Grid.ofRows
private theorem box17503_5_gram839_left_eq : splitChild? row17503Orientation.signs box17503_5_gram811_right 0 0 1 8 (172069478299726) false = box17503_5_gram839_left := by decide +kernel

private def box17503_5_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram811_right 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram839_right : Option (Grid 11) := box17503_5_gram839_rightRows.map Grid.ofRows
private theorem box17503_5_gram839_right_eq : splitChild? row17503Orientation.signs box17503_5_gram811_right 0 0 1 8 (172069478299726) true = box17503_5_gram839_right := by decide +kernel

private def box17503_5_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram839_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_5_gram840_run0 : Option (Grid 11) := box17503_5_gram840_run0Rows.map Grid.ofRows
private theorem box17503_5_gram840_run0_eq : (box17503_5_gram839_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_5_gram840_run0 := by decide +kernel

private theorem box17503_5_gram840_run : box17503_5_gram839_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_5_gram840_run0 :=
  box17503_5_gram840_run0_eq

private def box17503_5_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram840_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram840_left : Option (Grid 11) := box17503_5_gram840_leftRows.map Grid.ofRows
private theorem box17503_5_gram840_left_eq : splitChild? row17503Orientation.signs box17503_5_gram840_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram840_left := by decide +kernel

private def box17503_5_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram840_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram840_right : Option (Grid 11) := box17503_5_gram840_rightRows.map Grid.ofRows
private theorem box17503_5_gram840_right_eq : splitChild? row17503Orientation.signs box17503_5_gram840_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram840_right := by decide +kernel

private def box17503_5_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram840_left.bind (run row17503Orientation.signs 8 0x97819183938121a0a285918382a0a28582a0a28582a0a08771a487a1745187a575a154a1a25175a851a887a3))).map Grid.toRows)
private def box17503_5_gram841_run0 : Option (Grid 11) := box17503_5_gram841_run0Rows.map Grid.ofRows
private theorem box17503_5_gram841_run0_eq : (box17503_5_gram840_left.bind (run row17503Orientation.signs 8 0x97819183938121a0a285918382a0a28582a0a28582a0a08771a487a1745187a575a154a1a25175a851a887a3)) = box17503_5_gram841_run0 := by decide +kernel

private def box17503_5_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram841_run0.bind (run row17503Orientation.signs 8 0x97819183938121a0a285918382a0a28582a0a28582a0a08771a487a1))).map Grid.toRows)
private def box17503_5_gram841_run8 : Option (Grid 11) := box17503_5_gram841_run8Rows.map Grid.ofRows
private theorem box17503_5_gram841_run8_eq : (box17503_5_gram841_run0.bind (run row17503Orientation.signs 8 0x97819183938121a0a285918382a0a28582a0a28582a0a08771a487a1)) = box17503_5_gram841_run8 := by decide +kernel

private def box17503_5_gram841_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram841_run8.bind (run row17503Orientation.signs 6 0x97819183938121a0a2859183))).map Grid.toRows)
private def box17503_5_gram841_run16 : Option (Grid 11) := box17503_5_gram841_run16Rows.map Grid.ofRows
private theorem box17503_5_gram841_run16_eq : (box17503_5_gram841_run8.bind (run row17503Orientation.signs 6 0x97819183938121a0a2859183)) = box17503_5_gram841_run16 := by decide +kernel

private theorem box17503_5_gram841_run : box17503_5_gram840_left.bind (run row17503Orientation.signs 22 0x97819183938121a0a285918382a0a28582a0a28582a0a08771a487a1745187a575a154a1a25175a851a887a3) = box17503_5_gram841_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x97819183938121a0a285918382a0a28582a0a28582a0a08771a487a1745187a575a154a1a25175a851a887a3 box17503_5_gram841_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x97819183938121a0a285918382a0a28582a0a28582a0a08771a487a1 box17503_5_gram841_run8_eq (box17503_5_gram841_run16_eq))

private def box17503_5_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram841_run16 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram841_left : Option (Grid 11) := box17503_5_gram841_leftRows.map Grid.ofRows
private theorem box17503_5_gram841_left_eq : splitChild? row17503Orientation.signs box17503_5_gram841_run16 0 0 1 10 (107421595418691) false = box17503_5_gram841_left := by decide +kernel

private def box17503_5_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram841_run16 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram841_right : Option (Grid 11) := box17503_5_gram841_rightRows.map Grid.ofRows
private theorem box17503_5_gram841_right_eq : splitChild? row17503Orientation.signs box17503_5_gram841_run16 0 0 1 10 (107421595418691) true = box17503_5_gram841_right := by decide +kernel

private def box17503_5_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram841_left.bind (run row17503Orientation.signs 8 0x905295a192a190a19041a92150a8a08792769184a97487a184a174a172a140a1a081))).map Grid.toRows)
private def box17503_5_gram842_run0 : Option (Grid 11) := box17503_5_gram842_run0Rows.map Grid.ofRows
private theorem box17503_5_gram842_run0_eq : (box17503_5_gram841_left.bind (run row17503Orientation.signs 8 0x905295a192a190a19041a92150a8a08792769184a97487a184a174a172a140a1a081)) = box17503_5_gram842_run0 := by decide +kernel

private def box17503_5_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram842_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a19041a92150a8a0879276))).map Grid.toRows)
private def box17503_5_gram842_run8 : Option (Grid 11) := box17503_5_gram842_run8Rows.map Grid.ofRows
private theorem box17503_5_gram842_run8_eq : (box17503_5_gram842_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a19041a92150a8a0879276)) = box17503_5_gram842_run8 := by decide +kernel

private def box17503_5_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram842_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_5_gram842_run16 : Option (Grid 11) := box17503_5_gram842_run16Rows.map Grid.ofRows
private theorem box17503_5_gram842_run16_eq : (box17503_5_gram842_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_5_gram842_run16 := by decide +kernel

private theorem box17503_5_gram842_run : box17503_5_gram841_left.bind (run row17503Orientation.signs 17 0x905295a192a190a19041a92150a8a08792769184a97487a184a174a172a140a1a081) = box17503_5_gram842_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905295a192a190a19041a92150a8a08792769184a97487a184a174a172a140a1a081 box17503_5_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a192a190a19041a92150a8a0879276 box17503_5_gram842_run8_eq (box17503_5_gram842_run16_eq))

def box17503_5_gram842 : Tree 11 := .close 17 0x905295a192a190a19041a92150a8a08792769184a97487a184a174a172a140a1a081
private theorem box17503_5_gram842_checked : box17503_5_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram842_run (by decide +kernel)

private def box17503_5_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram841_right.bind (run row17503Orientation.signs 8 0xa19491a2a92192769184a97484a174a172a1))).map Grid.toRows)
private def box17503_5_gram843_run0 : Option (Grid 11) := box17503_5_gram843_run0Rows.map Grid.ofRows
private theorem box17503_5_gram843_run0_eq : (box17503_5_gram841_right.bind (run row17503Orientation.signs 8 0xa19491a2a92192769184a97484a174a172a1)) = box17503_5_gram843_run0 := by decide +kernel

private def box17503_5_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram843_run0.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_5_gram843_run8 : Option (Grid 11) := box17503_5_gram843_run8Rows.map Grid.ofRows
private theorem box17503_5_gram843_run8_eq : (box17503_5_gram843_run0.bind (run row17503Orientation.signs 1 0xa194)) = box17503_5_gram843_run8 := by decide +kernel

private theorem box17503_5_gram843_run : box17503_5_gram841_right.bind (run row17503Orientation.signs 9 0xa19491a2a92192769184a97484a174a172a1) = box17503_5_gram843_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa19491a2a92192769184a97484a174a172a1 box17503_5_gram843_run0_eq (box17503_5_gram843_run8_eq)

def box17503_5_gram843 : Tree 11 := .close 9 0xa19491a2a92192769184a97484a174a172a1
private theorem box17503_5_gram843_checked : box17503_5_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram841_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram843_run (by decide +kernel)

def box17503_5_gram841 : Tree 11 := .split 22 0x97819183938121a0a285918382a0a28582a0a28582a0a08771a487a1745187a575a154a1a25175a851a887a3 1 10 (107421595418691) box17503_5_gram842 box17503_5_gram843
private theorem box17503_5_gram841_checked : box17503_5_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram840_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram841_run box17503_5_gram841_left_eq box17503_5_gram841_right_eq box17503_5_gram842_checked box17503_5_gram843_checked

private def box17503_5_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram840_right.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a2857285a97474a1978182a0a087a285918387a1745182a075a8a08787a575a154a19381a25151a8918484a1a081))).map Grid.toRows)
private def box17503_5_gram844_run0 : Option (Grid 11) := box17503_5_gram844_run0Rows.map Grid.ofRows
private theorem box17503_5_gram844_run0_eq : (box17503_5_gram840_right.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a2857285a97474a1978182a0a087a285918387a1745182a075a8a08787a575a154a19381a25151a8918484a1a081)) = box17503_5_gram844_run0 := by decide +kernel

private def box17503_5_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram844_run0.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a2857285a97474a1978182a0a087a285918387a1745182a075a8a08787a5))).map Grid.toRows)
private def box17503_5_gram844_run8 : Option (Grid 11) := box17503_5_gram844_run8Rows.map Grid.ofRows
private theorem box17503_5_gram844_run8_eq : (box17503_5_gram844_run0.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a2857285a97474a1978182a0a087a285918387a1745182a075a8a08787a5)) = box17503_5_gram844_run8 := by decide +kernel

private def box17503_5_gram844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram844_run8.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a2857285a97474a1978182a0a087))).map Grid.toRows)
private def box17503_5_gram844_run16 : Option (Grid 11) := box17503_5_gram844_run16Rows.map Grid.ofRows
private theorem box17503_5_gram844_run16_eq : (box17503_5_gram844_run8.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a2857285a97474a1978182a0a087)) = box17503_5_gram844_run16 := by decide +kernel

private def box17503_5_gram844_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram844_run16.bind (run row17503Orientation.signs 4 0x92a1a92121a021a9))).map Grid.toRows)
private def box17503_5_gram844_run24 : Option (Grid 11) := box17503_5_gram844_run24Rows.map Grid.ofRows
private theorem box17503_5_gram844_run24_eq : (box17503_5_gram844_run16.bind (run row17503Orientation.signs 4 0x92a1a92121a021a9)) = box17503_5_gram844_run24 := by decide +kernel

private theorem box17503_5_gram844_run : box17503_5_gram840_right.bind (run row17503Orientation.signs 28 0x92a1a92121a021a99276a2857285a97474a1978182a0a087a285918387a1745182a075a8a08787a575a154a19381a25151a8918484a1a081) = box17503_5_gram844_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x92a1a92121a021a99276a2857285a97474a1978182a0a087a285918387a1745182a075a8a08787a575a154a19381a25151a8918484a1a081 box17503_5_gram844_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x92a1a92121a021a99276a2857285a97474a1978182a0a087a285918387a1745182a075a8a08787a5 box17503_5_gram844_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x92a1a92121a021a99276a2857285a97474a1978182a0a087 box17503_5_gram844_run16_eq (box17503_5_gram844_run24_eq)))

def box17503_5_gram844 : Tree 11 := .close 28 0x92a1a92121a021a99276a2857285a97474a1978182a0a087a285918387a1745182a075a8a08787a575a154a19381a25151a8918484a1a081
private theorem box17503_5_gram844_checked : box17503_5_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram840_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram844_run (by decide +kernel)

def box17503_5_gram840 : Tree 11 := .split 4 0xa081a083a3818031 8 10 (-56349978900045) box17503_5_gram841 box17503_5_gram844
private theorem box17503_5_gram840_checked : box17503_5_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram839_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram840_run box17503_5_gram840_left_eq box17503_5_gram840_right_eq box17503_5_gram841_checked box17503_5_gram844_checked

private def box17503_5_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram839_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_5_gram845_run0 : Option (Grid 11) := box17503_5_gram845_run0Rows.map Grid.ofRows
private theorem box17503_5_gram845_run0_eq : (box17503_5_gram839_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_5_gram845_run0 := by decide +kernel

private theorem box17503_5_gram845_run : box17503_5_gram839_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_5_gram845_run0 :=
  box17503_5_gram845_run0_eq

private def box17503_5_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram845_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram845_left : Option (Grid 11) := box17503_5_gram845_leftRows.map Grid.ofRows
private theorem box17503_5_gram845_left_eq : splitChild? row17503Orientation.signs box17503_5_gram845_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram845_left := by decide +kernel

private def box17503_5_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram845_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram845_right : Option (Grid 11) := box17503_5_gram845_rightRows.map Grid.ofRows
private theorem box17503_5_gram845_right_eq : splitChild? row17503Orientation.signs box17503_5_gram845_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram845_right := by decide +kernel

private def box17503_5_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram845_left.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_5_gram846_run0 : Option (Grid 11) := box17503_5_gram846_run0Rows.map Grid.ofRows
private theorem box17503_5_gram846_run0_eq : (box17503_5_gram845_left.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_5_gram846_run0 := by decide +kernel

private theorem box17503_5_gram846_run : box17503_5_gram845_left.bind (run row17503Orientation.signs 1 0x51a8) = box17503_5_gram846_run0 :=
  box17503_5_gram846_run0_eq

private def box17503_5_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram846_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram846_left : Option (Grid 11) := box17503_5_gram846_leftRows.map Grid.ofRows
private theorem box17503_5_gram846_left_eq : splitChild? row17503Orientation.signs box17503_5_gram846_run0 0 0 1 10 (107421595418691) false = box17503_5_gram846_left := by decide +kernel

private def box17503_5_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram846_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram846_right : Option (Grid 11) := box17503_5_gram846_rightRows.map Grid.ofRows
private theorem box17503_5_gram846_right_eq : splitChild? row17503Orientation.signs box17503_5_gram846_run0 0 0 1 10 (107421595418691) true = box17503_5_gram846_right := by decide +kernel

private def box17503_5_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram846_left.bind (run row17503Orientation.signs 8 0x87a571a475a174a17451a25175a851a887a354a1a381))).map Grid.toRows)
private def box17503_5_gram847_run0 : Option (Grid 11) := box17503_5_gram847_run0Rows.map Grid.ofRows
private theorem box17503_5_gram847_run0_eq : (box17503_5_gram846_left.bind (run row17503Orientation.signs 8 0x87a571a475a174a17451a25175a851a887a354a1a381)) = box17503_5_gram847_run0 := by decide +kernel

private def box17503_5_gram847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram847_run0.bind (run row17503Orientation.signs 3 0x87a571a475a1))).map Grid.toRows)
private def box17503_5_gram847_run8 : Option (Grid 11) := box17503_5_gram847_run8Rows.map Grid.ofRows
private theorem box17503_5_gram847_run8_eq : (box17503_5_gram847_run0.bind (run row17503Orientation.signs 3 0x87a571a475a1)) = box17503_5_gram847_run8 := by decide +kernel

private theorem box17503_5_gram847_run : box17503_5_gram846_left.bind (run row17503Orientation.signs 11 0x87a571a475a174a17451a25175a851a887a354a1a381) = box17503_5_gram847_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x87a571a475a174a17451a25175a851a887a354a1a381 box17503_5_gram847_run0_eq (box17503_5_gram847_run8_eq)

private def box17503_5_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram847_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram847_left : Option (Grid 11) := box17503_5_gram847_leftRows.map Grid.ofRows
private theorem box17503_5_gram847_left_eq : splitChild? row17503Orientation.signs box17503_5_gram847_run8 0 0 1 8 (184433201313025) false = box17503_5_gram847_left := by decide +kernel

private def box17503_5_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram847_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram847_right : Option (Grid 11) := box17503_5_gram847_rightRows.map Grid.ofRows
private theorem box17503_5_gram847_right_eq : splitChild? row17503Orientation.signs box17503_5_gram847_run8 0 0 1 8 (184433201313025) true = box17503_5_gram847_right := by decide +kernel

private def box17503_5_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram847_left.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a075a853a851a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram848_run0 : Option (Grid 11) := box17503_5_gram848_run0Rows.map Grid.ofRows
private theorem box17503_5_gram848_run0_eq : (box17503_5_gram847_left.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a075a853a851a8a0879184918387a184a1a3819381a0818031)) = box17503_5_gram848_run0 := by decide +kernel

private def box17503_5_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram848_run0.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a075a853a851a8a087))).map Grid.toRows)
private def box17503_5_gram848_run8 : Option (Grid 11) := box17503_5_gram848_run8Rows.map Grid.ofRows
private theorem box17503_5_gram848_run8_eq : (box17503_5_gram848_run0.bind (run row17503Orientation.signs 8 0x9276978592857285954375a154a19381438182a075a853a851a8a087)) = box17503_5_gram848_run8 := by decide +kernel

private def box17503_5_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram848_run8.bind (run row17503Orientation.signs 6 0x9276978592857285954375a1))).map Grid.toRows)
private def box17503_5_gram848_run16 : Option (Grid 11) := box17503_5_gram848_run16Rows.map Grid.ofRows
private theorem box17503_5_gram848_run16_eq : (box17503_5_gram848_run8.bind (run row17503Orientation.signs 6 0x9276978592857285954375a1)) = box17503_5_gram848_run16 := by decide +kernel

private theorem box17503_5_gram848_run : box17503_5_gram847_left.bind (run row17503Orientation.signs 22 0x9276978592857285954375a154a19381438182a075a853a851a8a0879184918387a184a1a3819381a0818031) = box17503_5_gram848_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276978592857285954375a154a19381438182a075a853a851a8a0879184918387a184a1a3819381a0818031 box17503_5_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276978592857285954375a154a19381438182a075a853a851a8a087 box17503_5_gram848_run8_eq (box17503_5_gram848_run16_eq))

def box17503_5_gram848 : Tree 11 := .close 22 0x9276978592857285954375a154a19381438182a075a853a851a8a0879184918387a184a1a3819381a0818031
private theorem box17503_5_gram848_checked : box17503_5_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram847_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram848_run (by decide +kernel)

private def box17503_5_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram847_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a0a2859183938182a091a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram849_run0 : Option (Grid 11) := box17503_5_gram849_run0Rows.map Grid.ofRows
private theorem box17503_5_gram849_run0_eq : (box17503_5_gram847_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a0a2859183938182a091a851a8918484a1a0818031)) = box17503_5_gram849_run0 := by decide +kernel

private def box17503_5_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram849_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a0a2859183))).map Grid.toRows)
private def box17503_5_gram849_run8 : Option (Grid 11) := box17503_5_gram849_run8Rows.map Grid.ofRows
private theorem box17503_5_gram849_run8_eq : (box17503_5_gram849_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a0a2859183)) = box17503_5_gram849_run8 := by decide +kernel

private def box17503_5_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram849_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_5_gram849_run16 : Option (Grid 11) := box17503_5_gram849_run16Rows.map Grid.ofRows
private theorem box17503_5_gram849_run16_eq : (box17503_5_gram849_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_5_gram849_run16 := by decide +kernel

private theorem box17503_5_gram849_run : box17503_5_gram847_right.bind (run row17503Orientation.signs 17 0x927697a192a1a2517251a94121a0a2859183938182a091a851a8918484a1a0818031) = box17503_5_gram849_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a1a2517251a94121a0a2859183938182a091a851a8918484a1a0818031 box17503_5_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a2517251a94121a0a2859183 box17503_5_gram849_run8_eq (box17503_5_gram849_run16_eq))

def box17503_5_gram849 : Tree 11 := .close 17 0x927697a192a1a2517251a94121a0a2859183938182a091a851a8918484a1a0818031
private theorem box17503_5_gram849_checked : box17503_5_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram847_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram849_run (by decide +kernel)

def box17503_5_gram847 : Tree 11 := .split 11 0x87a571a475a174a17451a25175a851a887a354a1a381 1 8 (184433201313025) box17503_5_gram848 box17503_5_gram849
private theorem box17503_5_gram847_checked : box17503_5_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram846_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram847_run box17503_5_gram847_left_eq box17503_5_gram847_right_eq box17503_5_gram848_checked box17503_5_gram849_checked

private def box17503_5_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram846_right.bind (run row17503Orientation.signs 6 0x74a1745154a1a25151a851a4))).map Grid.toRows)
private def box17503_5_gram850_run0 : Option (Grid 11) := box17503_5_gram850_run0Rows.map Grid.ofRows
private theorem box17503_5_gram850_run0_eq : (box17503_5_gram846_right.bind (run row17503Orientation.signs 6 0x74a1745154a1a25151a851a4)) = box17503_5_gram850_run0 := by decide +kernel

private theorem box17503_5_gram850_run : box17503_5_gram846_right.bind (run row17503Orientation.signs 6 0x74a1745154a1a25151a851a4) = box17503_5_gram850_run0 :=
  box17503_5_gram850_run0_eq

private def box17503_5_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram850_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram850_left : Option (Grid 11) := box17503_5_gram850_leftRows.map Grid.ofRows
private theorem box17503_5_gram850_left_eq : splitChild? row17503Orientation.signs box17503_5_gram850_run0 0 0 1 8 (184433201313025) false = box17503_5_gram850_left := by decide +kernel

private def box17503_5_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram850_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram850_right : Option (Grid 11) := box17503_5_gram850_rightRows.map Grid.ofRows
private theorem box17503_5_gram850_right_eq : splitChild? row17503Orientation.signs box17503_5_gram850_run0 0 0 1 8 (184433201313025) true = box17503_5_gram850_right := by decide +kernel

private def box17503_5_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram850_left.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985a285954375a154a19381438182a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram851_run0 : Option (Grid 11) := box17503_5_gram851_run0Rows.map Grid.ofRows
private theorem box17503_5_gram851_run0_eq : (box17503_5_gram850_left.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985a285954375a154a19381438182a053a851a89184918384a1a3819381a0818031)) = box17503_5_gram851_run0 := by decide +kernel

private def box17503_5_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram851_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985a285954375a154a19381438182a053a8))).map Grid.toRows)
private def box17503_5_gram851_run8 : Option (Grid 11) := box17503_5_gram851_run8Rows.map Grid.ofRows
private theorem box17503_5_gram851_run8_eq : (box17503_5_gram851_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985a285954375a154a19381438182a053a8)) = box17503_5_gram851_run8 := by decide +kernel

private def box17503_5_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram851_run8.bind (run row17503Orientation.signs 7 0x9276928597a4725182a021a0a985))).map Grid.toRows)
private def box17503_5_gram851_run16 : Option (Grid 11) := box17503_5_gram851_run16Rows.map Grid.ofRows
private theorem box17503_5_gram851_run16_eq : (box17503_5_gram851_run8.bind (run row17503Orientation.signs 7 0x9276928597a4725182a021a0a985)) = box17503_5_gram851_run16 := by decide +kernel

private theorem box17503_5_gram851_run : box17503_5_gram850_left.bind (run row17503Orientation.signs 23 0x9276928597a4725182a021a0a985a285954375a154a19381438182a053a851a89184918384a1a3819381a0818031) = box17503_5_gram851_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9276928597a4725182a021a0a985a285954375a154a19381438182a053a851a89184918384a1a3819381a0818031 box17503_5_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9276928597a4725182a021a0a985a285954375a154a19381438182a053a8 box17503_5_gram851_run8_eq (box17503_5_gram851_run16_eq))

def box17503_5_gram851 : Tree 11 := .close 23 0x9276928597a4725182a021a0a985a285954375a154a19381438182a053a851a89184918384a1a3819381a0818031
private theorem box17503_5_gram851_checked : box17503_5_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram850_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram851_run (by decide +kernel)

private def box17503_5_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram850_right.bind (run row17503Orientation.signs 8 0x512021a99276a28597a491a47251a94182a021a0a985a285954375a154a19381438182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram852_run0 : Option (Grid 11) := box17503_5_gram852_run0Rows.map Grid.ofRows
private theorem box17503_5_gram852_run0_eq : (box17503_5_gram850_right.bind (run row17503Orientation.signs 8 0x512021a99276a28597a491a47251a94182a021a0a985a285954375a154a19381438182a053a891a851a850a8918484a1a381a0818031)) = box17503_5_gram852_run0 := by decide +kernel

private def box17503_5_gram852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram852_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a491a47251a94182a021a0a985a285954375a154a19381438182a053a8))).map Grid.toRows)
private def box17503_5_gram852_run8 : Option (Grid 11) := box17503_5_gram852_run8Rows.map Grid.ofRows
private theorem box17503_5_gram852_run8_eq : (box17503_5_gram852_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a491a47251a94182a021a0a985a285954375a154a19381438182a053a8)) = box17503_5_gram852_run8 := by decide +kernel

private def box17503_5_gram852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram852_run8.bind (run row17503Orientation.signs 8 0x512021a99276a28597a491a47251a94182a021a0a985))).map Grid.toRows)
private def box17503_5_gram852_run16 : Option (Grid 11) := box17503_5_gram852_run16Rows.map Grid.ofRows
private theorem box17503_5_gram852_run16_eq : (box17503_5_gram852_run8.bind (run row17503Orientation.signs 8 0x512021a99276a28597a491a47251a94182a021a0a985)) = box17503_5_gram852_run16 := by decide +kernel

private def box17503_5_gram852_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram852_run16.bind (run row17503Orientation.signs 3 0x512021a99276))).map Grid.toRows)
private def box17503_5_gram852_run24 : Option (Grid 11) := box17503_5_gram852_run24Rows.map Grid.ofRows
private theorem box17503_5_gram852_run24_eq : (box17503_5_gram852_run16.bind (run row17503Orientation.signs 3 0x512021a99276)) = box17503_5_gram852_run24 := by decide +kernel

private theorem box17503_5_gram852_run : box17503_5_gram850_right.bind (run row17503Orientation.signs 27 0x512021a99276a28597a491a47251a94182a021a0a985a285954375a154a19381438182a053a891a851a850a8918484a1a381a0818031) = box17503_5_gram852_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x512021a99276a28597a491a47251a94182a021a0a985a285954375a154a19381438182a053a891a851a850a8918484a1a381a0818031 box17503_5_gram852_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x512021a99276a28597a491a47251a94182a021a0a985a285954375a154a19381438182a053a8 box17503_5_gram852_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a99276a28597a491a47251a94182a021a0a985 box17503_5_gram852_run16_eq (box17503_5_gram852_run24_eq)))

def box17503_5_gram852 : Tree 11 := .close 27 0x512021a99276a28597a491a47251a94182a021a0a985a285954375a154a19381438182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_5_gram852_checked : box17503_5_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram850_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram852_run (by decide +kernel)

def box17503_5_gram850 : Tree 11 := .split 6 0x74a1745154a1a25151a851a4 1 8 (184433201313025) box17503_5_gram851 box17503_5_gram852
private theorem box17503_5_gram850_checked : box17503_5_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram846_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram850_run box17503_5_gram850_left_eq box17503_5_gram850_right_eq box17503_5_gram851_checked box17503_5_gram852_checked

def box17503_5_gram846 : Tree 11 := .split 1 0x51a8 1 10 (107421595418691) box17503_5_gram847 box17503_5_gram850
private theorem box17503_5_gram846_checked : box17503_5_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram845_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram846_run box17503_5_gram846_left_eq box17503_5_gram846_right_eq box17503_5_gram847_checked box17503_5_gram850_checked

private def box17503_5_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram845_right.bind (run row17503Orientation.signs 7 0x745187a575a154a151a8a083a381))).map Grid.toRows)
private def box17503_5_gram853_run0 : Option (Grid 11) := box17503_5_gram853_run0Rows.map Grid.ofRows
private theorem box17503_5_gram853_run0_eq : (box17503_5_gram845_right.bind (run row17503Orientation.signs 7 0x745187a575a154a151a8a083a381)) = box17503_5_gram853_run0 := by decide +kernel

private theorem box17503_5_gram853_run : box17503_5_gram845_right.bind (run row17503Orientation.signs 7 0x745187a575a154a151a8a083a381) = box17503_5_gram853_run0 :=
  box17503_5_gram853_run0_eq

private def box17503_5_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram853_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram853_left : Option (Grid 11) := box17503_5_gram853_leftRows.map Grid.ofRows
private theorem box17503_5_gram853_left_eq : splitChild? row17503Orientation.signs box17503_5_gram853_run0 0 0 1 10 (107421595418691) false = box17503_5_gram853_left := by decide +kernel

private def box17503_5_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram853_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram853_right : Option (Grid 11) := box17503_5_gram853_rightRows.map Grid.ofRows
private theorem box17503_5_gram853_right_eq : splitChild? row17503Orientation.signs box17503_5_gram853_run0 0 0 1 10 (107421595418691) true = box17503_5_gram853_right := by decide +kernel

private def box17503_5_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram853_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a2859183938182a0a28582a097a4918375a174a1a25175a851a8a08771a4918487a184a1a081))).map Grid.toRows)
private def box17503_5_gram854_run0 : Option (Grid 11) := box17503_5_gram854_run0Rows.map Grid.ofRows
private theorem box17503_5_gram854_run0_eq : (box17503_5_gram853_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a2859183938182a0a28582a097a4918375a174a1a25175a851a8a08771a4918487a184a1a081)) = box17503_5_gram854_run0 := by decide +kernel

private def box17503_5_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram854_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a2859183938182a0a28582a097a4918375a174a1a251))).map Grid.toRows)
private def box17503_5_gram854_run8 : Option (Grid 11) := box17503_5_gram854_run8Rows.map Grid.ofRows
private theorem box17503_5_gram854_run8_eq : (box17503_5_gram854_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a2859183938182a0a28582a097a4918375a174a1a251)) = box17503_5_gram854_run8 := by decide +kernel

private def box17503_5_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram854_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a28591839381))).map Grid.toRows)
private def box17503_5_gram854_run16 : Option (Grid 11) := box17503_5_gram854_run16Rows.map Grid.ofRows
private theorem box17503_5_gram854_run16_eq : (box17503_5_gram854_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a28591839381)) = box17503_5_gram854_run16 := by decide +kernel

private def box17503_5_gram854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram854_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0))).map Grid.toRows)
private def box17503_5_gram854_run24 : Option (Grid 11) := box17503_5_gram854_run24Rows.map Grid.ofRows
private theorem box17503_5_gram854_run24_eq : (box17503_5_gram854_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0)) = box17503_5_gram854_run24 := by decide +kernel

private def box17503_5_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram854_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a0))).map Grid.toRows)
private def box17503_5_gram854_run32 : Option (Grid 11) := box17503_5_gram854_run32Rows.map Grid.ofRows
private theorem box17503_5_gram854_run32_eq : (box17503_5_gram854_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a0)) = box17503_5_gram854_run32 := by decide +kernel

private def box17503_5_gram854_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram854_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1))).map Grid.toRows)
private def box17503_5_gram854_run40 : Option (Grid 11) := box17503_5_gram854_run40Rows.map Grid.ofRows
private theorem box17503_5_gram854_run40_eq : (box17503_5_gram854_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48294a982976292a142a1)) = box17503_5_gram854_run40 := by decide +kernel

private def box17503_5_gram854_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram854_run40.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_5_gram854_run48 : Option (Grid 11) := box17503_5_gram854_run48Rows.map Grid.ofRows
private theorem box17503_5_gram854_run48_eq : (box17503_5_gram854_run40.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_5_gram854_run48 := by decide +kernel

private theorem box17503_5_gram854_run : box17503_5_gram853_left.bind (run row17503Orientation.signs 52 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a2859183938182a0a28582a097a4918375a174a1a25175a851a8a08771a4918487a184a1a081) = box17503_5_gram854_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a2859183938182a0a28582a097a4918375a174a1a25175a851a8a08771a4918487a184a1a081 box17503_5_gram854_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a2859183938182a0a28582a097a4918375a174a1a251 box17503_5_gram854_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a28591839381 box17503_5_gram854_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0 box17503_5_gram854_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a0 box17503_5_gram854_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a28597a491a48294a982976292a142a1 box17503_5_gram854_run40_eq (box17503_5_gram854_run48_eq))))))

def box17503_5_gram854 : Tree 11 := .close 52 0x21a7219772969276a28597a491a48294a982976292a142a1a9414298a28591a292a1a94182a021a09276a285728582a0a2859183938182a0a28591839381425182a0a2859183938182a0a28582a097a4918375a174a1a25175a851a8a08771a4918487a184a1a081
private theorem box17503_5_gram854_checked : box17503_5_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram853_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram854_run (by decide +kernel)

private def box17503_5_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram853_right.bind (run row17503Orientation.signs 8 0x91839381918393819183a25151a891a471a4))).map Grid.toRows)
private def box17503_5_gram855_run0 : Option (Grid 11) := box17503_5_gram855_run0Rows.map Grid.ofRows
private theorem box17503_5_gram855_run0_eq : (box17503_5_gram853_right.bind (run row17503Orientation.signs 8 0x91839381918393819183a25151a891a471a4)) = box17503_5_gram855_run0 := by decide +kernel

private def box17503_5_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram855_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_5_gram855_run8 : Option (Grid 11) := box17503_5_gram855_run8Rows.map Grid.ofRows
private theorem box17503_5_gram855_run8_eq : (box17503_5_gram855_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_5_gram855_run8 := by decide +kernel

private theorem box17503_5_gram855_run : box17503_5_gram853_right.bind (run row17503Orientation.signs 9 0x91839381918393819183a25151a891a471a4) = box17503_5_gram855_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91839381918393819183a25151a891a471a4 box17503_5_gram855_run0_eq (box17503_5_gram855_run8_eq)

private def box17503_5_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram855_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram855_left : Option (Grid 11) := box17503_5_gram855_leftRows.map Grid.ofRows
private theorem box17503_5_gram855_left_eq : splitChild? row17503Orientation.signs box17503_5_gram855_run8 0 0 1 8 (184433201313025) false = box17503_5_gram855_left := by decide +kernel

private def box17503_5_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram855_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram855_right : Option (Grid 11) := box17503_5_gram855_rightRows.map Grid.ofRows
private theorem box17503_5_gram855_right_eq : splitChild? row17503Orientation.signs box17503_5_gram855_run8 0 0 1 8 (184433201313025) true = box17503_5_gram855_right := by decide +kernel

private def box17503_5_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram855_left.bind (run row17503Orientation.signs 8 0x8541542142a021305120321021a942989276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram856_run0 : Option (Grid 11) := box17503_5_gram856_run0Rows.map Grid.ofRows
private theorem box17503_5_gram856_run0_eq : (box17503_5_gram855_left.bind (run row17503Orientation.signs 8 0x8541542142a021305120321021a942989276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_5_gram856_run0 := by decide +kernel

private def box17503_5_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram856_run0.bind (run row17503Orientation.signs 8 0x8541542142a021305120321021a942989276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a8))).map Grid.toRows)
private def box17503_5_gram856_run8 : Option (Grid 11) := box17503_5_gram856_run8Rows.map Grid.ofRows
private theorem box17503_5_gram856_run8_eq : (box17503_5_gram856_run0.bind (run row17503Orientation.signs 8 0x8541542142a021305120321021a942989276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a8)) = box17503_5_gram856_run8 := by decide +kernel

private def box17503_5_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram856_run8.bind (run row17503Orientation.signs 8 0x8541542142a021305120321021a942989276a2859285954397a154a1978193814381))).map Grid.toRows)
private def box17503_5_gram856_run16 : Option (Grid 11) := box17503_5_gram856_run16Rows.map Grid.ofRows
private theorem box17503_5_gram856_run16_eq : (box17503_5_gram856_run8.bind (run row17503Orientation.signs 8 0x8541542142a021305120321021a942989276a2859285954397a154a1978193814381)) = box17503_5_gram856_run16 := by decide +kernel

private def box17503_5_gram856_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram856_run16.bind (run row17503Orientation.signs 8 0x8541542142a021305120321021a942989276))).map Grid.toRows)
private def box17503_5_gram856_run24 : Option (Grid 11) := box17503_5_gram856_run24Rows.map Grid.ofRows
private theorem box17503_5_gram856_run24_eq : (box17503_5_gram856_run16.bind (run row17503Orientation.signs 8 0x8541542142a021305120321021a942989276)) = box17503_5_gram856_run24 := by decide +kernel

private def box17503_5_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram856_run24.bind (run row17503Orientation.signs 1 0x8541))).map Grid.toRows)
private def box17503_5_gram856_run32 : Option (Grid 11) := box17503_5_gram856_run32Rows.map Grid.ofRows
private theorem box17503_5_gram856_run32_eq : (box17503_5_gram856_run24.bind (run row17503Orientation.signs 1 0x8541)) = box17503_5_gram856_run32 := by decide +kernel

private theorem box17503_5_gram856_run : box17503_5_gram855_left.bind (run row17503Orientation.signs 33 0x8541542142a021305120321021a942989276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031) = box17503_5_gram856_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8541542142a021305120321021a942989276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031 box17503_5_gram856_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8541542142a021305120321021a942989276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a8 box17503_5_gram856_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8541542142a021305120321021a942989276a2859285954397a154a1978193814381 box17503_5_gram856_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8541542142a021305120321021a942989276 box17503_5_gram856_run24_eq (box17503_5_gram856_run32_eq))))

def box17503_5_gram856 : Tree 11 := .close 33 0x8541542142a021305120321021a942989276a2859285954397a154a19781938143817251a94182a0215075a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_5_gram856_checked : box17503_5_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram855_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram856_run (by decide +kernel)

private def box17503_5_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram855_right.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram857_run0 : Option (Grid 11) := box17503_5_gram857_run0Rows.map Grid.ofRows
private theorem box17503_5_gram857_run0_eq : (box17503_5_gram855_right.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031)) = box17503_5_gram857_run0 := by decide +kernel

private def box17503_5_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram857_run0.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285918375a154a193814381a94182a053a8))).map Grid.toRows)
private def box17503_5_gram857_run8 : Option (Grid 11) := box17503_5_gram857_run8Rows.map Grid.ofRows
private theorem box17503_5_gram857_run8_eq : (box17503_5_gram857_run0.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285918375a154a193814381a94182a053a8)) = box17503_5_gram857_run8 := by decide +kernel

private def box17503_5_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram857_run8.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285))).map Grid.toRows)
private def box17503_5_gram857_run16 : Option (Grid 11) := box17503_5_gram857_run16Rows.map Grid.ofRows
private theorem box17503_5_gram857_run16_eq : (box17503_5_gram857_run8.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285)) = box17503_5_gram857_run16 := by decide +kernel

private def box17503_5_gram857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram857_run16.bind (run row17503Orientation.signs 7 0x21a9a29821a772969276a2859285))).map Grid.toRows)
private def box17503_5_gram857_run24 : Option (Grid 11) := box17503_5_gram857_run24Rows.map Grid.ofRows
private theorem box17503_5_gram857_run24_eq : (box17503_5_gram857_run16.bind (run row17503Orientation.signs 7 0x21a9a29821a772969276a2859285)) = box17503_5_gram857_run24 := by decide +kernel

private theorem box17503_5_gram857_run : box17503_5_gram855_right.bind (run row17503Orientation.signs 31 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031) = box17503_5_gram857_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031 box17503_5_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285918375a154a193814381a94182a053a8 box17503_5_gram857_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285 box17503_5_gram857_run16_eq (box17503_5_gram857_run24_eq)))

def box17503_5_gram857 : Tree 11 := .close 31 0x21a9a29821a772969276a2859285954397a17251a94182a021a093a8a285918375a154a193814381a94182a053a851a89184918384a1a3819381a0818031
private theorem box17503_5_gram857_checked : box17503_5_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram855_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram857_run (by decide +kernel)

def box17503_5_gram855 : Tree 11 := .split 9 0x91839381918393819183a25151a891a471a4 1 8 (184433201313025) box17503_5_gram856 box17503_5_gram857
private theorem box17503_5_gram855_checked : box17503_5_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram853_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram855_run box17503_5_gram855_left_eq box17503_5_gram855_right_eq box17503_5_gram856_checked box17503_5_gram857_checked

def box17503_5_gram853 : Tree 11 := .split 7 0x745187a575a154a151a8a083a381 1 10 (107421595418691) box17503_5_gram854 box17503_5_gram855
private theorem box17503_5_gram853_checked : box17503_5_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram845_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram853_run box17503_5_gram853_left_eq box17503_5_gram853_right_eq box17503_5_gram854_checked box17503_5_gram855_checked

def box17503_5_gram845 : Tree 11 := .split 2 0x84318031 8 10 (-56349978900045) box17503_5_gram846 box17503_5_gram853
private theorem box17503_5_gram845_checked : box17503_5_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram839_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram845_run box17503_5_gram845_left_eq box17503_5_gram845_right_eq box17503_5_gram846_checked box17503_5_gram853_checked

def box17503_5_gram839 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram840 box17503_5_gram845
theorem box17503_5_gram839_checked : box17503_5_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram811_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram839_run box17503_5_gram839_left_eq box17503_5_gram839_right_eq box17503_5_gram840_checked box17503_5_gram845_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
