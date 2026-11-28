module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram878_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram879_run0 : Option (Grid 11) := box17503_7_gram879_run0Rows.map Grid.ofRows
private theorem box17503_7_gram879_run0_eq : (box17503_7_gram878_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram879_run0 := by decide +kernel

private theorem box17503_7_gram879_run : box17503_7_gram878_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram879_run0 :=
  box17503_7_gram879_run0_eq

private def box17503_7_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram879_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram879_left : Option (Grid 11) := box17503_7_gram879_leftRows.map Grid.ofRows
private theorem box17503_7_gram879_left_eq : splitChild? row17503Orientation.signs box17503_7_gram879_run0 0 0 1 10 (121628468289456) false = box17503_7_gram879_left := by decide +kernel

private def box17503_7_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram879_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram879_right : Option (Grid 11) := box17503_7_gram879_rightRows.map Grid.ofRows
private theorem box17503_7_gram879_right_eq : splitChild? row17503Orientation.signs box17503_7_gram879_run0 0 0 1 10 (121628468289456) true = box17503_7_gram879_right := by decide +kernel

private def box17503_7_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram879_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_7_gram880_run0 : Option (Grid 11) := box17503_7_gram880_run0Rows.map Grid.ofRows
private theorem box17503_7_gram880_run0_eq : (box17503_7_gram879_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_7_gram880_run0 := by decide +kernel

private theorem box17503_7_gram880_run : box17503_7_gram879_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_7_gram880_run0 :=
  box17503_7_gram880_run0_eq

private def box17503_7_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram880_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram880_left : Option (Grid 11) := box17503_7_gram880_leftRows.map Grid.ofRows
private theorem box17503_7_gram880_left_eq : splitChild? row17503Orientation.signs box17503_7_gram880_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram880_left := by decide +kernel

private def box17503_7_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram880_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram880_right : Option (Grid 11) := box17503_7_gram880_rightRows.map Grid.ofRows
private theorem box17503_7_gram880_right_eq : splitChild? row17503Orientation.signs box17503_7_gram880_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram880_right := by decide +kernel

private theorem box17503_7_gram881_run : box17503_7_gram880_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram880_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram880_left

private def box17503_7_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram880_left 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram881_left : Option (Grid 11) := box17503_7_gram881_leftRows.map Grid.ofRows
private theorem box17503_7_gram881_left_eq : splitChild? row17503Orientation.signs box17503_7_gram880_left 0 0 1 8 (123978338667382) false = box17503_7_gram881_left := by decide +kernel

private def box17503_7_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram880_left 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram881_right : Option (Grid 11) := box17503_7_gram881_rightRows.map Grid.ofRows
private theorem box17503_7_gram881_right_eq : splitChild? row17503Orientation.signs box17503_7_gram880_left 0 0 1 8 (123978338667382) true = box17503_7_gram881_right := by decide +kernel

private def box17503_7_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram881_left.bind (run row17503Orientation.signs 6 0x51a851a050a8a08187318031))).map Grid.toRows)
private def box17503_7_gram882_run0 : Option (Grid 11) := box17503_7_gram882_run0Rows.map Grid.ofRows
private theorem box17503_7_gram882_run0_eq : (box17503_7_gram881_left.bind (run row17503Orientation.signs 6 0x51a851a050a8a08187318031)) = box17503_7_gram882_run0 := by decide +kernel

private theorem box17503_7_gram882_run : box17503_7_gram881_left.bind (run row17503Orientation.signs 6 0x51a851a050a8a08187318031) = box17503_7_gram882_run0 :=
  box17503_7_gram882_run0_eq

private def box17503_7_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram882_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram882_left : Option (Grid 11) := box17503_7_gram882_leftRows.map Grid.ofRows
private theorem box17503_7_gram882_left_eq : splitChild? row17503Orientation.signs box17503_7_gram882_run0 0 0 1 10 (108957103927980) false = box17503_7_gram882_left := by decide +kernel

private def box17503_7_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram882_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram882_right : Option (Grid 11) := box17503_7_gram882_rightRows.map Grid.ofRows
private theorem box17503_7_gram882_right_eq : splitChild? row17503Orientation.signs box17503_7_gram882_run0 0 0 1 10 (108957103927980) true = box17503_7_gram882_right := by decide +kernel

private def box17503_7_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram882_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a974817350a287a175a174a197817481873182a075a871a8a285918487a384a182a1a381a081a251))).map Grid.toRows)
private def box17503_7_gram883_run0 : Option (Grid 11) := box17503_7_gram883_run0Rows.map Grid.ofRows
private theorem box17503_7_gram883_run0_eq : (box17503_7_gram882_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a974817350a287a175a174a197817481873182a075a871a8a285918487a384a182a1a381a081a251)) = box17503_7_gram883_run0 := by decide +kernel

private def box17503_7_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram883_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a974817350a287a175a174a197817481873182a075a871a8))).map Grid.toRows)
private def box17503_7_gram883_run8 : Option (Grid 11) := box17503_7_gram883_run8Rows.map Grid.ofRows
private theorem box17503_7_gram883_run8_eq : (box17503_7_gram883_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a974817350a287a175a174a197817481873182a075a871a8)) = box17503_7_gram883_run8 := by decide +kernel

private def box17503_7_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram883_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a974817350a287a1))).map Grid.toRows)
private def box17503_7_gram883_run16 : Option (Grid 11) := box17503_7_gram883_run16Rows.map Grid.ofRows
private theorem box17503_7_gram883_run16_eq : (box17503_7_gram883_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a974817350a287a1)) = box17503_7_gram883_run16 := by decide +kernel

private def box17503_7_gram883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram883_run16.bind (run row17503Orientation.signs 4 0x521021a950a85187))).map Grid.toRows)
private def box17503_7_gram883_run24 : Option (Grid 11) := box17503_7_gram883_run24Rows.map Grid.ofRows
private theorem box17503_7_gram883_run24_eq : (box17503_7_gram883_run16.bind (run row17503Orientation.signs 4 0x521021a950a85187)) = box17503_7_gram883_run24 := by decide +kernel

private theorem box17503_7_gram883_run : box17503_7_gram882_left.bind (run row17503Orientation.signs 28 0x521021a950a85187a0879276a2857285a974817350a287a175a174a197817481873182a075a871a8a285918487a384a182a1a381a081a251) = box17503_7_gram883_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x521021a950a85187a0879276a2857285a974817350a287a175a174a197817481873182a075a871a8a285918487a384a182a1a381a081a251 box17503_7_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x521021a950a85187a0879276a2857285a974817350a287a175a174a197817481873182a075a871a8 box17503_7_gram883_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x521021a950a85187a0879276a2857285a974817350a287a1 box17503_7_gram883_run16_eq (box17503_7_gram883_run24_eq)))

def box17503_7_gram883 : Tree 11 := .close 28 0x521021a950a85187a0879276a2857285a974817350a287a175a174a197817481873182a075a871a8a285918487a384a182a1a381a081a251
private theorem box17503_7_gram883_checked : box17503_7_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram882_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram883_run (by decide +kernel)

private def box17503_7_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram882_right.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a05187a087a285918487a184a082a075a870a8a28587a384a182a1a381a251a041))).map Grid.toRows)
private def box17503_7_gram884_run0 : Option (Grid 11) := box17503_7_gram884_run0Rows.map Grid.ofRows
private theorem box17503_7_gram884_run0_eq : (box17503_7_gram882_right.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a05187a087a285918487a184a082a075a870a8a28587a384a182a1a381a251a041)) = box17503_7_gram884_run0 := by decide +kernel

private def box17503_7_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram884_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a05187a087a285918487a184a082a075a8))).map Grid.toRows)
private def box17503_7_gram884_run8 : Option (Grid 11) := box17503_7_gram884_run8Rows.map Grid.ofRows
private theorem box17503_7_gram884_run8_eq : (box17503_7_gram884_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a05187a087a285918487a184a082a075a8)) = box17503_7_gram884_run8 := by decide +kernel

private def box17503_7_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram884_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a0))).map Grid.toRows)
private def box17503_7_gram884_run16 : Option (Grid 11) := box17503_7_gram884_run16Rows.map Grid.ofRows
private theorem box17503_7_gram884_run16_eq : (box17503_7_gram884_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978182a021a0)) = box17503_7_gram884_run16 := by decide +kernel

private theorem box17503_7_gram884_run : box17503_7_gram882_right.bind (run row17503Orientation.signs 24 0x9276728575a192a1a981978182a021a05187a087a285918487a184a082a075a870a8a28587a384a182a1a381a251a041) = box17503_7_gram884_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276728575a192a1a981978182a021a05187a087a285918487a184a082a075a870a8a28587a384a182a1a381a251a041 box17503_7_gram884_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276728575a192a1a981978182a021a05187a087a285918487a184a082a075a8 box17503_7_gram884_run8_eq (box17503_7_gram884_run16_eq))

def box17503_7_gram884 : Tree 11 := .close 24 0x9276728575a192a1a981978182a021a05187a087a285918487a184a082a075a870a8a28587a384a182a1a381a251a041
private theorem box17503_7_gram884_checked : box17503_7_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram882_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram884_run (by decide +kernel)

def box17503_7_gram882 : Tree 11 := .split 6 0x51a851a050a8a08187318031 1 10 (108957103927980) box17503_7_gram883 box17503_7_gram884
private theorem box17503_7_gram882_checked : box17503_7_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram881_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram882_run box17503_7_gram882_left_eq box17503_7_gram882_right_eq box17503_7_gram883_checked box17503_7_gram884_checked

private def box17503_7_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram881_right.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031))).map Grid.toRows)
private def box17503_7_gram885_run0 : Option (Grid 11) := box17503_7_gram885_run0Rows.map Grid.ofRows
private theorem box17503_7_gram885_run0_eq : (box17503_7_gram881_right.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031)) = box17503_7_gram885_run0 := by decide +kernel

private theorem box17503_7_gram885_run : box17503_7_gram881_right.bind (run row17503Orientation.signs 6 0x5183a08153a8a083a3818031) = box17503_7_gram885_run0 :=
  box17503_7_gram885_run0_eq

private def box17503_7_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram885_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram885_left : Option (Grid 11) := box17503_7_gram885_leftRows.map Grid.ofRows
private theorem box17503_7_gram885_left_eq : splitChild? row17503Orientation.signs box17503_7_gram885_run0 0 0 1 10 (108957103927980) false = box17503_7_gram885_left := by decide +kernel

private def box17503_7_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram885_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram885_right : Option (Grid 11) := box17503_7_gram885_rightRows.map Grid.ofRows
private theorem box17503_7_gram885_right_eq : splitChild? row17503Orientation.signs box17503_7_gram885_run0 0 0 1 10 (108957103927980) true = box17503_7_gram885_right := by decide +kernel

private def box17503_7_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram885_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a0879184718387a14081a25175a851a887a384a1a381))).map Grid.toRows)
private def box17503_7_gram886_run0 : Option (Grid 11) := box17503_7_gram886_run0Rows.map Grid.ofRows
private theorem box17503_7_gram886_run0_eq : (box17503_7_gram885_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a0879184718387a14081a25175a851a887a384a1a381)) = box17503_7_gram886_run0 := by decide +kernel

private def box17503_7_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram886_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08791847183))).map Grid.toRows)
private def box17503_7_gram886_run8 : Option (Grid 11) := box17503_7_gram886_run8Rows.map Grid.ofRows
private theorem box17503_7_gram886_run8_eq : (box17503_7_gram886_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08791847183)) = box17503_7_gram886_run8 := by decide +kernel

private def box17503_7_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram886_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1))).map Grid.toRows)
private def box17503_7_gram886_run16 : Option (Grid 11) := box17503_7_gram886_run16Rows.map Grid.ofRows
private theorem box17503_7_gram886_run16_eq : (box17503_7_gram886_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1)) = box17503_7_gram886_run16 := by decide +kernel

private def box17503_7_gram886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram886_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_7_gram886_run24 : Option (Grid 11) := box17503_7_gram886_run24Rows.map Grid.ofRows
private theorem box17503_7_gram886_run24_eq : (box17503_7_gram886_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_7_gram886_run24 := by decide +kernel

private theorem box17503_7_gram886_run : box17503_7_gram885_left.bind (run row17503Orientation.signs 25 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a0879184718387a14081a25175a851a887a384a1a381) = box17503_7_gram886_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a0879184718387a14081a25175a851a887a384a1a381 box17503_7_gram886_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08791847183 box17503_7_gram886_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a28572859184a97475a174a1 box17503_7_gram886_run16_eq (box17503_7_gram886_run24_eq)))

def box17503_7_gram886 : Tree 11 := .close 25 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a0879184718387a14081a25175a851a887a384a1a381
private theorem box17503_7_gram886_checked : box17503_7_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram885_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram886_run (by decide +kernel)

private def box17503_7_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram885_right.bind (run row17503Orientation.signs 8 0x87a187a575a14081a25175a851a887a384a1a381a371a041))).map Grid.toRows)
private def box17503_7_gram887_run0 : Option (Grid 11) := box17503_7_gram887_run0Rows.map Grid.ofRows
private theorem box17503_7_gram887_run0_eq : (box17503_7_gram885_right.bind (run row17503Orientation.signs 8 0x87a187a575a14081a25175a851a887a384a1a381a371a041)) = box17503_7_gram887_run0 := by decide +kernel

private def box17503_7_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram887_run0.bind (run row17503Orientation.signs 4 0x87a187a575a14081))).map Grid.toRows)
private def box17503_7_gram887_run8 : Option (Grid 11) := box17503_7_gram887_run8Rows.map Grid.ofRows
private theorem box17503_7_gram887_run8_eq : (box17503_7_gram887_run0.bind (run row17503Orientation.signs 4 0x87a187a575a14081)) = box17503_7_gram887_run8 := by decide +kernel

private theorem box17503_7_gram887_run : box17503_7_gram885_right.bind (run row17503Orientation.signs 12 0x87a187a575a14081a25175a851a887a384a1a381a371a041) = box17503_7_gram887_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x87a187a575a14081a25175a851a887a384a1a381a371a041 box17503_7_gram887_run0_eq (box17503_7_gram887_run8_eq)

private def box17503_7_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram887_run8 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram887_left : Option (Grid 11) := box17503_7_gram887_leftRows.map Grid.ofRows
private theorem box17503_7_gram887_left_eq : splitChild? row17503Orientation.signs box17503_7_gram887_run8 0 0 8 10 (-83614375205029) false = box17503_7_gram887_left := by decide +kernel

private def box17503_7_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram887_run8 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram887_right : Option (Grid 11) := box17503_7_gram887_rightRows.map Grid.ofRows
private theorem box17503_7_gram887_right_eq : splitChild? row17503Orientation.signs box17503_7_gram887_run8 0 0 8 10 (-83614375205029) true = box17503_7_gram887_right := by decide +kernel

private def box17503_7_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram887_left.bind (run row17503Orientation.signs 8 0x9142913292a142a121a0321021a942989276a28592857285954397819381438182a042a0a28575a154a1a98182a053a851a882a59184a08184a0))).map Grid.toRows)
private def box17503_7_gram888_run0 : Option (Grid 11) := box17503_7_gram888_run0Rows.map Grid.ofRows
private theorem box17503_7_gram888_run0_eq : (box17503_7_gram887_left.bind (run row17503Orientation.signs 8 0x9142913292a142a121a0321021a942989276a28592857285954397819381438182a042a0a28575a154a1a98182a053a851a882a59184a08184a0)) = box17503_7_gram888_run0 := by decide +kernel

private def box17503_7_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram888_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a121a0321021a942989276a28592857285954397819381438182a042a0a28575a154a1))).map Grid.toRows)
private def box17503_7_gram888_run8 : Option (Grid 11) := box17503_7_gram888_run8Rows.map Grid.ofRows
private theorem box17503_7_gram888_run8_eq : (box17503_7_gram888_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a121a0321021a942989276a28592857285954397819381438182a042a0a28575a154a1)) = box17503_7_gram888_run8 := by decide +kernel

private def box17503_7_gram888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram888_run8.bind (run row17503Orientation.signs 8 0x9142913292a142a121a0321021a942989276a285928572859543))).map Grid.toRows)
private def box17503_7_gram888_run16 : Option (Grid 11) := box17503_7_gram888_run16Rows.map Grid.ofRows
private theorem box17503_7_gram888_run16_eq : (box17503_7_gram888_run8.bind (run row17503Orientation.signs 8 0x9142913292a142a121a0321021a942989276a285928572859543)) = box17503_7_gram888_run16 := by decide +kernel

private def box17503_7_gram888_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram888_run16.bind (run row17503Orientation.signs 5 0x9142913292a142a121a0))).map Grid.toRows)
private def box17503_7_gram888_run24 : Option (Grid 11) := box17503_7_gram888_run24Rows.map Grid.ofRows
private theorem box17503_7_gram888_run24_eq : (box17503_7_gram888_run16.bind (run row17503Orientation.signs 5 0x9142913292a142a121a0)) = box17503_7_gram888_run24 := by decide +kernel

private theorem box17503_7_gram888_run : box17503_7_gram887_left.bind (run row17503Orientation.signs 29 0x9142913292a142a121a0321021a942989276a28592857285954397819381438182a042a0a28575a154a1a98182a053a851a882a59184a08184a0) = box17503_7_gram888_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9142913292a142a121a0321021a942989276a28592857285954397819381438182a042a0a28575a154a1a98182a053a851a882a59184a08184a0 box17503_7_gram888_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9142913292a142a121a0321021a942989276a28592857285954397819381438182a042a0a28575a154a1 box17503_7_gram888_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9142913292a142a121a0321021a942989276a285928572859543 box17503_7_gram888_run16_eq (box17503_7_gram888_run24_eq)))

def box17503_7_gram888 : Tree 11 := .close 29 0x9142913292a142a121a0321021a942989276a28592857285954397819381438182a042a0a28575a154a1a98182a053a851a882a59184a08184a0
private theorem box17503_7_gram888_checked : box17503_7_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram887_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram888_run (by decide +kernel)

private def box17503_7_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram887_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954375a154a197819381438184a082a053a851a8a087a2859184718387a184a1a08182a0))).map Grid.toRows)
private def box17503_7_gram889_run0 : Option (Grid 11) := box17503_7_gram889_run0Rows.map Grid.ofRows
private theorem box17503_7_gram889_run0_eq : (box17503_7_gram887_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954375a154a197819381438184a082a053a851a8a087a2859184718387a184a1a08182a0)) = box17503_7_gram889_run0 := by decide +kernel

private def box17503_7_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram889_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954375a154a197819381438184a082a053a851a8))).map Grid.toRows)
private def box17503_7_gram889_run8 : Option (Grid 11) := box17503_7_gram889_run8Rows.map Grid.ofRows
private theorem box17503_7_gram889_run8_eq : (box17503_7_gram889_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954375a154a197819381438184a082a053a851a8)) = box17503_7_gram889_run8 := by decide +kernel

private def box17503_7_gram889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram889_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954375a1))).map Grid.toRows)
private def box17503_7_gram889_run16 : Option (Grid 11) := box17503_7_gram889_run16Rows.map Grid.ofRows
private theorem box17503_7_gram889_run16_eq : (box17503_7_gram889_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954375a1)) = box17503_7_gram889_run16 := by decide +kernel

private def box17503_7_gram889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram889_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_7_gram889_run24 : Option (Grid 11) := box17503_7_gram889_run24Rows.map Grid.ofRows
private theorem box17503_7_gram889_run24_eq : (box17503_7_gram889_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_7_gram889_run24 := by decide +kernel

private theorem box17503_7_gram889_run : box17503_7_gram887_right.bind (run row17503Orientation.signs 26 0x21a7219772969276a285928572859184954375a154a197819381438184a082a053a851a8a087a2859184718387a184a1a08182a0) = box17503_7_gram889_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a285928572859184954375a154a197819381438184a082a053a851a8a087a2859184718387a184a1a08182a0 box17503_7_gram889_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285928572859184954375a154a197819381438184a082a053a851a8 box17503_7_gram889_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a285928572859184954375a1 box17503_7_gram889_run16_eq (box17503_7_gram889_run24_eq)))

def box17503_7_gram889 : Tree 11 := .close 26 0x21a7219772969276a285928572859184954375a154a197819381438184a082a053a851a8a087a2859184718387a184a1a08182a0
private theorem box17503_7_gram889_checked : box17503_7_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram887_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram889_run (by decide +kernel)

def box17503_7_gram887 : Tree 11 := .split 12 0x87a187a575a14081a25175a851a887a384a1a381a371a041 8 10 (-83614375205029) box17503_7_gram888 box17503_7_gram889
private theorem box17503_7_gram887_checked : box17503_7_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram885_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram887_run box17503_7_gram887_left_eq box17503_7_gram887_right_eq box17503_7_gram888_checked box17503_7_gram889_checked

def box17503_7_gram885 : Tree 11 := .split 6 0x5183a08153a8a083a3818031 1 10 (108957103927980) box17503_7_gram886 box17503_7_gram887
private theorem box17503_7_gram885_checked : box17503_7_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram881_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram885_run box17503_7_gram885_left_eq box17503_7_gram885_right_eq box17503_7_gram886_checked box17503_7_gram887_checked

def box17503_7_gram881 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram882 box17503_7_gram885
private theorem box17503_7_gram881_checked : box17503_7_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram880_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram881_run box17503_7_gram881_left_eq box17503_7_gram881_right_eq box17503_7_gram882_checked box17503_7_gram885_checked

private def box17503_7_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram880_right.bind (run row17503Orientation.signs 3 0x40a1a083a381))).map Grid.toRows)
private def box17503_7_gram890_run0 : Option (Grid 11) := box17503_7_gram890_run0Rows.map Grid.ofRows
private theorem box17503_7_gram890_run0_eq : (box17503_7_gram880_right.bind (run row17503Orientation.signs 3 0x40a1a083a381)) = box17503_7_gram890_run0 := by decide +kernel

private theorem box17503_7_gram890_run : box17503_7_gram880_right.bind (run row17503Orientation.signs 3 0x40a1a083a381) = box17503_7_gram890_run0 :=
  box17503_7_gram890_run0_eq

private def box17503_7_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram890_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram890_left : Option (Grid 11) := box17503_7_gram890_leftRows.map Grid.ofRows
private theorem box17503_7_gram890_left_eq : splitChild? row17503Orientation.signs box17503_7_gram890_run0 0 0 1 8 (123978338667382) false = box17503_7_gram890_left := by decide +kernel

private def box17503_7_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram890_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram890_right : Option (Grid 11) := box17503_7_gram890_rightRows.map Grid.ofRows
private theorem box17503_7_gram890_right_eq : splitChild? row17503Orientation.signs box17503_7_gram890_run0 0 0 1 8 (123978338667382) true = box17503_7_gram890_right := by decide +kernel

private def box17503_7_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram890_left.bind (run row17503Orientation.signs 6 0x817387a171a887a3a3818731))).map Grid.toRows)
private def box17503_7_gram891_run0 : Option (Grid 11) := box17503_7_gram891_run0Rows.map Grid.ofRows
private theorem box17503_7_gram891_run0_eq : (box17503_7_gram890_left.bind (run row17503Orientation.signs 6 0x817387a171a887a3a3818731)) = box17503_7_gram891_run0 := by decide +kernel

private theorem box17503_7_gram891_run : box17503_7_gram890_left.bind (run row17503Orientation.signs 6 0x817387a171a887a3a3818731) = box17503_7_gram891_run0 :=
  box17503_7_gram891_run0_eq

def box17503_7_gram891 : Tree 11 := .close 6 0x817387a171a887a3a3818731
private theorem box17503_7_gram891_checked : box17503_7_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram890_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram891_run (by decide +kernel)

private def box17503_7_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram890_right.bind (run row17503Orientation.signs 8 0x904191845183408184a053a884a1a08140818031))).map Grid.toRows)
private def box17503_7_gram892_run0 : Option (Grid 11) := box17503_7_gram892_run0Rows.map Grid.ofRows
private theorem box17503_7_gram892_run0_eq : (box17503_7_gram890_right.bind (run row17503Orientation.signs 8 0x904191845183408184a053a884a1a08140818031)) = box17503_7_gram892_run0 := by decide +kernel

private def box17503_7_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram892_run0.bind (run row17503Orientation.signs 2 0x90419184))).map Grid.toRows)
private def box17503_7_gram892_run8 : Option (Grid 11) := box17503_7_gram892_run8Rows.map Grid.ofRows
private theorem box17503_7_gram892_run8_eq : (box17503_7_gram892_run0.bind (run row17503Orientation.signs 2 0x90419184)) = box17503_7_gram892_run8 := by decide +kernel

private theorem box17503_7_gram892_run : box17503_7_gram890_right.bind (run row17503Orientation.signs 10 0x904191845183408184a053a884a1a08140818031) = box17503_7_gram892_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904191845183408184a053a884a1a08140818031 box17503_7_gram892_run0_eq (box17503_7_gram892_run8_eq)

private def box17503_7_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram892_run8 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram892_left : Option (Grid 11) := box17503_7_gram892_leftRows.map Grid.ofRows
private theorem box17503_7_gram892_left_eq : splitChild? row17503Orientation.signs box17503_7_gram892_run8 0 0 8 10 (-58271646482077) false = box17503_7_gram892_left := by decide +kernel

private def box17503_7_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram892_run8 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram892_right : Option (Grid 11) := box17503_7_gram892_rightRows.map Grid.ofRows
private theorem box17503_7_gram892_right_eq : splitChild? row17503Orientation.signs box17503_7_gram892_run8 0 0 8 10 (-58271646482077) true = box17503_7_gram892_right := by decide +kernel

private def box17503_7_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram892_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a25175a851a887a3a381))).map Grid.toRows)
private def box17503_7_gram893_run0 : Option (Grid 11) := box17503_7_gram893_run0Rows.map Grid.ofRows
private theorem box17503_7_gram893_run0_eq : (box17503_7_gram892_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a25175a851a887a3a381)) = box17503_7_gram893_run0 := by decide +kernel

private def box17503_7_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram893_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980))).map Grid.toRows)
private def box17503_7_gram893_run8 : Option (Grid 11) := box17503_7_gram893_run8Rows.map Grid.ofRows
private theorem box17503_7_gram893_run8_eq : (box17503_7_gram893_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980)) = box17503_7_gram893_run8 := by decide +kernel

private def box17503_7_gram893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram893_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_7_gram893_run16 : Option (Grid 11) := box17503_7_gram893_run16Rows.map Grid.ofRows
private theorem box17503_7_gram893_run16_eq : (box17503_7_gram893_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_7_gram893_run16 := by decide +kernel

private theorem box17503_7_gram893_run : box17503_7_gram892_left.bind (run row17503Orientation.signs 18 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a25175a851a887a3a381) = box17503_7_gram893_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a25175a851a887a3a381 box17503_7_gram893_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a28572859184978184a082a0a980 box17503_7_gram893_run8_eq (box17503_7_gram893_run16_eq))

def box17503_7_gram893 : Tree 11 := .close 18 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a25175a851a887a3a381
private theorem box17503_7_gram893_checked : box17503_7_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram892_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram893_run (by decide +kernel)

private def box17503_7_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram892_right.bind (run row17503Orientation.signs 8 0x729692857285978182a0958075a850a8a08787a1a25151a89184908487a384a1a381a081408184a0))).map Grid.toRows)
private def box17503_7_gram894_run0 : Option (Grid 11) := box17503_7_gram894_run0Rows.map Grid.ofRows
private theorem box17503_7_gram894_run0_eq : (box17503_7_gram892_right.bind (run row17503Orientation.signs 8 0x729692857285978182a0958075a850a8a08787a1a25151a89184908487a384a1a381a081408184a0)) = box17503_7_gram894_run0 := by decide +kernel

private def box17503_7_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram894_run0.bind (run row17503Orientation.signs 8 0x729692857285978182a0958075a850a8a08787a1a25151a8))).map Grid.toRows)
private def box17503_7_gram894_run8 : Option (Grid 11) := box17503_7_gram894_run8Rows.map Grid.ofRows
private theorem box17503_7_gram894_run8_eq : (box17503_7_gram894_run0.bind (run row17503Orientation.signs 8 0x729692857285978182a0958075a850a8a08787a1a25151a8)) = box17503_7_gram894_run8 := by decide +kernel

private def box17503_7_gram894_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram894_run8.bind (run row17503Orientation.signs 4 0x7296928572859781))).map Grid.toRows)
private def box17503_7_gram894_run16 : Option (Grid 11) := box17503_7_gram894_run16Rows.map Grid.ofRows
private theorem box17503_7_gram894_run16_eq : (box17503_7_gram894_run8.bind (run row17503Orientation.signs 4 0x7296928572859781)) = box17503_7_gram894_run16 := by decide +kernel

private theorem box17503_7_gram894_run : box17503_7_gram892_right.bind (run row17503Orientation.signs 20 0x729692857285978182a0958075a850a8a08787a1a25151a89184908487a384a1a381a081408184a0) = box17503_7_gram894_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x729692857285978182a0958075a850a8a08787a1a25151a89184908487a384a1a381a081408184a0 box17503_7_gram894_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x729692857285978182a0958075a850a8a08787a1a25151a8 box17503_7_gram894_run8_eq (box17503_7_gram894_run16_eq))

def box17503_7_gram894 : Tree 11 := .close 20 0x729692857285978182a0958075a850a8a08787a1a25151a89184908487a384a1a381a081408184a0
private theorem box17503_7_gram894_checked : box17503_7_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram892_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram894_run (by decide +kernel)

def box17503_7_gram892 : Tree 11 := .split 10 0x904191845183408184a053a884a1a08140818031 8 10 (-58271646482077) box17503_7_gram893 box17503_7_gram894
private theorem box17503_7_gram892_checked : box17503_7_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram890_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram892_run box17503_7_gram892_left_eq box17503_7_gram892_right_eq box17503_7_gram893_checked box17503_7_gram894_checked

def box17503_7_gram890 : Tree 11 := .split 3 0x40a1a083a381 1 8 (123978338667382) box17503_7_gram891 box17503_7_gram892
private theorem box17503_7_gram890_checked : box17503_7_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram880_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram890_run box17503_7_gram890_left_eq box17503_7_gram890_right_eq box17503_7_gram891_checked box17503_7_gram892_checked

def box17503_7_gram880 : Tree 11 := .split 1 0xa371 8 10 (-70943010843553) box17503_7_gram881 box17503_7_gram890
private theorem box17503_7_gram880_checked : box17503_7_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram879_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram880_run box17503_7_gram880_left_eq box17503_7_gram880_right_eq box17503_7_gram881_checked box17503_7_gram890_checked

private def box17503_7_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram879_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_7_gram895_run0 : Option (Grid 11) := box17503_7_gram895_run0Rows.map Grid.ofRows
private theorem box17503_7_gram895_run0_eq : (box17503_7_gram879_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_7_gram895_run0 := by decide +kernel

private theorem box17503_7_gram895_run : box17503_7_gram879_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_7_gram895_run0 :=
  box17503_7_gram895_run0_eq

private def box17503_7_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram895_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram895_left : Option (Grid 11) := box17503_7_gram895_leftRows.map Grid.ofRows
private theorem box17503_7_gram895_left_eq : splitChild? row17503Orientation.signs box17503_7_gram895_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram895_left := by decide +kernel

private def box17503_7_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram895_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram895_right : Option (Grid 11) := box17503_7_gram895_rightRows.map Grid.ofRows
private theorem box17503_7_gram895_right_eq : splitChild? row17503Orientation.signs box17503_7_gram895_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram895_right := by decide +kernel

private theorem box17503_7_gram896_run : box17503_7_gram895_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram895_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram895_left

private def box17503_7_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram895_left 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram896_left : Option (Grid 11) := box17503_7_gram896_leftRows.map Grid.ofRows
private theorem box17503_7_gram896_left_eq : splitChild? row17503Orientation.signs box17503_7_gram895_left 0 0 1 8 (123978338667382) false = box17503_7_gram896_left := by decide +kernel

private def box17503_7_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram895_left 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram896_right : Option (Grid 11) := box17503_7_gram896_rightRows.map Grid.ofRows
private theorem box17503_7_gram896_right_eq : splitChild? row17503Orientation.signs box17503_7_gram895_left 0 0 1 8 (123978338667382) true = box17503_7_gram896_right := by decide +kernel

private def box17503_7_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram896_left.bind (run row17503Orientation.signs 8 0x51989184958090844081904184a09184408184a050a840a1a0818031))).map Grid.toRows)
private def box17503_7_gram897_run0 : Option (Grid 11) := box17503_7_gram897_run0Rows.map Grid.ofRows
private theorem box17503_7_gram897_run0_eq : (box17503_7_gram896_left.bind (run row17503Orientation.signs 8 0x51989184958090844081904184a09184408184a050a840a1a0818031)) = box17503_7_gram897_run0 := by decide +kernel

private def box17503_7_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram897_run0.bind (run row17503Orientation.signs 6 0x519891849580908440819041))).map Grid.toRows)
private def box17503_7_gram897_run8 : Option (Grid 11) := box17503_7_gram897_run8Rows.map Grid.ofRows
private theorem box17503_7_gram897_run8_eq : (box17503_7_gram897_run0.bind (run row17503Orientation.signs 6 0x519891849580908440819041)) = box17503_7_gram897_run8 := by decide +kernel

private theorem box17503_7_gram897_run : box17503_7_gram896_left.bind (run row17503Orientation.signs 14 0x51989184958090844081904184a09184408184a050a840a1a0818031) = box17503_7_gram897_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51989184958090844081904184a09184408184a050a840a1a0818031 box17503_7_gram897_run0_eq (box17503_7_gram897_run8_eq)

private def box17503_7_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram897_run8 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram897_left : Option (Grid 11) := box17503_7_gram897_leftRows.map Grid.ofRows
private theorem box17503_7_gram897_left_eq : splitChild? row17503Orientation.signs box17503_7_gram897_run8 0 0 1 10 (134299832650932) false = box17503_7_gram897_left := by decide +kernel

private def box17503_7_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram897_run8 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram897_right : Option (Grid 11) := box17503_7_gram897_rightRows.map Grid.ofRows
private theorem box17503_7_gram897_right_eq : splitChild? row17503Orientation.signs box17503_7_gram897_run8 0 0 1 10 (134299832650932) true = box17503_7_gram897_right := by decide +kernel

private def box17503_7_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram897_left.bind (run row17503Orientation.signs 7 0x4081a25184a051a887a3a381a081))).map Grid.toRows)
private def box17503_7_gram898_run0 : Option (Grid 11) := box17503_7_gram898_run0Rows.map Grid.ofRows
private theorem box17503_7_gram898_run0_eq : (box17503_7_gram897_left.bind (run row17503Orientation.signs 7 0x4081a25184a051a887a3a381a081)) = box17503_7_gram898_run0 := by decide +kernel

private theorem box17503_7_gram898_run : box17503_7_gram897_left.bind (run row17503Orientation.signs 7 0x4081a25184a051a887a3a381a081) = box17503_7_gram898_run0 :=
  box17503_7_gram898_run0_eq

private def box17503_7_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram898_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram898_left : Option (Grid 11) := box17503_7_gram898_leftRows.map Grid.ofRows
private theorem box17503_7_gram898_left_eq : splitChild? row17503Orientation.signs box17503_7_gram898_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram898_left := by decide +kernel

private def box17503_7_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram898_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram898_right : Option (Grid 11) := box17503_7_gram898_rightRows.map Grid.ofRows
private theorem box17503_7_gram898_right_eq : splitChild? row17503Orientation.signs box17503_7_gram898_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram898_right := by decide +kernel

private def box17503_7_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram898_left.bind (run row17503Orientation.signs 8 0x93212130321021a9219772969276918492a1a98197819381a2517251873184a0215075a851a850a89184718387a1408184a0))).map Grid.toRows)
private def box17503_7_gram899_run0 : Option (Grid 11) := box17503_7_gram899_run0Rows.map Grid.ofRows
private theorem box17503_7_gram899_run0_eq : (box17503_7_gram898_left.bind (run row17503Orientation.signs 8 0x93212130321021a9219772969276918492a1a98197819381a2517251873184a0215075a851a850a89184718387a1408184a0)) = box17503_7_gram899_run0 := by decide +kernel

private def box17503_7_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram899_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9219772969276918492a1a98197819381a2517251873184a02150))).map Grid.toRows)
private def box17503_7_gram899_run8 : Option (Grid 11) := box17503_7_gram899_run8Rows.map Grid.ofRows
private theorem box17503_7_gram899_run8_eq : (box17503_7_gram899_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9219772969276918492a1a98197819381a2517251873184a02150)) = box17503_7_gram899_run8 := by decide +kernel

private def box17503_7_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram899_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9219772969276918492a1))).map Grid.toRows)
private def box17503_7_gram899_run16 : Option (Grid 11) := box17503_7_gram899_run16Rows.map Grid.ofRows
private theorem box17503_7_gram899_run16_eq : (box17503_7_gram899_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9219772969276918492a1)) = box17503_7_gram899_run16 := by decide +kernel

private def box17503_7_gram899_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram899_run16.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_7_gram899_run24 : Option (Grid 11) := box17503_7_gram899_run24Rows.map Grid.ofRows
private theorem box17503_7_gram899_run24_eq : (box17503_7_gram899_run16.bind (run row17503Orientation.signs 1 0x9321)) = box17503_7_gram899_run24 := by decide +kernel

private theorem box17503_7_gram899_run : box17503_7_gram898_left.bind (run row17503Orientation.signs 25 0x93212130321021a9219772969276918492a1a98197819381a2517251873184a0215075a851a850a89184718387a1408184a0) = box17503_7_gram899_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93212130321021a9219772969276918492a1a98197819381a2517251873184a0215075a851a850a89184718387a1408184a0 box17503_7_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93212130321021a9219772969276918492a1a98197819381a2517251873184a02150 box17503_7_gram899_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93212130321021a9219772969276918492a1 box17503_7_gram899_run16_eq (box17503_7_gram899_run24_eq)))

def box17503_7_gram899 : Tree 11 := .close 25 0x93212130321021a9219772969276918492a1a98197819381a2517251873184a0215075a851a850a89184718387a1408184a0
private theorem box17503_7_gram899_checked : box17503_7_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram898_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram899_run (by decide +kernel)

private def box17503_7_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram898_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184718387a175a1978184a082a0958075a851a850a8a2859184908487a3a381a081408184a082a0))).map Grid.toRows)
private def box17503_7_gram900_run0 : Option (Grid 11) := box17503_7_gram900_run0Rows.map Grid.ofRows
private theorem box17503_7_gram900_run0_eq : (box17503_7_gram898_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184718387a175a1978184a082a0958075a851a850a8a2859184908487a3a381a081408184a082a0)) = box17503_7_gram900_run0 := by decide +kernel

private def box17503_7_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram900_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184718387a175a1978184a082a0958075a851a850a8a285))).map Grid.toRows)
private def box17503_7_gram900_run8 : Option (Grid 11) := box17503_7_gram900_run8Rows.map Grid.ofRows
private theorem box17503_7_gram900_run8_eq : (box17503_7_gram900_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184718387a175a1978184a082a0958075a851a850a8a285)) = box17503_7_gram900_run8 := by decide +kernel

private def box17503_7_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram900_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184718387a175a1))).map Grid.toRows)
private def box17503_7_gram900_run16 : Option (Grid 11) := box17503_7_gram900_run16Rows.map Grid.ofRows
private theorem box17503_7_gram900_run16_eq : (box17503_7_gram900_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184718387a175a1)) = box17503_7_gram900_run16 := by decide +kernel

private def box17503_7_gram900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram900_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_7_gram900_run24 : Option (Grid 11) := box17503_7_gram900_run24Rows.map Grid.ofRows
private theorem box17503_7_gram900_run24_eq : (box17503_7_gram900_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_7_gram900_run24 := by decide +kernel

private theorem box17503_7_gram900_run : box17503_7_gram898_right.bind (run row17503Orientation.signs 27 0x21a7219772969276a285928572859184718387a175a1978184a082a0958075a851a850a8a2859184908487a3a381a081408184a082a0) = box17503_7_gram900_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a285928572859184718387a175a1978184a082a0958075a851a850a8a2859184908487a3a381a081408184a082a0 box17503_7_gram900_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285928572859184718387a175a1978184a082a0958075a851a850a8a285 box17503_7_gram900_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285928572859184718387a175a1 box17503_7_gram900_run16_eq (box17503_7_gram900_run24_eq)))

def box17503_7_gram900 : Tree 11 := .close 27 0x21a7219772969276a285928572859184718387a175a1978184a082a0958075a851a850a8a2859184908487a3a381a081408184a082a0
private theorem box17503_7_gram900_checked : box17503_7_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram898_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram900_run (by decide +kernel)

def box17503_7_gram898 : Tree 11 := .split 7 0x4081a25184a051a887a3a381a081 8 10 (-83614375205029) box17503_7_gram899 box17503_7_gram900
private theorem box17503_7_gram898_checked : box17503_7_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram897_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram898_run box17503_7_gram898_left_eq box17503_7_gram898_right_eq box17503_7_gram899_checked box17503_7_gram900_checked

private def box17503_7_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram897_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041))).map Grid.toRows)
private def box17503_7_gram901_run0 : Option (Grid 11) := box17503_7_gram901_run0Rows.map Grid.ofRows
private theorem box17503_7_gram901_run0_eq : (box17503_7_gram897_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041)) = box17503_7_gram901_run0 := by decide +kernel

private theorem box17503_7_gram901_run : box17503_7_gram897_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041) = box17503_7_gram901_run0 :=
  box17503_7_gram901_run0_eq

private def box17503_7_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram901_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram901_left : Option (Grid 11) := box17503_7_gram901_leftRows.map Grid.ofRows
private theorem box17503_7_gram901_left_eq : splitChild? row17503Orientation.signs box17503_7_gram901_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram901_left := by decide +kernel

private def box17503_7_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram901_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram901_right : Option (Grid 11) := box17503_7_gram901_rightRows.map Grid.ofRows
private theorem box17503_7_gram901_right_eq : splitChild? row17503Orientation.signs box17503_7_gram901_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram901_right := by decide +kernel

private def box17503_7_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram901_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918482a0a25184a051a8))).map Grid.toRows)
private def box17503_7_gram902_run0 : Option (Grid 11) := box17503_7_gram902_run0Rows.map Grid.ofRows
private theorem box17503_7_gram902_run0_eq : (box17503_7_gram901_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918482a0a25184a051a8)) = box17503_7_gram902_run0 := by decide +kernel

private def box17503_7_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram902_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_7_gram902_run8 : Option (Grid 11) := box17503_7_gram902_run8Rows.map Grid.ofRows
private theorem box17503_7_gram902_run8_eq : (box17503_7_gram902_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_7_gram902_run8 := by decide +kernel

private theorem box17503_7_gram902_run : box17503_7_gram901_left.bind (run row17503Orientation.signs 12 0x809490a2905292a1a98121a0a285918482a0a25184a051a8) = box17503_7_gram902_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a98121a0a285918482a0a25184a051a8 box17503_7_gram902_run0_eq (box17503_7_gram902_run8_eq)

def box17503_7_gram902 : Tree 11 := .close 12 0x809490a2905292a1a98121a0a285918482a0a25184a051a8
private theorem box17503_7_gram902_checked : box17503_7_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram901_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram902_run (by decide +kernel)

private def box17503_7_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram901_right.bind (run row17503Orientation.signs 8 0x21a7a28772969276a285928572859543978193814381873182a021a075a8a2859184718387a154a184a082a053a851a887a3a381a081))).map Grid.toRows)
private def box17503_7_gram903_run0 : Option (Grid 11) := box17503_7_gram903_run0Rows.map Grid.ofRows
private theorem box17503_7_gram903_run0_eq : (box17503_7_gram901_right.bind (run row17503Orientation.signs 8 0x21a7a28772969276a285928572859543978193814381873182a021a075a8a2859184718387a154a184a082a053a851a887a3a381a081)) = box17503_7_gram903_run0 := by decide +kernel

private def box17503_7_gram903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram903_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a285928572859543978193814381873182a021a075a8a2859184718387a1))).map Grid.toRows)
private def box17503_7_gram903_run8 : Option (Grid 11) := box17503_7_gram903_run8Rows.map Grid.ofRows
private theorem box17503_7_gram903_run8_eq : (box17503_7_gram903_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a285928572859543978193814381873182a021a075a8a2859184718387a1)) = box17503_7_gram903_run8 := by decide +kernel

private def box17503_7_gram903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram903_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a285928572859543978193814381))).map Grid.toRows)
private def box17503_7_gram903_run16 : Option (Grid 11) := box17503_7_gram903_run16Rows.map Grid.ofRows
private theorem box17503_7_gram903_run16_eq : (box17503_7_gram903_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a285928572859543978193814381)) = box17503_7_gram903_run16 := by decide +kernel

private def box17503_7_gram903_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram903_run16.bind (run row17503Orientation.signs 3 0x21a7a2877296))).map Grid.toRows)
private def box17503_7_gram903_run24 : Option (Grid 11) := box17503_7_gram903_run24Rows.map Grid.ofRows
private theorem box17503_7_gram903_run24_eq : (box17503_7_gram903_run16.bind (run row17503Orientation.signs 3 0x21a7a2877296)) = box17503_7_gram903_run24 := by decide +kernel

private theorem box17503_7_gram903_run : box17503_7_gram901_right.bind (run row17503Orientation.signs 27 0x21a7a28772969276a285928572859543978193814381873182a021a075a8a2859184718387a154a184a082a053a851a887a3a381a081) = box17503_7_gram903_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7a28772969276a285928572859543978193814381873182a021a075a8a2859184718387a154a184a082a053a851a887a3a381a081 box17503_7_gram903_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7a28772969276a285928572859543978193814381873182a021a075a8a2859184718387a1 box17503_7_gram903_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7a28772969276a285928572859543978193814381 box17503_7_gram903_run16_eq (box17503_7_gram903_run24_eq)))

def box17503_7_gram903 : Tree 11 := .close 27 0x21a7a28772969276a285928572859543978193814381873182a021a075a8a2859184718387a154a184a082a053a851a887a3a381a081
private theorem box17503_7_gram903_checked : box17503_7_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram901_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram903_run (by decide +kernel)

def box17503_7_gram901 : Tree 11 := .split 4 0xa25151a851a4a041 8 10 (-83614375205029) box17503_7_gram902 box17503_7_gram903
private theorem box17503_7_gram901_checked : box17503_7_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram897_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram901_run box17503_7_gram901_left_eq box17503_7_gram901_right_eq box17503_7_gram902_checked box17503_7_gram903_checked

def box17503_7_gram897 : Tree 11 := .split 14 0x51989184958090844081904184a09184408184a050a840a1a0818031 1 10 (134299832650932) box17503_7_gram898 box17503_7_gram901
private theorem box17503_7_gram897_checked : box17503_7_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram896_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram897_run box17503_7_gram897_left_eq box17503_7_gram897_right_eq box17503_7_gram898_checked box17503_7_gram901_checked

private def box17503_7_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram896_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram904_run0 : Option (Grid 11) := box17503_7_gram904_run0Rows.map Grid.ofRows
private theorem box17503_7_gram904_run0_eq : (box17503_7_gram896_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram904_run0 := by decide +kernel

private theorem box17503_7_gram904_run : box17503_7_gram896_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram904_run0 :=
  box17503_7_gram904_run0_eq

private def box17503_7_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram904_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram904_left : Option (Grid 11) := box17503_7_gram904_leftRows.map Grid.ofRows
private theorem box17503_7_gram904_left_eq : splitChild? row17503Orientation.signs box17503_7_gram904_run0 0 0 1 10 (134299832650932) false = box17503_7_gram904_left := by decide +kernel

private def box17503_7_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram904_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram904_right : Option (Grid 11) := box17503_7_gram904_rightRows.map Grid.ofRows
private theorem box17503_7_gram904_right_eq : splitChild? row17503Orientation.signs box17503_7_gram904_run0 0 0 1 10 (134299832650932) true = box17503_7_gram904_right := by decide +kernel

private def box17503_7_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram904_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_7_gram905_run0 : Option (Grid 11) := box17503_7_gram905_run0Rows.map Grid.ofRows
private theorem box17503_7_gram905_run0_eq : (box17503_7_gram904_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_7_gram905_run0 := by decide +kernel

private theorem box17503_7_gram905_run : box17503_7_gram904_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_7_gram905_run0 :=
  box17503_7_gram905_run0_eq

private def box17503_7_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram905_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram905_left : Option (Grid 11) := box17503_7_gram905_leftRows.map Grid.ofRows
private theorem box17503_7_gram905_left_eq : splitChild? row17503Orientation.signs box17503_7_gram905_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram905_left := by decide +kernel

private def box17503_7_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram905_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram905_right : Option (Grid 11) := box17503_7_gram905_rightRows.map Grid.ofRows
private theorem box17503_7_gram905_right_eq : splitChild? row17503Orientation.signs box17503_7_gram905_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram905_right := by decide +kernel

private def box17503_7_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram905_left.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a082a5605254a1a25153a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_7_gram906_run0 : Option (Grid 11) := box17503_7_gram906_run0Rows.map Grid.ofRows
private theorem box17503_7_gram906_run0_eq : (box17503_7_gram905_left.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a082a5605254a1a25153a851a850a8918484a1a381a081)) = box17503_7_gram906_run0 := by decide +kernel

private def box17503_7_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram906_run0.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a082a5605254a1))).map Grid.toRows)
private def box17503_7_gram906_run8 : Option (Grid 11) := box17503_7_gram906_run8Rows.map Grid.ofRows
private theorem box17503_7_gram906_run8_eq : (box17503_7_gram906_run0.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a082a5605254a1)) = box17503_7_gram906_run8 := by decide +kernel

private def box17503_7_gram906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram906_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_7_gram906_run16 : Option (Grid 11) := box17503_7_gram906_run16Rows.map Grid.ofRows
private theorem box17503_7_gram906_run16_eq : (box17503_7_gram906_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_7_gram906_run16 := by decide +kernel

private theorem box17503_7_gram906_run : box17503_7_gram905_left.bind (run row17503Orientation.signs 17 0x82a021a0a28582a0a28582a082a5605254a1a25153a851a850a8918484a1a381a081) = box17503_7_gram906_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a021a0a28582a0a28582a082a5605254a1a25153a851a850a8918484a1a381a081 box17503_7_gram906_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a021a0a28582a0a28582a082a5605254a1 box17503_7_gram906_run8_eq (box17503_7_gram906_run16_eq))

private def box17503_7_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram906_run16 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram906_left : Option (Grid 11) := box17503_7_gram906_leftRows.map Grid.ofRows
private theorem box17503_7_gram906_left_eq : splitChild? row17503Orientation.signs box17503_7_gram906_run16 0 0 1 8 (136258057965871) false = box17503_7_gram906_left := by decide +kernel

private def box17503_7_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram906_run16 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram906_right : Option (Grid 11) := box17503_7_gram906_rightRows.map Grid.ofRows
private theorem box17503_7_gram906_right_eq : splitChild? row17503Orientation.signs box17503_7_gram906_run16 0 0 1 8 (136258057965871) true = box17503_7_gram906_right := by decide +kernel

private def box17503_7_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram906_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a92050a89285918490849083954350a2906284a192a1a98193814381a08140818031))).map Grid.toRows)
private def box17503_7_gram907_run0 : Option (Grid 11) := box17503_7_gram907_run0Rows.map Grid.ofRows
private theorem box17503_7_gram907_run0_eq : (box17503_7_gram906_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a92050a89285918490849083954350a2906284a192a1a98193814381a08140818031)) = box17503_7_gram907_run0 := by decide +kernel

private def box17503_7_gram907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram907_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a92050a89285918490849083954350a29062))).map Grid.toRows)
private def box17503_7_gram907_run8 : Option (Grid 11) := box17503_7_gram907_run8Rows.map Grid.ofRows
private theorem box17503_7_gram907_run8_eq : (box17503_7_gram907_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a92050a89285918490849083954350a29062)) = box17503_7_gram907_run8 := by decide +kernel

private def box17503_7_gram907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram907_run8.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a920))).map Grid.toRows)
private def box17503_7_gram907_run16 : Option (Grid 11) := box17503_7_gram907_run16Rows.map Grid.ofRows
private theorem box17503_7_gram907_run16_eq : (box17503_7_gram907_run8.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a920)) = box17503_7_gram907_run16 := by decide +kernel

private def box17503_7_gram907_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram907_run16.bind (run row17503Orientation.signs 1 0x5092))).map Grid.toRows)
private def box17503_7_gram907_run24 : Option (Grid 11) := box17503_7_gram907_run24Rows.map Grid.ofRows
private theorem box17503_7_gram907_run24_eq : (box17503_7_gram907_run16.bind (run row17503Orientation.signs 1 0x5092)) = box17503_7_gram907_run24 := by decide +kernel

private theorem box17503_7_gram907_run : box17503_7_gram906_left.bind (run row17503Orientation.signs 25 0x50929582905292a1a981a92182a021a0a92050a89285918490849083954350a2906284a192a1a98193814381a08140818031) = box17503_7_gram907_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x50929582905292a1a981a92182a021a0a92050a89285918490849083954350a2906284a192a1a98193814381a08140818031 box17503_7_gram907_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x50929582905292a1a981a92182a021a0a92050a89285918490849083954350a29062 box17503_7_gram907_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x50929582905292a1a981a92182a021a0a920 box17503_7_gram907_run16_eq (box17503_7_gram907_run24_eq)))

def box17503_7_gram907 : Tree 11 := .close 25 0x50929582905292a1a981a92182a021a0a92050a89285918490849083954350a2906284a192a1a98193814381a08140818031
private theorem box17503_7_gram907_checked : box17503_7_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram906_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram907_run (by decide +kernel)

private def box17503_7_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram906_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09184954391a284a1a98193814381a081))).map Grid.toRows)
private def box17503_7_gram908_run0 : Option (Grid 11) := box17503_7_gram908_run0Rows.map Grid.ofRows
private theorem box17503_7_gram908_run0_eq : (box17503_7_gram906_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09184954391a284a1a98193814381a081)) = box17503_7_gram908_run0 := by decide +kernel

private def box17503_7_gram908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram908_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a14081a94121a0))).map Grid.toRows)
private def box17503_7_gram908_run8 : Option (Grid 11) := box17503_7_gram908_run8Rows.map Grid.ofRows
private theorem box17503_7_gram908_run8_eq : (box17503_7_gram908_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a14081a94121a0)) = box17503_7_gram908_run8 := by decide +kernel

private theorem box17503_7_gram908_run : box17503_7_gram906_right.bind (run row17503Orientation.signs 15 0x809490a2905292a14081a94121a09184954391a284a1a98193814381a081) = box17503_7_gram908_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a14081a94121a09184954391a284a1a98193814381a081 box17503_7_gram908_run0_eq (box17503_7_gram908_run8_eq)

def box17503_7_gram908 : Tree 11 := .close 15 0x809490a2905292a14081a94121a09184954391a284a1a98193814381a081
private theorem box17503_7_gram908_checked : box17503_7_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram906_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram908_run (by decide +kernel)

def box17503_7_gram906 : Tree 11 := .split 17 0x82a021a0a28582a0a28582a082a5605254a1a25153a851a850a8918484a1a381a081 1 8 (136258057965871) box17503_7_gram907 box17503_7_gram908
private theorem box17503_7_gram906_checked : box17503_7_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram905_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram906_run box17503_7_gram906_left_eq box17503_7_gram906_right_eq box17503_7_gram907_checked box17503_7_gram908_checked

private def box17503_7_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram905_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a042a021a0a285918484a082a0a28582a087a14081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram909_run0 : Option (Grid 11) := box17503_7_gram909_run0Rows.map Grid.ofRows
private theorem box17503_7_gram909_run0_eq : (box17503_7_gram905_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a042a021a0a285918484a082a0a28582a087a14081a25151a887a384a1a381a081)) = box17503_7_gram909_run0 := by decide +kernel

private def box17503_7_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram909_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a042a021a0a285918484a082a0a28582a0))).map Grid.toRows)
private def box17503_7_gram909_run8 : Option (Grid 11) := box17503_7_gram909_run8Rows.map Grid.ofRows
private theorem box17503_7_gram909_run8_eq : (box17503_7_gram909_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a042a021a0a285918484a082a0a28582a0)) = box17503_7_gram909_run8 := by decide +kernel

private def box17503_7_gram909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram909_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a0))).map Grid.toRows)
private def box17503_7_gram909_run16 : Option (Grid 11) := box17503_7_gram909_run16Rows.map Grid.ofRows
private theorem box17503_7_gram909_run16_eq : (box17503_7_gram909_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978182a0)) = box17503_7_gram909_run16 := by decide +kernel

private def box17503_7_gram909_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram909_run16.bind (run row17503Orientation.signs 2 0xa14221a0))).map Grid.toRows)
private def box17503_7_gram909_run24 : Option (Grid 11) := box17503_7_gram909_run24Rows.map Grid.ofRows
private theorem box17503_7_gram909_run24_eq : (box17503_7_gram909_run16.bind (run row17503Orientation.signs 2 0xa14221a0)) = box17503_7_gram909_run24 := by decide +kernel

private theorem box17503_7_gram909_run : box17503_7_gram905_right.bind (run row17503Orientation.signs 26 0xa14221a042989276a28592a172a1a981978182a042a021a0a285918484a082a0a28582a087a14081a25151a887a384a1a381a081) = box17503_7_gram909_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa14221a042989276a28592a172a1a981978182a042a021a0a285918484a082a0a28582a087a14081a25151a887a384a1a381a081 box17503_7_gram909_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa14221a042989276a28592a172a1a981978182a042a021a0a285918484a082a0a28582a0 box17503_7_gram909_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa14221a042989276a28592a172a1a981978182a0 box17503_7_gram909_run16_eq (box17503_7_gram909_run24_eq)))

def box17503_7_gram909 : Tree 11 := .close 26 0xa14221a042989276a28592a172a1a981978182a042a021a0a285918484a082a0a28582a087a14081a25151a887a384a1a381a081
private theorem box17503_7_gram909_checked : box17503_7_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram905_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram909_run (by decide +kernel)

def box17503_7_gram905 : Tree 11 := .split 1 0xa371 8 10 (-83614375205029) box17503_7_gram906 box17503_7_gram909
private theorem box17503_7_gram905_checked : box17503_7_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram904_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram905_run box17503_7_gram905_left_eq box17503_7_gram905_right_eq box17503_7_gram906_checked box17503_7_gram909_checked

private def box17503_7_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram904_right.bind (run row17503Orientation.signs 3 0xa03191a4a381))).map Grid.toRows)
private def box17503_7_gram910_run0 : Option (Grid 11) := box17503_7_gram910_run0Rows.map Grid.ofRows
private theorem box17503_7_gram910_run0_eq : (box17503_7_gram904_right.bind (run row17503Orientation.signs 3 0xa03191a4a381)) = box17503_7_gram910_run0 := by decide +kernel

private theorem box17503_7_gram910_run : box17503_7_gram904_right.bind (run row17503Orientation.signs 3 0xa03191a4a381) = box17503_7_gram910_run0 :=
  box17503_7_gram910_run0_eq

private def box17503_7_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram910_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram910_left : Option (Grid 11) := box17503_7_gram910_leftRows.map Grid.ofRows
private theorem box17503_7_gram910_left_eq : splitChild? row17503Orientation.signs box17503_7_gram910_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram910_left := by decide +kernel

private def box17503_7_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram910_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram910_right : Option (Grid 11) := box17503_7_gram910_rightRows.map Grid.ofRows
private theorem box17503_7_gram910_right_eq : splitChild? row17503Orientation.signs box17503_7_gram910_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram910_right := by decide +kernel

private def box17503_7_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram910_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a851a884a1a081))).map Grid.toRows)
private def box17503_7_gram911_run0 : Option (Grid 11) := box17503_7_gram911_run0Rows.map Grid.ofRows
private theorem box17503_7_gram911_run0_eq : (box17503_7_gram910_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a851a884a1a081)) = box17503_7_gram911_run0 := by decide +kernel

private def box17503_7_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram911_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859031))).map Grid.toRows)
private def box17503_7_gram911_run8 : Option (Grid 11) := box17503_7_gram911_run8Rows.map Grid.ofRows
private theorem box17503_7_gram911_run8_eq : (box17503_7_gram911_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859031)) = box17503_7_gram911_run8 := by decide +kernel

private theorem box17503_7_gram911_run : box17503_7_gram910_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a285903182a054a19381a25153a851a884a1a081) = box17503_7_gram911_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a285903182a054a19381a25153a851a884a1a081 box17503_7_gram911_run0_eq (box17503_7_gram911_run8_eq)

private def box17503_7_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram911_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram911_left : Option (Grid 11) := box17503_7_gram911_leftRows.map Grid.ofRows
private theorem box17503_7_gram911_left_eq : splitChild? row17503Orientation.signs box17503_7_gram911_run8 0 0 1 8 (136258057965871) false = box17503_7_gram911_left := by decide +kernel

private def box17503_7_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram911_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram911_right : Option (Grid 11) := box17503_7_gram911_rightRows.map Grid.ofRows
private theorem box17503_7_gram911_right_eq : splitChild? row17503Orientation.signs box17503_7_gram911_run8 0 0 1 8 (136258057965871) true = box17503_7_gram911_right := by decide +kernel

private def box17503_7_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram911_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a14381a0818031))).map Grid.toRows)
private def box17503_7_gram912_run0 : Option (Grid 11) := box17503_7_gram912_run0Rows.map Grid.ofRows
private theorem box17503_7_gram912_run0_eq : (box17503_7_gram911_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a14381a0818031)) = box17503_7_gram912_run0 := by decide +kernel

private def box17503_7_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram912_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081))).map Grid.toRows)
private def box17503_7_gram912_run8 : Option (Grid 11) := box17503_7_gram912_run8Rows.map Grid.ofRows
private theorem box17503_7_gram912_run8_eq : (box17503_7_gram912_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081)) = box17503_7_gram912_run8 := by decide +kernel

private theorem box17503_7_gram912_run : box17503_7_gram911_left.bind (run row17503Orientation.signs 14 0x809490a2905292a1a981408121a050a89184954384a14381a0818031) = box17503_7_gram912_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a981408121a050a89184954384a14381a0818031 box17503_7_gram912_run0_eq (box17503_7_gram912_run8_eq)

def box17503_7_gram912 : Tree 11 := .close 14 0x809490a2905292a1a981408121a050a89184954384a14381a0818031
private theorem box17503_7_gram912_checked : box17503_7_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram911_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram912_run (by decide +kernel)

private def box17503_7_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram911_right.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1908182a021a091a850a891849084a943954384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram913_run0 : Option (Grid 11) := box17503_7_gram913_run0Rows.map Grid.ofRows
private theorem box17503_7_gram913_run0_eq : (box17503_7_gram911_right.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1908182a021a091a850a891849084a943954384a140a1a981a38193814381a0818031)) = box17503_7_gram913_run0 := by decide +kernel

private def box17503_7_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram913_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1908182a021a091a850a891849084a9439543))).map Grid.toRows)
private def box17503_7_gram913_run8 : Option (Grid 11) := box17503_7_gram913_run8Rows.map Grid.ofRows
private theorem box17503_7_gram913_run8_eq : (box17503_7_gram913_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1908182a021a091a850a891849084a9439543)) = box17503_7_gram913_run8 := by decide +kernel

private def box17503_7_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram913_run8.bind (run row17503Orientation.signs 7 0xa9419180a920a285905292a19081))).map Grid.toRows)
private def box17503_7_gram913_run16 : Option (Grid 11) := box17503_7_gram913_run16Rows.map Grid.ofRows
private theorem box17503_7_gram913_run16_eq : (box17503_7_gram913_run8.bind (run row17503Orientation.signs 7 0xa9419180a920a285905292a19081)) = box17503_7_gram913_run16 := by decide +kernel

private theorem box17503_7_gram913_run : box17503_7_gram911_right.bind (run row17503Orientation.signs 23 0xa9419180a920a285905292a1908182a021a091a850a891849084a943954384a140a1a981a38193814381a0818031) = box17503_7_gram913_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa9419180a920a285905292a1908182a021a091a850a891849084a943954384a140a1a981a38193814381a0818031 box17503_7_gram913_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa9419180a920a285905292a1908182a021a091a850a891849084a9439543 box17503_7_gram913_run8_eq (box17503_7_gram913_run16_eq))

def box17503_7_gram913 : Tree 11 := .close 23 0xa9419180a920a285905292a1908182a021a091a850a891849084a943954384a140a1a981a38193814381a0818031
private theorem box17503_7_gram913_checked : box17503_7_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram911_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram913_run (by decide +kernel)

def box17503_7_gram911 : Tree 11 := .split 14 0xa28582a0a28582a0a285903182a054a19381a25153a851a884a1a081 1 8 (136258057965871) box17503_7_gram912 box17503_7_gram913
private theorem box17503_7_gram911_checked : box17503_7_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram910_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram911_run box17503_7_gram911_left_eq box17503_7_gram911_right_eq box17503_7_gram912_checked box17503_7_gram913_checked

private def box17503_7_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram910_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a251904153a851a840a1a081))).map Grid.toRows)
private def box17503_7_gram914_run0 : Option (Grid 11) := box17503_7_gram914_run0Rows.map Grid.ofRows
private theorem box17503_7_gram914_run0_eq : (box17503_7_gram910_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a251904153a851a840a1a081)) = box17503_7_gram914_run0 := by decide +kernel

private def box17503_7_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram914_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_7_gram914_run8 : Option (Grid 11) := box17503_7_gram914_run8Rows.map Grid.ofRows
private theorem box17503_7_gram914_run8_eq : (box17503_7_gram914_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_7_gram914_run8 := by decide +kernel

private theorem box17503_7_gram914_run : box17503_7_gram910_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a054a1a251904153a851a840a1a081) = box17503_7_gram914_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a054a1a251904153a851a840a1a081 box17503_7_gram914_run0_eq (box17503_7_gram914_run8_eq)

private def box17503_7_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram914_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram914_left : Option (Grid 11) := box17503_7_gram914_leftRows.map Grid.ofRows
private theorem box17503_7_gram914_left_eq : splitChild? row17503Orientation.signs box17503_7_gram914_run8 0 0 1 8 (136258057965871) false = box17503_7_gram914_left := by decide +kernel

private def box17503_7_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram914_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram914_right : Option (Grid 11) := box17503_7_gram914_rightRows.map Grid.ofRows
private theorem box17503_7_gram914_right_eq : splitChild? row17503Orientation.signs box17503_7_gram914_run8 0 0 1 8 (136258057965871) true = box17503_7_gram914_right := by decide +kernel

private def box17503_7_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram914_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram915_run0 : Option (Grid 11) := box17503_7_gram915_run0Rows.map Grid.ofRows
private theorem box17503_7_gram915_run0_eq : (box17503_7_gram914_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a0818031)) = box17503_7_gram915_run0 := by decide +kernel

private def box17503_7_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram915_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0))).map Grid.toRows)
private def box17503_7_gram915_run8 : Option (Grid 11) := box17503_7_gram915_run8Rows.map Grid.ofRows
private theorem box17503_7_gram915_run8_eq : (box17503_7_gram915_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a98121a0)) = box17503_7_gram915_run8 := by decide +kernel

private theorem box17503_7_gram915_run : box17503_7_gram914_left.bind (run row17503Orientation.signs 14 0x809490a2905292a1a98121a050a89184954384a193814381a0818031) = box17503_7_gram915_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a98121a050a89184954384a193814381a0818031 box17503_7_gram915_run0_eq (box17503_7_gram915_run8_eq)

def box17503_7_gram915 : Tree 11 := .close 14 0x809490a2905292a1a98121a050a89184954384a193814381a0818031
private theorem box17503_7_gram915_checked : box17503_7_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram914_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram915_run (by decide +kernel)

private def box17503_7_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram914_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a091a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram916_run0 : Option (Grid 11) := box17503_7_gram916_run0Rows.map Grid.ofRows
private theorem box17503_7_gram916_run0_eq : (box17503_7_gram914_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a091a850a89184954384a193814381a0818031)) = box17503_7_gram916_run0 := by decide +kernel

private def box17503_7_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram916_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a091a8))).map Grid.toRows)
private def box17503_7_gram916_run8 : Option (Grid 11) := box17503_7_gram916_run8Rows.map Grid.ofRows
private theorem box17503_7_gram916_run8_eq : (box17503_7_gram916_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a091a8)) = box17503_7_gram916_run8 := by decide +kernel

private theorem box17503_7_gram916_run : box17503_7_gram914_right.bind (run row17503Orientation.signs 16 0x40988094905292a1a981408121a091a850a89184954384a193814381a0818031) = box17503_7_gram916_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x40988094905292a1a981408121a091a850a89184954384a193814381a0818031 box17503_7_gram916_run0_eq (box17503_7_gram916_run8_eq)

def box17503_7_gram916 : Tree 11 := .close 16 0x40988094905292a1a981408121a091a850a89184954384a193814381a0818031
private theorem box17503_7_gram916_checked : box17503_7_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram914_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram916_run (by decide +kernel)

def box17503_7_gram914 : Tree 11 := .split 11 0xa28582a0a28582a054a1a251904153a851a840a1a081 1 8 (136258057965871) box17503_7_gram915 box17503_7_gram916
private theorem box17503_7_gram914_checked : box17503_7_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram910_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram914_run box17503_7_gram914_left_eq box17503_7_gram914_right_eq box17503_7_gram915_checked box17503_7_gram916_checked

def box17503_7_gram910 : Tree 11 := .split 3 0xa03191a4a381 8 10 (-83614375205029) box17503_7_gram911 box17503_7_gram914
private theorem box17503_7_gram910_checked : box17503_7_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram904_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram910_run box17503_7_gram910_left_eq box17503_7_gram910_right_eq box17503_7_gram911_checked box17503_7_gram914_checked

def box17503_7_gram904 : Tree 11 := .split 1 0x8031 1 10 (134299832650932) box17503_7_gram905 box17503_7_gram910
private theorem box17503_7_gram904_checked : box17503_7_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram896_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram904_run box17503_7_gram904_left_eq box17503_7_gram904_right_eq box17503_7_gram905_checked box17503_7_gram910_checked

def box17503_7_gram896 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram897 box17503_7_gram904
private theorem box17503_7_gram896_checked : box17503_7_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram895_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram896_run box17503_7_gram896_left_eq box17503_7_gram896_right_eq box17503_7_gram897_checked box17503_7_gram904_checked

private theorem box17503_7_gram917_run : box17503_7_gram895_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram895_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram895_right

private def box17503_7_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram895_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram917_left : Option (Grid 11) := box17503_7_gram917_leftRows.map Grid.ofRows
private theorem box17503_7_gram917_left_eq : splitChild? row17503Orientation.signs box17503_7_gram895_right 0 0 1 8 (123978338667382) false = box17503_7_gram917_left := by decide +kernel

private def box17503_7_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram895_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram917_right : Option (Grid 11) := box17503_7_gram917_rightRows.map Grid.ofRows
private theorem box17503_7_gram917_right_eq : splitChild? row17503Orientation.signs box17503_7_gram895_right 0 0 1 8 (123978338667382) true = box17503_7_gram917_right := by decide +kernel

private def box17503_7_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram917_left.bind (run row17503Orientation.signs 8 0x9381918484a051a851834081904184a053a840a1a381a08187318031))).map Grid.toRows)
private def box17503_7_gram918_run0 : Option (Grid 11) := box17503_7_gram918_run0Rows.map Grid.ofRows
private theorem box17503_7_gram918_run0_eq : (box17503_7_gram917_left.bind (run row17503Orientation.signs 8 0x9381918484a051a851834081904184a053a840a1a381a08187318031)) = box17503_7_gram918_run0 := by decide +kernel

private def box17503_7_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram918_run0.bind (run row17503Orientation.signs 6 0x9381918484a051a851834081))).map Grid.toRows)
private def box17503_7_gram918_run8 : Option (Grid 11) := box17503_7_gram918_run8Rows.map Grid.ofRows
private theorem box17503_7_gram918_run8_eq : (box17503_7_gram918_run0.bind (run row17503Orientation.signs 6 0x9381918484a051a851834081)) = box17503_7_gram918_run8 := by decide +kernel

private theorem box17503_7_gram918_run : box17503_7_gram917_left.bind (run row17503Orientation.signs 14 0x9381918484a051a851834081904184a053a840a1a381a08187318031) = box17503_7_gram918_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9381918484a051a851834081904184a053a840a1a381a08187318031 box17503_7_gram918_run0_eq (box17503_7_gram918_run8_eq)

private def box17503_7_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram918_run8 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram918_left : Option (Grid 11) := box17503_7_gram918_leftRows.map Grid.ofRows
private theorem box17503_7_gram918_left_eq : splitChild? row17503Orientation.signs box17503_7_gram918_run8 0 0 1 10 (134299832650932) false = box17503_7_gram918_left := by decide +kernel

private def box17503_7_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram918_run8 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram918_right : Option (Grid 11) := box17503_7_gram918_rightRows.map Grid.ofRows
private theorem box17503_7_gram918_right_eq : splitChild? row17503Orientation.signs box17503_7_gram918_run8 0 0 1 10 (134299832650932) true = box17503_7_gram918_right := by decide +kernel

private def box17503_7_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram918_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09276a28572859084978387a175a184a082a075a851a850a887a3a381a081a251))).map Grid.toRows)
private def box17503_7_gram919_run0 : Option (Grid 11) := box17503_7_gram919_run0Rows.map Grid.ofRows
private theorem box17503_7_gram919_run0_eq : (box17503_7_gram918_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09276a28572859084978387a175a184a082a075a851a850a887a3a381a081a251)) = box17503_7_gram919_run0 := by decide +kernel

private def box17503_7_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram919_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09276a28572859084978387a175a184a0))).map Grid.toRows)
private def box17503_7_gram919_run8 : Option (Grid 11) := box17503_7_gram919_run8Rows.map Grid.ofRows
private theorem box17503_7_gram919_run8_eq : (box17503_7_gram919_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09276a28572859084978387a175a184a0)) = box17503_7_gram919_run8 := by decide +kernel

private def box17503_7_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram919_run8.bind (run row17503Orientation.signs 4 0x9052923132a021a0))).map Grid.toRows)
private def box17503_7_gram919_run16 : Option (Grid 11) := box17503_7_gram919_run16Rows.map Grid.ofRows
private theorem box17503_7_gram919_run16_eq : (box17503_7_gram919_run8.bind (run row17503Orientation.signs 4 0x9052923132a021a0)) = box17503_7_gram919_run16 := by decide +kernel

private theorem box17503_7_gram919_run : box17503_7_gram918_left.bind (run row17503Orientation.signs 20 0x9052923132a021a09276a28572859084978387a175a184a082a075a851a850a887a3a381a081a251) = box17503_7_gram919_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9052923132a021a09276a28572859084978387a175a184a082a075a851a850a887a3a381a081a251 box17503_7_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9052923132a021a09276a28572859084978387a175a184a0 box17503_7_gram919_run8_eq (box17503_7_gram919_run16_eq))

def box17503_7_gram919 : Tree 11 := .close 20 0x9052923132a021a09276a28572859084978387a175a184a082a075a851a850a887a3a381a081a251
private theorem box17503_7_gram919_checked : box17503_7_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram918_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram919_run (by decide +kernel)

private def box17503_7_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram918_right.bind (run row17503Orientation.signs 8 0x841040989052923132a021a09580a2859184908484a082a0a31050a840a1a251a041))).map Grid.toRows)
private def box17503_7_gram920_run0 : Option (Grid 11) := box17503_7_gram920_run0Rows.map Grid.ofRows
private theorem box17503_7_gram920_run0_eq : (box17503_7_gram918_right.bind (run row17503Orientation.signs 8 0x841040989052923132a021a09580a2859184908484a082a0a31050a840a1a251a041)) = box17503_7_gram920_run0 := by decide +kernel

private def box17503_7_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram920_run0.bind (run row17503Orientation.signs 8 0x841040989052923132a021a09580a2859184))).map Grid.toRows)
private def box17503_7_gram920_run8 : Option (Grid 11) := box17503_7_gram920_run8Rows.map Grid.ofRows
private theorem box17503_7_gram920_run8_eq : (box17503_7_gram920_run0.bind (run row17503Orientation.signs 8 0x841040989052923132a021a09580a2859184)) = box17503_7_gram920_run8 := by decide +kernel

private def box17503_7_gram920_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram920_run8.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_7_gram920_run16 : Option (Grid 11) := box17503_7_gram920_run16Rows.map Grid.ofRows
private theorem box17503_7_gram920_run16_eq : (box17503_7_gram920_run8.bind (run row17503Orientation.signs 1 0x8410)) = box17503_7_gram920_run16 := by decide +kernel

private theorem box17503_7_gram920_run : box17503_7_gram918_right.bind (run row17503Orientation.signs 17 0x841040989052923132a021a09580a2859184908484a082a0a31050a840a1a251a041) = box17503_7_gram920_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x841040989052923132a021a09580a2859184908484a082a0a31050a840a1a251a041 box17503_7_gram920_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x841040989052923132a021a09580a2859184 box17503_7_gram920_run8_eq (box17503_7_gram920_run16_eq))

def box17503_7_gram920 : Tree 11 := .close 17 0x841040989052923132a021a09580a2859184908484a082a0a31050a840a1a251a041
private theorem box17503_7_gram920_checked : box17503_7_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram918_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram920_run (by decide +kernel)

def box17503_7_gram918 : Tree 11 := .split 14 0x9381918484a051a851834081904184a053a840a1a381a08187318031 1 10 (134299832650932) box17503_7_gram919 box17503_7_gram920
private theorem box17503_7_gram918_checked : box17503_7_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram917_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram918_run box17503_7_gram918_left_eq box17503_7_gram918_right_eq box17503_7_gram919_checked box17503_7_gram920_checked

private def box17503_7_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram917_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_7_gram921_run0 : Option (Grid 11) := box17503_7_gram921_run0Rows.map Grid.ofRows
private theorem box17503_7_gram921_run0_eq : (box17503_7_gram917_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_7_gram921_run0 := by decide +kernel

private theorem box17503_7_gram921_run : box17503_7_gram917_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_7_gram921_run0 :=
  box17503_7_gram921_run0_eq

private def box17503_7_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram921_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram921_left : Option (Grid 11) := box17503_7_gram921_leftRows.map Grid.ofRows
private theorem box17503_7_gram921_left_eq : splitChild? row17503Orientation.signs box17503_7_gram921_run0 0 0 1 10 (134299832650932) false = box17503_7_gram921_left := by decide +kernel

private def box17503_7_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram921_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram921_right : Option (Grid 11) := box17503_7_gram921_rightRows.map Grid.ofRows
private theorem box17503_7_gram921_right_eq : splitChild? row17503Orientation.signs box17503_7_gram921_run0 0 0 1 10 (134299832650932) true = box17503_7_gram921_right := by decide +kernel

private def box17503_7_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram921_left.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a28592a1a98182a021a0a28582a0a285918484a082a0a251904151a884a140a1a081))).map Grid.toRows)
private def box17503_7_gram922_run0 : Option (Grid 11) := box17503_7_gram922_run0Rows.map Grid.ofRows
private theorem box17503_7_gram922_run0_eq : (box17503_7_gram921_left.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a28592a1a98182a021a0a28582a0a285918484a082a0a251904151a884a140a1a081)) = box17503_7_gram922_run0 := by decide +kernel

private def box17503_7_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram922_run0.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a28592a1a98182a021a0a28582a0a2859184))).map Grid.toRows)
private def box17503_7_gram922_run8 : Option (Grid 11) := box17503_7_gram922_run8Rows.map Grid.ofRows
private theorem box17503_7_gram922_run8_eq : (box17503_7_gram922_run0.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a28592a1a98182a021a0a28582a0a2859184)) = box17503_7_gram922_run8 := by decide +kernel

private def box17503_7_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram922_run8.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a285))).map Grid.toRows)
private def box17503_7_gram922_run16 : Option (Grid 11) := box17503_7_gram922_run16Rows.map Grid.ofRows
private theorem box17503_7_gram922_run16_eq : (box17503_7_gram922_run8.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a285)) = box17503_7_gram922_run16 := by decide +kernel

private def box17503_7_gram922_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram922_run16.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a1))).map Grid.toRows)
private def box17503_7_gram922_run24 : Option (Grid 11) := box17503_7_gram922_run24Rows.map Grid.ofRows
private theorem box17503_7_gram922_run24_eq : (box17503_7_gram922_run16.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a1)) = box17503_7_gram922_run24 := by decide +kernel

private def box17503_7_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram922_run24.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4))).map Grid.toRows)
private def box17503_7_gram922_run32 : Option (Grid 11) := box17503_7_gram922_run32Rows.map Grid.ofRows
private theorem box17503_7_gram922_run32_eq : (box17503_7_gram922_run24.bind (run row17503Orientation.signs 8 0xa840841040989062603292a1a98121a03210a28591a421a4)) = box17503_7_gram922_run32 := by decide +kernel

private def box17503_7_gram922_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram922_run32.bind (run row17503Orientation.signs 4 0xa840841040989062))).map Grid.toRows)
private def box17503_7_gram922_run40 : Option (Grid 11) := box17503_7_gram922_run40Rows.map Grid.ofRows
private theorem box17503_7_gram922_run40_eq : (box17503_7_gram922_run32.bind (run row17503Orientation.signs 4 0xa840841040989062)) = box17503_7_gram922_run40 := by decide +kernel

private theorem box17503_7_gram922_run : box17503_7_gram921_left.bind (run row17503Orientation.signs 44 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a28592a1a98182a021a0a28582a0a285918484a082a0a251904151a884a140a1a081) = box17503_7_gram922_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a28592a1a98182a021a0a28582a0a285918484a082a0a251904151a884a140a1a081 box17503_7_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a28592a1a98182a021a0a28582a0a2859184 box17503_7_gram922_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a285 box17503_7_gram922_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a1 box17503_7_gram922_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa840841040989062603292a1a98121a03210a28591a421a4 box17503_7_gram922_run32_eq (box17503_7_gram922_run40_eq)))))

def box17503_7_gram922 : Tree 11 := .close 44 0xa840841040989062603292a1a98121a03210a28591a421a4a98282a021a04298a285924392a142a19381438182a042a021a032804298a28592a1a98182a021a0a28582a0a285918484a082a0a251904151a884a140a1a081
private theorem box17503_7_gram922_checked : box17503_7_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram921_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram922_run (by decide +kernel)

private def box17503_7_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram921_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a041))).map Grid.toRows)
private def box17503_7_gram923_run0 : Option (Grid 11) := box17503_7_gram923_run0Rows.map Grid.ofRows
private theorem box17503_7_gram923_run0_eq : (box17503_7_gram921_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a041)) = box17503_7_gram923_run0 := by decide +kernel

private def box17503_7_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram923_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285))).map Grid.toRows)
private def box17503_7_gram923_run8 : Option (Grid 11) := box17503_7_gram923_run8Rows.map Grid.ofRows
private theorem box17503_7_gram923_run8_eq : (box17503_7_gram923_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285)) = box17503_7_gram923_run8 := by decide +kernel

private theorem box17503_7_gram923_run : box17503_7_gram921_right.bind (run row17503Orientation.signs 12 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a041) = box17503_7_gram923_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a041 box17503_7_gram923_run0_eq (box17503_7_gram923_run8_eq)

private def box17503_7_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram923_run8 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram923_left : Option (Grid 11) := box17503_7_gram923_leftRows.map Grid.ofRows
private theorem box17503_7_gram923_left_eq : splitChild? row17503Orientation.signs box17503_7_gram923_run8 0 0 8 10 (-58271646482077) false = box17503_7_gram923_left := by decide +kernel

private def box17503_7_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram923_run8 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram923_right : Option (Grid 11) := box17503_7_gram923_rightRows.map Grid.ofRows
private theorem box17503_7_gram923_right_eq : splitChild? row17503Orientation.signs box17503_7_gram923_run8 0 0 8 10 (-58271646482077) true = box17503_7_gram923_right := by decide +kernel

private def box17503_7_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram923_left.bind (run row17503Orientation.signs 8 0x54a1904153a851a8a2859184a38184a0))).map Grid.toRows)
private def box17503_7_gram924_run0 : Option (Grid 11) := box17503_7_gram924_run0Rows.map Grid.ofRows
private theorem box17503_7_gram924_run0_eq : (box17503_7_gram923_left.bind (run row17503Orientation.signs 8 0x54a1904153a851a8a2859184a38184a0)) = box17503_7_gram924_run0 := by decide +kernel

private theorem box17503_7_gram924_run : box17503_7_gram923_left.bind (run row17503Orientation.signs 8 0x54a1904153a851a8a2859184a38184a0) = box17503_7_gram924_run0 :=
  box17503_7_gram924_run0_eq

private def box17503_7_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram924_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram924_left : Option (Grid 11) := box17503_7_gram924_leftRows.map Grid.ofRows
private theorem box17503_7_gram924_left_eq : splitChild? row17503Orientation.signs box17503_7_gram924_run0 0 0 1 8 (136258057965871) false = box17503_7_gram924_left := by decide +kernel

private def box17503_7_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram924_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram924_right : Option (Grid 11) := box17503_7_gram924_rightRows.map Grid.ofRows
private theorem box17503_7_gram924_right_eq : splitChild? row17503Orientation.signs box17503_7_gram924_run0 0 0 1 8 (136258057965871) true = box17503_7_gram924_right := by decide +kernel

private def box17503_7_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram924_left.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a981938143819081408184a082a021a053a851a850a891849084954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_7_gram925_run0 : Option (Grid 11) := box17503_7_gram925_run0Rows.map Grid.ofRows
private theorem box17503_7_gram925_run0_eq : (box17503_7_gram924_left.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a981938143819081408184a082a021a053a851a850a891849084954384a1a38193814381a08140818031)) = box17503_7_gram925_run0 := by decide +kernel

private def box17503_7_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram925_run0.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a981938143819081408184a082a021a053a851a850a891849084))).map Grid.toRows)
private def box17503_7_gram925_run8 : Option (Grid 11) := box17503_7_gram925_run8Rows.map Grid.ofRows
private theorem box17503_7_gram925_run8_eq : (box17503_7_gram925_run0.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a981938143819081408184a082a021a053a851a850a891849084)) = box17503_7_gram925_run8 := by decide +kernel

private def box17503_7_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram925_run8.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a9819381438190814081))).map Grid.toRows)
private def box17503_7_gram925_run16 : Option (Grid 11) := box17503_7_gram925_run16Rows.map Grid.ofRows
private theorem box17503_7_gram925_run16_eq : (box17503_7_gram925_run8.bind (run row17503Orientation.signs 8 0x9054954350929582905254a192a1a9819381438190814081)) = box17503_7_gram925_run16 := by decide +kernel

private def box17503_7_gram925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram925_run16.bind (run row17503Orientation.signs 4 0x9054954350929582))).map Grid.toRows)
private def box17503_7_gram925_run24 : Option (Grid 11) := box17503_7_gram925_run24Rows.map Grid.ofRows
private theorem box17503_7_gram925_run24_eq : (box17503_7_gram925_run16.bind (run row17503Orientation.signs 4 0x9054954350929582)) = box17503_7_gram925_run24 := by decide +kernel

private theorem box17503_7_gram925_run : box17503_7_gram924_left.bind (run row17503Orientation.signs 28 0x9054954350929582905254a192a1a981938143819081408184a082a021a053a851a850a891849084954384a1a38193814381a08140818031) = box17503_7_gram925_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9054954350929582905254a192a1a981938143819081408184a082a021a053a851a850a891849084954384a1a38193814381a08140818031 box17503_7_gram925_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9054954350929582905254a192a1a981938143819081408184a082a021a053a851a850a891849084 box17503_7_gram925_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9054954350929582905254a192a1a9819381438190814081 box17503_7_gram925_run16_eq (box17503_7_gram925_run24_eq)))

def box17503_7_gram925 : Tree 11 := .close 28 0x9054954350929582905254a192a1a981938143819081408184a082a021a053a851a850a891849084954384a1a38193814381a08140818031
private theorem box17503_7_gram925_checked : box17503_7_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram924_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram925_run (by decide +kernel)

private def box17503_7_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram924_right.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram926_run0 : Option (Grid 11) := box17503_7_gram926_run0Rows.map Grid.ofRows
private theorem box17503_7_gram926_run0_eq : (box17503_7_gram924_right.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a193814381a0818031)) = box17503_7_gram926_run0 := by decide +kernel

private def box17503_7_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram926_run0.bind (run row17503Orientation.signs 3 0x809490524081))).map Grid.toRows)
private def box17503_7_gram926_run8 : Option (Grid 11) := box17503_7_gram926_run8Rows.map Grid.ofRows
private theorem box17503_7_gram926_run8_eq : (box17503_7_gram926_run0.bind (run row17503Orientation.signs 3 0x809490524081)) = box17503_7_gram926_run8 := by decide +kernel

private theorem box17503_7_gram926_run : box17503_7_gram924_right.bind (run row17503Orientation.signs 11 0x80949052408150a89285954384a193814381a0818031) = box17503_7_gram926_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x80949052408150a89285954384a193814381a0818031 box17503_7_gram926_run0_eq (box17503_7_gram926_run8_eq)

def box17503_7_gram926 : Tree 11 := .close 11 0x80949052408150a89285954384a193814381a0818031
private theorem box17503_7_gram926_checked : box17503_7_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram924_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram926_run (by decide +kernel)

def box17503_7_gram924 : Tree 11 := .split 8 0x54a1904153a851a8a2859184a38184a0 1 8 (136258057965871) box17503_7_gram925 box17503_7_gram926
private theorem box17503_7_gram924_checked : box17503_7_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram923_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram924_run box17503_7_gram924_left_eq box17503_7_gram924_right_eq box17503_7_gram925_checked box17503_7_gram926_checked

private def box17503_7_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram923_right.bind (run row17503Orientation.signs 8 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a192a1a98193814381904184a082a042a021a053a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_7_gram927_run0 : Option (Grid 11) := box17503_7_gram927_run0Rows.map Grid.ofRows
private theorem box17503_7_gram927_run0_eq : (box17503_7_gram923_right.bind (run row17503Orientation.signs 8 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a192a1a98193814381904184a082a042a021a053a851a850a8918484a1a381a081)) = box17503_7_gram927_run0 := by decide +kernel

private def box17503_7_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram927_run0.bind (run row17503Orientation.signs 8 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a192a1a98193814381904184a082a042a0))).map Grid.toRows)
private def box17503_7_gram927_run8 : Option (Grid 11) := box17503_7_gram927_run8Rows.map Grid.ofRows
private theorem box17503_7_gram927_run8_eq : (box17503_7_gram927_run0.bind (run row17503Orientation.signs 8 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a192a1a98193814381904184a082a042a0)) = box17503_7_gram927_run8 := by decide +kernel

private def box17503_7_gram927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram927_run8.bind (run row17503Orientation.signs 8 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a1))).map Grid.toRows)
private def box17503_7_gram927_run16 : Option (Grid 11) := box17503_7_gram927_run16Rows.map Grid.ofRows
private theorem box17503_7_gram927_run16_eq : (box17503_7_gram927_run8.bind (run row17503Orientation.signs 8 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a1)) = box17503_7_gram927_run16 := by decide +kernel

private def box17503_7_gram927_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram927_run16.bind (run row17503Orientation.signs 6 0x4210409821a4905292a142a1))).map Grid.toRows)
private def box17503_7_gram927_run24 : Option (Grid 11) := box17503_7_gram927_run24Rows.map Grid.ofRows
private theorem box17503_7_gram927_run24_eq : (box17503_7_gram927_run16.bind (run row17503Orientation.signs 6 0x4210409821a4905292a142a1)) = box17503_7_gram927_run24 := by decide +kernel

private theorem box17503_7_gram927_run : box17503_7_gram923_right.bind (run row17503Orientation.signs 30 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a192a1a98193814381904184a082a042a021a053a851a850a8918484a1a381a081) = box17503_7_gram927_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a192a1a98193814381904184a082a042a021a053a851a850a8918484a1a381a081 box17503_7_gram927_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a192a1a98193814381904184a082a042a0 box17503_7_gram927_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a1 box17503_7_gram927_run16_eq (box17503_7_gram927_run24_eq)))

def box17503_7_gram927 : Tree 11 := .close 30 0x4210409821a4905292a142a1a98121a04298a28591a49543a98254a192a1a98193814381904184a082a042a021a053a851a850a8918484a1a381a081
private theorem box17503_7_gram927_checked : box17503_7_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram923_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram927_run (by decide +kernel)

def box17503_7_gram923 : Tree 11 := .split 12 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a041 8 10 (-58271646482077) box17503_7_gram924 box17503_7_gram927
private theorem box17503_7_gram923_checked : box17503_7_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram921_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram923_run box17503_7_gram923_left_eq box17503_7_gram923_right_eq box17503_7_gram924_checked box17503_7_gram927_checked

def box17503_7_gram921 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (134299832650932) box17503_7_gram922 box17503_7_gram923
private theorem box17503_7_gram921_checked : box17503_7_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram917_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram921_run box17503_7_gram921_left_eq box17503_7_gram921_right_eq box17503_7_gram922_checked box17503_7_gram923_checked

def box17503_7_gram917 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram918 box17503_7_gram921
private theorem box17503_7_gram917_checked : box17503_7_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram895_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram917_run box17503_7_gram917_left_eq box17503_7_gram917_right_eq box17503_7_gram918_checked box17503_7_gram921_checked

def box17503_7_gram895 : Tree 11 := .split 2 0x51a4a041 8 10 (-70943010843553) box17503_7_gram896 box17503_7_gram917
private theorem box17503_7_gram895_checked : box17503_7_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram879_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram895_run box17503_7_gram895_left_eq box17503_7_gram895_right_eq box17503_7_gram896_checked box17503_7_gram917_checked

def box17503_7_gram879 : Tree 11 := .split 1 0x8031 1 10 (121628468289456) box17503_7_gram880 box17503_7_gram895
theorem box17503_7_gram879_checked : box17503_7_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram878_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram879_run box17503_7_gram879_left_eq box17503_7_gram879_right_eq box17503_7_gram880_checked box17503_7_gram895_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
