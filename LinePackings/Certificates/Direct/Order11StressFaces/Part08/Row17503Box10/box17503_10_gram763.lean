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
private theorem box17503_10_gram763_run : box17503_10_gram762_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram762_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram762_left

private def box17503_10_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram762_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram763_left : Option (Grid 11) := box17503_10_gram763_leftRows.map Grid.ofRows
private theorem box17503_10_gram763_left_eq : splitChild? row17503Orientation.signs box17503_10_gram762_left 0 0 1 8 (126034387028458) false = box17503_10_gram763_left := by decide +kernel

private def box17503_10_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram762_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram763_right : Option (Grid 11) := box17503_10_gram763_rightRows.map Grid.ofRows
private theorem box17503_10_gram763_right_eq : splitChild? row17503Orientation.signs box17503_10_gram762_left 0 0 1 8 (126034387028458) true = box17503_10_gram763_right := by decide +kernel

private def box17503_10_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram763_left.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_10_gram764_run0 : Option (Grid 11) := box17503_10_gram764_run0Rows.map Grid.ofRows
private theorem box17503_10_gram764_run0_eq : (box17503_10_gram763_left.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_10_gram764_run0 := by decide +kernel

private theorem box17503_10_gram764_run : box17503_10_gram763_left.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_10_gram764_run0 :=
  box17503_10_gram764_run0_eq

private def box17503_10_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram764_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram764_left : Option (Grid 11) := box17503_10_gram764_leftRows.map Grid.ofRows
private theorem box17503_10_gram764_left_eq : splitChild? row17503Orientation.signs box17503_10_gram764_run0 0 0 1 10 (111268983051703) false = box17503_10_gram764_left := by decide +kernel

private def box17503_10_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram764_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram764_right : Option (Grid 11) := box17503_10_gram764_rightRows.map Grid.ofRows
private theorem box17503_10_gram764_right_eq : splitChild? row17503Orientation.signs box17503_10_gram764_run0 0 0 1 10 (111268983051703) true = box17503_10_gram764_right := by decide +kernel

private def box17503_10_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram764_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381))).map Grid.toRows)
private def box17503_10_gram765_run0 : Option (Grid 11) := box17503_10_gram765_run0Rows.map Grid.ofRows
private theorem box17503_10_gram765_run0_eq : (box17503_10_gram764_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381)) = box17503_10_gram765_run0 := by decide +kernel

private theorem box17503_10_gram765_run : box17503_10_gram764_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381) = box17503_10_gram765_run0 :=
  box17503_10_gram765_run0_eq

private def box17503_10_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram765_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram765_left : Option (Grid 11) := box17503_10_gram765_leftRows.map Grid.ofRows
private theorem box17503_10_gram765_left_eq : splitChild? row17503Orientation.signs box17503_10_gram765_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram765_left := by decide +kernel

private def box17503_10_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram765_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram765_right : Option (Grid 11) := box17503_10_gram765_rightRows.map Grid.ofRows
private theorem box17503_10_gram765_right_eq : splitChild? row17503Orientation.signs box17503_10_gram765_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram765_right := by decide +kernel

private def box17503_10_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram765_left.bind (run row17503Orientation.signs 7 0x9184a25184a0a98051a882a5a081))).map Grid.toRows)
private def box17503_10_gram766_run0 : Option (Grid 11) := box17503_10_gram766_run0Rows.map Grid.ofRows
private theorem box17503_10_gram766_run0_eq : (box17503_10_gram765_left.bind (run row17503Orientation.signs 7 0x9184a25184a0a98051a882a5a081)) = box17503_10_gram766_run0 := by decide +kernel

private theorem box17503_10_gram766_run : box17503_10_gram765_left.bind (run row17503Orientation.signs 7 0x9184a25184a0a98051a882a5a081) = box17503_10_gram766_run0 :=
  box17503_10_gram766_run0_eq

private def box17503_10_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram766_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram766_left : Option (Grid 11) := box17503_10_gram766_leftRows.map Grid.ofRows
private theorem box17503_10_gram766_left_eq : splitChild? row17503Orientation.signs box17503_10_gram766_run0 0 0 1 8 (113882409923818) false = box17503_10_gram766_left := by decide +kernel

private def box17503_10_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram766_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram766_right : Option (Grid 11) := box17503_10_gram766_rightRows.map Grid.ofRows
private theorem box17503_10_gram766_right_eq : splitChild? row17503Orientation.signs box17503_10_gram766_run0 0 0 1 8 (113882409923818) true = box17503_10_gram766_right := by decide +kernel

private def box17503_10_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram766_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a2809184a08284a182a1a081a25180312180))).map Grid.toRows)
private def box17503_10_gram767_run0 : Option (Grid 11) := box17503_10_gram767_run0Rows.map Grid.ofRows
private theorem box17503_10_gram767_run0_eq : (box17503_10_gram766_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a2809184a08284a182a1a081a25180312180)) = box17503_10_gram767_run0 := by decide +kernel

private def box17503_10_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram767_run0.bind (run row17503Orientation.signs 4 0xa92121a0a980a280))).map Grid.toRows)
private def box17503_10_gram767_run8 : Option (Grid 11) := box17503_10_gram767_run8Rows.map Grid.ofRows
private theorem box17503_10_gram767_run8_eq : (box17503_10_gram767_run0.bind (run row17503Orientation.signs 4 0xa92121a0a980a280)) = box17503_10_gram767_run8 := by decide +kernel

private theorem box17503_10_gram767_run : box17503_10_gram766_left.bind (run row17503Orientation.signs 12 0xa92121a0a980a2809184a08284a182a1a081a25180312180) = box17503_10_gram767_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa92121a0a980a2809184a08284a182a1a081a25180312180 box17503_10_gram767_run0_eq (box17503_10_gram767_run8_eq)

def box17503_10_gram767 : Tree 11 := .close 12 0xa92121a0a980a2809184a08284a182a1a081a25180312180
private theorem box17503_10_gram767_checked : box17503_10_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram766_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram767_run (by decide +kernel)

private def box17503_10_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram766_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a081))).map Grid.toRows)
private def box17503_10_gram768_run0 : Option (Grid 11) := box17503_10_gram768_run0Rows.map Grid.ofRows
private theorem box17503_10_gram768_run0_eq : (box17503_10_gram766_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a081)) = box17503_10_gram768_run0 := by decide +kernel

private def box17503_10_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram768_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980))).map Grid.toRows)
private def box17503_10_gram768_run8 : Option (Grid 11) := box17503_10_gram768_run8Rows.map Grid.ofRows
private theorem box17503_10_gram768_run8_eq : (box17503_10_gram768_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980)) = box17503_10_gram768_run8 := by decide +kernel

private theorem box17503_10_gram768_run : box17503_10_gram766_right.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a081) = box17503_10_gram768_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a081 box17503_10_gram768_run0_eq (box17503_10_gram768_run8_eq)

def box17503_10_gram768 : Tree 11 := .close 16 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918484a190a1a081
private theorem box17503_10_gram768_checked : box17503_10_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram766_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram768_run (by decide +kernel)

def box17503_10_gram766 : Tree 11 := .split 7 0x9184a25184a0a98051a882a5a081 1 8 (113882409923818) box17503_10_gram767 box17503_10_gram768
private theorem box17503_10_gram766_checked : box17503_10_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram765_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram766_run box17503_10_gram766_left_eq box17503_10_gram766_right_eq box17503_10_gram767_checked box17503_10_gram768_checked

private def box17503_10_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram765_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980918475a14081a371a251873184a075a851a8718387a184a1a081))).map Grid.toRows)
private def box17503_10_gram769_run0 : Option (Grid 11) := box17503_10_gram769_run0Rows.map Grid.ofRows
private theorem box17503_10_gram769_run0_eq : (box17503_10_gram765_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980918475a14081a371a251873184a075a851a8718387a184a1a081)) = box17503_10_gram769_run0 := by decide +kernel

private def box17503_10_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram769_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980918475a14081a371a251))).map Grid.toRows)
private def box17503_10_gram769_run8 : Option (Grid 11) := box17503_10_gram769_run8Rows.map Grid.ofRows
private theorem box17503_10_gram769_run8_eq : (box17503_10_gram769_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184978184a082a0a980918475a14081a371a251)) = box17503_10_gram769_run8 := by decide +kernel

private def box17503_10_gram769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram769_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728591849781))).map Grid.toRows)
private def box17503_10_gram769_run16 : Option (Grid 11) := box17503_10_gram769_run16Rows.map Grid.ofRows
private theorem box17503_10_gram769_run16_eq : (box17503_10_gram769_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728591849781)) = box17503_10_gram769_run16 := by decide +kernel

private theorem box17503_10_gram769_run : box17503_10_gram765_right.bind (run row17503Orientation.signs 24 0x312021a932a89276a28572859184978184a082a0a980918475a14081a371a251873184a075a851a8718387a184a1a081) = box17503_10_gram769_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a932a89276a28572859184978184a082a0a980918475a14081a371a251873184a075a851a8718387a184a1a081 box17503_10_gram769_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a932a89276a28572859184978184a082a0a980918475a14081a371a251 box17503_10_gram769_run8_eq (box17503_10_gram769_run16_eq))

def box17503_10_gram769 : Tree 11 := .close 24 0x312021a932a89276a28572859184978184a082a0a980918475a14081a371a251873184a075a851a8718387a184a1a081
private theorem box17503_10_gram769_checked : box17503_10_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram765_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram769_run (by decide +kernel)

def box17503_10_gram765 : Tree 11 := .split 4 0x9041518353a8a381 8 10 (-136319630653018) box17503_10_gram766 box17503_10_gram769
private theorem box17503_10_gram765_checked : box17503_10_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram764_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram765_run box17503_10_gram765_left_eq box17503_10_gram765_right_eq box17503_10_gram766_checked box17503_10_gram769_checked

private def box17503_10_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram764_right.bind (run row17503Orientation.signs 3 0x904191a451a4))).map Grid.toRows)
private def box17503_10_gram770_run0 : Option (Grid 11) := box17503_10_gram770_run0Rows.map Grid.ofRows
private theorem box17503_10_gram770_run0_eq : (box17503_10_gram764_right.bind (run row17503Orientation.signs 3 0x904191a451a4)) = box17503_10_gram770_run0 := by decide +kernel

private theorem box17503_10_gram770_run : box17503_10_gram764_right.bind (run row17503Orientation.signs 3 0x904191a451a4) = box17503_10_gram770_run0 :=
  box17503_10_gram770_run0_eq

private def box17503_10_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram770_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram770_left : Option (Grid 11) := box17503_10_gram770_leftRows.map Grid.ofRows
private theorem box17503_10_gram770_left_eq : splitChild? row17503Orientation.signs box17503_10_gram770_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram770_left := by decide +kernel

private def box17503_10_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram770_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram770_right : Option (Grid 11) := box17503_10_gram770_rightRows.map Grid.ofRows
private theorem box17503_10_gram770_right_eq : splitChild? row17503Orientation.signs box17503_10_gram770_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram770_right := by decide +kernel

private def box17503_10_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram770_left.bind (run row17503Orientation.signs 8 0xa98051a85183605290a1a98053a891a850a882a5a28584a1a381a081))).map Grid.toRows)
private def box17503_10_gram771_run0 : Option (Grid 11) := box17503_10_gram771_run0Rows.map Grid.ofRows
private theorem box17503_10_gram771_run0_eq : (box17503_10_gram770_left.bind (run row17503Orientation.signs 8 0xa98051a85183605290a1a98053a891a850a882a5a28584a1a381a081)) = box17503_10_gram771_run0 := by decide +kernel

private def box17503_10_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram771_run0.bind (run row17503Orientation.signs 6 0xa98051a85183605290a1a980))).map Grid.toRows)
private def box17503_10_gram771_run8 : Option (Grid 11) := box17503_10_gram771_run8Rows.map Grid.ofRows
private theorem box17503_10_gram771_run8_eq : (box17503_10_gram771_run0.bind (run row17503Orientation.signs 6 0xa98051a85183605290a1a980)) = box17503_10_gram771_run8 := by decide +kernel

private theorem box17503_10_gram771_run : box17503_10_gram770_left.bind (run row17503Orientation.signs 14 0xa98051a85183605290a1a98053a891a850a882a5a28584a1a381a081) = box17503_10_gram771_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa98051a85183605290a1a98053a891a850a882a5a28584a1a381a081 box17503_10_gram771_run0_eq (box17503_10_gram771_run8_eq)

private def box17503_10_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram771_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram771_left : Option (Grid 11) := box17503_10_gram771_leftRows.map Grid.ofRows
private theorem box17503_10_gram771_left_eq : splitChild? row17503Orientation.signs box17503_10_gram771_run8 0 0 1 8 (113882409923818) false = box17503_10_gram771_left := by decide +kernel

private def box17503_10_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram771_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram771_right : Option (Grid 11) := box17503_10_gram771_rightRows.map Grid.ofRows
private theorem box17503_10_gram771_right_eq : splitChild? row17503Orientation.signs box17503_10_gram771_run8 0 0 1 8 (113882409923818) true = box17503_10_gram771_right := by decide +kernel

private def box17503_10_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram771_left.bind (run row17503Orientation.signs 8 0xa0929082905292a1908182a021a0a9809580a920a28591849084a08284a192a182a1a0814081a25180312180))).map Grid.toRows)
private def box17503_10_gram772_run0 : Option (Grid 11) := box17503_10_gram772_run0Rows.map Grid.ofRows
private theorem box17503_10_gram772_run0_eq : (box17503_10_gram771_left.bind (run row17503Orientation.signs 8 0xa0929082905292a1908182a021a0a9809580a920a28591849084a08284a192a182a1a0814081a25180312180)) = box17503_10_gram772_run0 := by decide +kernel

private def box17503_10_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram772_run0.bind (run row17503Orientation.signs 8 0xa0929082905292a1908182a021a0a9809580a920a28591849084a082))).map Grid.toRows)
private def box17503_10_gram772_run8 : Option (Grid 11) := box17503_10_gram772_run8Rows.map Grid.ofRows
private theorem box17503_10_gram772_run8_eq : (box17503_10_gram772_run0.bind (run row17503Orientation.signs 8 0xa0929082905292a1908182a021a0a9809580a920a28591849084a082)) = box17503_10_gram772_run8 := by decide +kernel

private def box17503_10_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram772_run8.bind (run row17503Orientation.signs 6 0xa0929082905292a1908182a0))).map Grid.toRows)
private def box17503_10_gram772_run16 : Option (Grid 11) := box17503_10_gram772_run16Rows.map Grid.ofRows
private theorem box17503_10_gram772_run16_eq : (box17503_10_gram772_run8.bind (run row17503Orientation.signs 6 0xa0929082905292a1908182a0)) = box17503_10_gram772_run16 := by decide +kernel

private theorem box17503_10_gram772_run : box17503_10_gram771_left.bind (run row17503Orientation.signs 22 0xa0929082905292a1908182a021a0a9809580a920a28591849084a08284a192a182a1a0814081a25180312180) = box17503_10_gram772_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa0929082905292a1908182a021a0a9809580a920a28591849084a08284a192a182a1a0814081a25180312180 box17503_10_gram772_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa0929082905292a1908182a021a0a9809580a920a28591849084a082 box17503_10_gram772_run8_eq (box17503_10_gram772_run16_eq))

def box17503_10_gram772 : Tree 11 := .close 22 0xa0929082905292a1908182a021a0a9809580a920a28591849084a08284a192a182a1a0814081a25180312180
private theorem box17503_10_gram772_checked : box17503_10_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram771_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram772_run (by decide +kernel)

private def box17503_10_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram771_right.bind (run row17503Orientation.signs 8 0xa852a2717261218082408420612072964296a285619492a142a14081a25182a042a064802180215091a851a884a1a08140818031))).map Grid.toRows)
private def box17503_10_gram773_run0 : Option (Grid 11) := box17503_10_gram773_run0Rows.map Grid.ofRows
private theorem box17503_10_gram773_run0_eq : (box17503_10_gram771_right.bind (run row17503Orientation.signs 8 0xa852a2717261218082408420612072964296a285619492a142a14081a25182a042a064802180215091a851a884a1a08140818031)) = box17503_10_gram773_run0 := by decide +kernel

private def box17503_10_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram773_run0.bind (run row17503Orientation.signs 8 0xa852a2717261218082408420612072964296a285619492a142a14081a25182a042a06480))).map Grid.toRows)
private def box17503_10_gram773_run8 : Option (Grid 11) := box17503_10_gram773_run8Rows.map Grid.ofRows
private theorem box17503_10_gram773_run8_eq : (box17503_10_gram773_run0.bind (run row17503Orientation.signs 8 0xa852a2717261218082408420612072964296a285619492a142a14081a25182a042a06480)) = box17503_10_gram773_run8 := by decide +kernel

private def box17503_10_gram773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram773_run8.bind (run row17503Orientation.signs 8 0xa852a2717261218082408420612072964296a285))).map Grid.toRows)
private def box17503_10_gram773_run16 : Option (Grid 11) := box17503_10_gram773_run16Rows.map Grid.ofRows
private theorem box17503_10_gram773_run16_eq : (box17503_10_gram773_run8.bind (run row17503Orientation.signs 8 0xa852a2717261218082408420612072964296a285)) = box17503_10_gram773_run16 := by decide +kernel

private def box17503_10_gram773_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram773_run16.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_10_gram773_run24 : Option (Grid 11) := box17503_10_gram773_run24Rows.map Grid.ofRows
private theorem box17503_10_gram773_run24_eq : (box17503_10_gram773_run16.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_10_gram773_run24 := by decide +kernel

private theorem box17503_10_gram773_run : box17503_10_gram771_right.bind (run row17503Orientation.signs 26 0xa852a2717261218082408420612072964296a285619492a142a14081a25182a042a064802180215091a851a884a1a08140818031) = box17503_10_gram773_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa852a2717261218082408420612072964296a285619492a142a14081a25182a042a064802180215091a851a884a1a08140818031 box17503_10_gram773_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a2717261218082408420612072964296a285619492a142a14081a25182a042a06480 box17503_10_gram773_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a2717261218082408420612072964296a285 box17503_10_gram773_run16_eq (box17503_10_gram773_run24_eq)))

def box17503_10_gram773 : Tree 11 := .close 26 0xa852a2717261218082408420612072964296a285619492a142a14081a25182a042a064802180215091a851a884a1a08140818031
private theorem box17503_10_gram773_checked : box17503_10_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram771_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram773_run (by decide +kernel)

def box17503_10_gram771 : Tree 11 := .split 14 0xa98051a85183605290a1a98053a891a850a882a5a28584a1a381a081 1 8 (113882409923818) box17503_10_gram772 box17503_10_gram773
private theorem box17503_10_gram771_checked : box17503_10_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram770_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram771_run box17503_10_gram771_left_eq box17503_10_gram771_right_eq box17503_10_gram772_checked box17503_10_gram773_checked

private def box17503_10_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram770_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a121a0a98050a8a28582a0a28591849543904184a082a054a1938143814081a25184a053a851a884a1a381a081))).map Grid.toRows)
private def box17503_10_gram774_run0 : Option (Grid 11) := box17503_10_gram774_run0Rows.map Grid.ofRows
private theorem box17503_10_gram774_run0_eq : (box17503_10_gram770_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a121a0a98050a8a28582a0a28591849543904184a082a054a1938143814081a25184a053a851a884a1a381a081)) = box17503_10_gram774_run0 := by decide +kernel

private def box17503_10_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram774_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a121a0a98050a8a28582a0a28591849543904184a082a054a193814381))).map Grid.toRows)
private def box17503_10_gram774_run8 : Option (Grid 11) := box17503_10_gram774_run8Rows.map Grid.ofRows
private theorem box17503_10_gram774_run8_eq : (box17503_10_gram774_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a121a0a98050a8a28582a0a28591849543904184a082a054a193814381)) = box17503_10_gram774_run8 := by decide +kernel

private def box17503_10_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram774_run8.bind (run row17503Orientation.signs 8 0x809490a2a082905292a121a0a98050a8a28582a0a285))).map Grid.toRows)
private def box17503_10_gram774_run16 : Option (Grid 11) := box17503_10_gram774_run16Rows.map Grid.ofRows
private theorem box17503_10_gram774_run16_eq : (box17503_10_gram774_run8.bind (run row17503Orientation.signs 8 0x809490a2a082905292a121a0a98050a8a28582a0a285)) = box17503_10_gram774_run16 := by decide +kernel

private def box17503_10_gram774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram774_run16.bind (run row17503Orientation.signs 3 0x809490a2a082))).map Grid.toRows)
private def box17503_10_gram774_run24 : Option (Grid 11) := box17503_10_gram774_run24Rows.map Grid.ofRows
private theorem box17503_10_gram774_run24_eq : (box17503_10_gram774_run16.bind (run row17503Orientation.signs 3 0x809490a2a082)) = box17503_10_gram774_run24 := by decide +kernel

private theorem box17503_10_gram774_run : box17503_10_gram770_right.bind (run row17503Orientation.signs 27 0x809490a2a082905292a121a0a98050a8a28582a0a28591849543904184a082a054a1938143814081a25184a053a851a884a1a381a081) = box17503_10_gram774_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2a082905292a121a0a98050a8a28582a0a28591849543904184a082a054a1938143814081a25184a053a851a884a1a381a081 box17503_10_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2a082905292a121a0a98050a8a28582a0a28591849543904184a082a054a193814381 box17503_10_gram774_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2a082905292a121a0a98050a8a28582a0a285 box17503_10_gram774_run16_eq (box17503_10_gram774_run24_eq)))

def box17503_10_gram774 : Tree 11 := .close 27 0x809490a2a082905292a121a0a98050a8a28582a0a28591849543904184a082a054a1938143814081a25184a053a851a884a1a381a081
private theorem box17503_10_gram774_checked : box17503_10_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram770_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram774_run (by decide +kernel)

def box17503_10_gram770 : Tree 11 := .split 3 0x904191a451a4 8 10 (-136319630653018) box17503_10_gram771 box17503_10_gram774
private theorem box17503_10_gram770_checked : box17503_10_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram764_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram770_run box17503_10_gram770_left_eq box17503_10_gram770_right_eq box17503_10_gram771_checked box17503_10_gram774_checked

def box17503_10_gram764 : Tree 11 := .split 4 0xa041408184a18031 1 10 (111268983051703) box17503_10_gram765 box17503_10_gram770
private theorem box17503_10_gram764_checked : box17503_10_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram763_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram764_run box17503_10_gram764_left_eq box17503_10_gram764_right_eq box17503_10_gram765_checked box17503_10_gram770_checked

private def box17503_10_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram763_right.bind (run row17503Orientation.signs 2 0x938191a8))).map Grid.toRows)
private def box17503_10_gram775_run0 : Option (Grid 11) := box17503_10_gram775_run0Rows.map Grid.ofRows
private theorem box17503_10_gram775_run0_eq : (box17503_10_gram763_right.bind (run row17503Orientation.signs 2 0x938191a8)) = box17503_10_gram775_run0 := by decide +kernel

private theorem box17503_10_gram775_run : box17503_10_gram763_right.bind (run row17503Orientation.signs 2 0x938191a8) = box17503_10_gram775_run0 :=
  box17503_10_gram775_run0_eq

private def box17503_10_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram775_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram775_left : Option (Grid 11) := box17503_10_gram775_leftRows.map Grid.ofRows
private theorem box17503_10_gram775_left_eq : splitChild? row17503Orientation.signs box17503_10_gram775_run0 0 0 1 10 (111268983051703) false = box17503_10_gram775_left := by decide +kernel

private def box17503_10_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram775_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram775_right : Option (Grid 11) := box17503_10_gram775_rightRows.map Grid.ofRows
private theorem box17503_10_gram775_right_eq : splitChild? row17503Orientation.signs box17503_10_gram775_run0 0 0 1 10 (111268983051703) true = box17503_10_gram775_right := by decide +kernel

private def box17503_10_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram775_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_10_gram776_run0 : Option (Grid 11) := box17503_10_gram776_run0Rows.map Grid.ofRows
private theorem box17503_10_gram776_run0_eq : (box17503_10_gram775_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_10_gram776_run0 := by decide +kernel

private theorem box17503_10_gram776_run : box17503_10_gram775_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_10_gram776_run0 :=
  box17503_10_gram776_run0_eq

private def box17503_10_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram776_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram776_left : Option (Grid 11) := box17503_10_gram776_leftRows.map Grid.ofRows
private theorem box17503_10_gram776_left_eq : splitChild? row17503Orientation.signs box17503_10_gram776_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram776_left := by decide +kernel

private def box17503_10_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram776_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram776_right : Option (Grid 11) := box17503_10_gram776_rightRows.map Grid.ofRows
private theorem box17503_10_gram776_right_eq : splitChild? row17503Orientation.signs box17503_10_gram776_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram776_right := by decide +kernel

private def box17503_10_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram776_left.bind (run row17503Orientation.signs 4 0x903191a882a5a285))).map Grid.toRows)
private def box17503_10_gram777_run0 : Option (Grid 11) := box17503_10_gram777_run0Rows.map Grid.ofRows
private theorem box17503_10_gram777_run0_eq : (box17503_10_gram776_left.bind (run row17503Orientation.signs 4 0x903191a882a5a285)) = box17503_10_gram777_run0 := by decide +kernel

private theorem box17503_10_gram777_run : box17503_10_gram776_left.bind (run row17503Orientation.signs 4 0x903191a882a5a285) = box17503_10_gram777_run0 :=
  box17503_10_gram777_run0_eq

private def box17503_10_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram777_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram777_left : Option (Grid 11) := box17503_10_gram777_leftRows.map Grid.ofRows
private theorem box17503_10_gram777_left_eq : splitChild? row17503Orientation.signs box17503_10_gram777_run0 0 0 1 8 (138186364133098) false = box17503_10_gram777_left := by decide +kernel

private def box17503_10_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram777_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram777_right : Option (Grid 11) := box17503_10_gram777_rightRows.map Grid.ofRows
private theorem box17503_10_gram777_right_eq : splitChild? row17503Orientation.signs box17503_10_gram777_run0 0 0 1 8 (138186364133098) true = box17503_10_gram777_right := by decide +kernel

private def box17503_10_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram777_left.bind (run row17503Orientation.signs 8 0x21a7729692762176a285619491a29762615292a172a182a021a06480a285605297a182a0a980512051a850a884a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_10_gram778_run0 : Option (Grid 11) := box17503_10_gram778_run0Rows.map Grid.ofRows
private theorem box17503_10_gram778_run0_eq : (box17503_10_gram777_left.bind (run row17503Orientation.signs 8 0x21a7729692762176a285619491a29762615292a172a182a021a06480a285605297a182a0a980512051a850a884a190a140a1a981a0818031)) = box17503_10_gram778_run0 := by decide +kernel

private def box17503_10_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram778_run0.bind (run row17503Orientation.signs 8 0x21a7729692762176a285619491a29762615292a172a182a021a06480a285605297a182a0a9805120))).map Grid.toRows)
private def box17503_10_gram778_run8 : Option (Grid 11) := box17503_10_gram778_run8Rows.map Grid.ofRows
private theorem box17503_10_gram778_run8_eq : (box17503_10_gram778_run0.bind (run row17503Orientation.signs 8 0x21a7729692762176a285619491a29762615292a172a182a021a06480a285605297a182a0a9805120)) = box17503_10_gram778_run8 := by decide +kernel

private def box17503_10_gram778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram778_run8.bind (run row17503Orientation.signs 8 0x21a7729692762176a285619491a29762615292a172a182a0))).map Grid.toRows)
private def box17503_10_gram778_run16 : Option (Grid 11) := box17503_10_gram778_run16Rows.map Grid.ofRows
private theorem box17503_10_gram778_run16_eq : (box17503_10_gram778_run8.bind (run row17503Orientation.signs 8 0x21a7729692762176a285619491a29762615292a172a182a0)) = box17503_10_gram778_run16 := by decide +kernel

private def box17503_10_gram778_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram778_run16.bind (run row17503Orientation.signs 4 0x21a7729692762176))).map Grid.toRows)
private def box17503_10_gram778_run24 : Option (Grid 11) := box17503_10_gram778_run24Rows.map Grid.ofRows
private theorem box17503_10_gram778_run24_eq : (box17503_10_gram778_run16.bind (run row17503Orientation.signs 4 0x21a7729692762176)) = box17503_10_gram778_run24 := by decide +kernel

private theorem box17503_10_gram778_run : box17503_10_gram777_left.bind (run row17503Orientation.signs 28 0x21a7729692762176a285619491a29762615292a172a182a021a06480a285605297a182a0a980512051a850a884a190a140a1a981a0818031) = box17503_10_gram778_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a7729692762176a285619491a29762615292a172a182a021a06480a285605297a182a0a980512051a850a884a190a140a1a981a0818031 box17503_10_gram778_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7729692762176a285619491a29762615292a172a182a021a06480a285605297a182a0a9805120 box17503_10_gram778_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7729692762176a285619491a29762615292a172a182a0 box17503_10_gram778_run16_eq (box17503_10_gram778_run24_eq)))

def box17503_10_gram778 : Tree 11 := .close 28 0x21a7729692762176a285619491a29762615292a172a182a021a06480a285605297a182a0a980512051a850a884a190a140a1a981a0818031
private theorem box17503_10_gram778_checked : box17503_10_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram777_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram778_run (by decide +kernel)

private def box17503_10_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram777_right.bind (run row17503Orientation.signs 8 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram779_run0 : Option (Grid 11) := box17503_10_gram779_run0Rows.map Grid.ofRows
private theorem box17503_10_gram779_run0_eq : (box17503_10_gram777_right.bind (run row17503Orientation.signs 8 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031)) = box17503_10_gram779_run0 := by decide +kernel

private def box17503_10_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram779_run0.bind (run row17503Orientation.signs 8 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a021a0a980512050a897a1a0819081a031))).map Grid.toRows)
private def box17503_10_gram779_run8 : Option (Grid 11) := box17503_10_gram779_run8Rows.map Grid.ofRows
private theorem box17503_10_gram779_run8_eq : (box17503_10_gram779_run0.bind (run row17503Orientation.signs 8 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a021a0a980512050a897a1a0819081a031)) = box17503_10_gram779_run8 := by decide +kernel

private def box17503_10_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram779_run8.bind (run row17503Orientation.signs 8 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a0))).map Grid.toRows)
private def box17503_10_gram779_run16 : Option (Grid 11) := box17503_10_gram779_run16Rows.map Grid.ofRows
private theorem box17503_10_gram779_run16_eq : (box17503_10_gram779_run8.bind (run row17503Orientation.signs 8 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a0)) = box17503_10_gram779_run16 := by decide +kernel

private def box17503_10_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram779_run16.bind (run row17503Orientation.signs 8 0x83208210321021a932a882a721a772969276a285))).map Grid.toRows)
private def box17503_10_gram779_run24 : Option (Grid 11) := box17503_10_gram779_run24Rows.map Grid.ofRows
private theorem box17503_10_gram779_run24_eq : (box17503_10_gram779_run16.bind (run row17503Orientation.signs 8 0x83208210321021a932a882a721a772969276a285)) = box17503_10_gram779_run24 := by decide +kernel

private def box17503_10_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram779_run24.bind (run row17503Orientation.signs 2 0x83208210))).map Grid.toRows)
private def box17503_10_gram779_run32 : Option (Grid 11) := box17503_10_gram779_run32Rows.map Grid.ofRows
private theorem box17503_10_gram779_run32_eq : (box17503_10_gram779_run24.bind (run row17503Orientation.signs 2 0x83208210)) = box17503_10_gram779_run32 := by decide +kernel

private theorem box17503_10_gram779_run : box17503_10_gram777_right.bind (run row17503Orientation.signs 34 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031) = box17503_10_gram779_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031 box17503_10_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a021a0a980512050a897a1a0819081a031 box17503_10_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a0 box17503_10_gram779_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x83208210321021a932a882a721a772969276a285 box17503_10_gram779_run24_eq (box17503_10_gram779_run32_eq))))

def box17503_10_gram779 : Tree 11 := .close 34 0x83208210321021a932a882a721a772969276a28592a172a1a25182a0218051a8a28582a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031
private theorem box17503_10_gram779_checked : box17503_10_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram777_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram779_run (by decide +kernel)

def box17503_10_gram777 : Tree 11 := .split 4 0x903191a882a5a285 1 8 (138186364133098) box17503_10_gram778 box17503_10_gram779
private theorem box17503_10_gram777_checked : box17503_10_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram776_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram777_run box17503_10_gram777_left_eq box17503_10_gram777_right_eq box17503_10_gram778_checked box17503_10_gram779_checked

private def box17503_10_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram776_right.bind (run row17503Orientation.signs 3 0x9041408184a1))).map Grid.toRows)
private def box17503_10_gram780_run0 : Option (Grid 11) := box17503_10_gram780_run0Rows.map Grid.ofRows
private theorem box17503_10_gram780_run0_eq : (box17503_10_gram776_right.bind (run row17503Orientation.signs 3 0x9041408184a1)) = box17503_10_gram780_run0 := by decide +kernel

private theorem box17503_10_gram780_run : box17503_10_gram776_right.bind (run row17503Orientation.signs 3 0x9041408184a1) = box17503_10_gram780_run0 :=
  box17503_10_gram780_run0_eq

private def box17503_10_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram780_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram780_left : Option (Grid 11) := box17503_10_gram780_leftRows.map Grid.ofRows
private theorem box17503_10_gram780_left_eq : splitChild? row17503Orientation.signs box17503_10_gram780_run0 0 0 1 8 (138186364133098) false = box17503_10_gram780_left := by decide +kernel

private def box17503_10_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram780_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram780_right : Option (Grid 11) := box17503_10_gram780_rightRows.map Grid.ofRows
private theorem box17503_10_gram780_right_eq : splitChild? row17503Orientation.signs box17503_10_gram780_run0 0 0 1 8 (138186364133098) true = box17503_10_gram780_right := by decide +kernel

private def box17503_10_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram780_left.bind (run row17503Orientation.signs 8 0xa092a082905292a1908121a0a98050a8927672a5a28597a175a190a1a98182a075a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram781_run0 : Option (Grid 11) := box17503_10_gram781_run0Rows.map Grid.ofRows
private theorem box17503_10_gram781_run0_eq : (box17503_10_gram780_left.bind (run row17503Orientation.signs 8 0xa092a082905292a1908121a0a98050a8927672a5a28597a175a190a1a98182a075a851a8918484a1a0818031)) = box17503_10_gram781_run0 := by decide +kernel

private def box17503_10_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram781_run0.bind (run row17503Orientation.signs 8 0xa092a082905292a1908121a0a98050a8927672a5a28597a175a190a1))).map Grid.toRows)
private def box17503_10_gram781_run8 : Option (Grid 11) := box17503_10_gram781_run8Rows.map Grid.ofRows
private theorem box17503_10_gram781_run8_eq : (box17503_10_gram781_run0.bind (run row17503Orientation.signs 8 0xa092a082905292a1908121a0a98050a8927672a5a28597a175a190a1)) = box17503_10_gram781_run8 := by decide +kernel

private def box17503_10_gram781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram781_run8.bind (run row17503Orientation.signs 6 0xa092a082905292a1908121a0))).map Grid.toRows)
private def box17503_10_gram781_run16 : Option (Grid 11) := box17503_10_gram781_run16Rows.map Grid.ofRows
private theorem box17503_10_gram781_run16_eq : (box17503_10_gram781_run8.bind (run row17503Orientation.signs 6 0xa092a082905292a1908121a0)) = box17503_10_gram781_run16 := by decide +kernel

private theorem box17503_10_gram781_run : box17503_10_gram780_left.bind (run row17503Orientation.signs 22 0xa092a082905292a1908121a0a98050a8927672a5a28597a175a190a1a98182a075a851a8918484a1a0818031) = box17503_10_gram781_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa092a082905292a1908121a0a98050a8927672a5a28597a175a190a1a98182a075a851a8918484a1a0818031 box17503_10_gram781_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa092a082905292a1908121a0a98050a8927672a5a28597a175a190a1 box17503_10_gram781_run8_eq (box17503_10_gram781_run16_eq))

def box17503_10_gram781 : Tree 11 := .close 22 0xa092a082905292a1908121a0a98050a8927672a5a28597a175a190a1a98182a075a851a8918484a1a0818031
private theorem box17503_10_gram781_checked : box17503_10_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram780_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram781_run (by decide +kernel)

private def box17503_10_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram780_right.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_10_gram782_run0 : Option (Grid 11) := box17503_10_gram782_run0Rows.map Grid.ofRows
private theorem box17503_10_gram782_run0_eq : (box17503_10_gram780_right.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a981a0818031)) = box17503_10_gram782_run0 := by decide +kernel

private def box17503_10_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram782_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a285725182a021a097a175a1a251a980215051a850a8))).map Grid.toRows)
private def box17503_10_gram782_run8 : Option (Grid 11) := box17503_10_gram782_run8Rows.map Grid.ofRows
private theorem box17503_10_gram782_run8_eq : (box17503_10_gram782_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a285725182a021a097a175a1a251a980215051a850a8)) = box17503_10_gram782_run8 := by decide +kernel

private def box17503_10_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram782_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a285725182a0))).map Grid.toRows)
private def box17503_10_gram782_run16 : Option (Grid 11) := box17503_10_gram782_run16Rows.map Grid.ofRows
private theorem box17503_10_gram782_run16_eq : (box17503_10_gram782_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a285725182a0)) = box17503_10_gram782_run16 := by decide +kernel

private theorem box17503_10_gram782_run : box17503_10_gram780_right.bind (run row17503Orientation.signs 24 0x809490a2905292a19276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a981a0818031) = box17503_10_gram782_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a19276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a981a0818031 box17503_10_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a19276a285725182a021a097a175a1a251a980215051a850a8 box17503_10_gram782_run8_eq (box17503_10_gram782_run16_eq))

def box17503_10_gram782 : Tree 11 := .close 24 0x809490a2905292a19276a285725182a021a097a175a1a251a980215051a850a89184908484a190a140a1a981a0818031
private theorem box17503_10_gram782_checked : box17503_10_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram780_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram782_run (by decide +kernel)

def box17503_10_gram780 : Tree 11 := .split 3 0x9041408184a1 1 8 (138186364133098) box17503_10_gram781 box17503_10_gram782
private theorem box17503_10_gram780_checked : box17503_10_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram776_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram780_run box17503_10_gram780_left_eq box17503_10_gram780_right_eq box17503_10_gram781_checked box17503_10_gram782_checked

def box17503_10_gram776 : Tree 11 := .split 3 0xa041408184a1 8 10 (-136319630653018) box17503_10_gram777 box17503_10_gram780
private theorem box17503_10_gram776_checked : box17503_10_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram775_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram776_run box17503_10_gram776_left_eq box17503_10_gram776_right_eq box17503_10_gram777_checked box17503_10_gram780_checked

private def box17503_10_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram775_right.bind (run row17503Orientation.signs 3 0x903191a451a4))).map Grid.toRows)
private def box17503_10_gram783_run0 : Option (Grid 11) := box17503_10_gram783_run0Rows.map Grid.ofRows
private theorem box17503_10_gram783_run0_eq : (box17503_10_gram775_right.bind (run row17503Orientation.signs 3 0x903191a451a4)) = box17503_10_gram783_run0 := by decide +kernel

private theorem box17503_10_gram783_run : box17503_10_gram775_right.bind (run row17503Orientation.signs 3 0x903191a451a4) = box17503_10_gram783_run0 :=
  box17503_10_gram783_run0_eq

private def box17503_10_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram783_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram783_left : Option (Grid 11) := box17503_10_gram783_leftRows.map Grid.ofRows
private theorem box17503_10_gram783_left_eq : splitChild? row17503Orientation.signs box17503_10_gram783_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram783_left := by decide +kernel

private def box17503_10_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram783_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram783_right : Option (Grid 11) := box17503_10_gram783_rightRows.map Grid.ofRows
private theorem box17503_10_gram783_right_eq : splitChild? row17503Orientation.signs box17503_10_gram783_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram783_right := by decide +kernel

private def box17503_10_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram783_left.bind (run row17503Orientation.signs 8 0x53a8748354a190a14381a371a94191a851a882a587a184a1a081))).map Grid.toRows)
private def box17503_10_gram784_run0 : Option (Grid 11) := box17503_10_gram784_run0Rows.map Grid.ofRows
private theorem box17503_10_gram784_run0_eq : (box17503_10_gram783_left.bind (run row17503Orientation.signs 8 0x53a8748354a190a14381a371a94191a851a882a587a184a1a081)) = box17503_10_gram784_run0 := by decide +kernel

private def box17503_10_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram784_run0.bind (run row17503Orientation.signs 5 0x53a8748354a190a14381))).map Grid.toRows)
private def box17503_10_gram784_run8 : Option (Grid 11) := box17503_10_gram784_run8Rows.map Grid.ofRows
private theorem box17503_10_gram784_run8_eq : (box17503_10_gram784_run0.bind (run row17503Orientation.signs 5 0x53a8748354a190a14381)) = box17503_10_gram784_run8 := by decide +kernel

private theorem box17503_10_gram784_run : box17503_10_gram783_left.bind (run row17503Orientation.signs 13 0x53a8748354a190a14381a371a94191a851a882a587a184a1a081) = box17503_10_gram784_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x53a8748354a190a14381a371a94191a851a882a587a184a1a081 box17503_10_gram784_run0_eq (box17503_10_gram784_run8_eq)

private def box17503_10_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram784_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram784_left : Option (Grid 11) := box17503_10_gram784_leftRows.map Grid.ofRows
private theorem box17503_10_gram784_left_eq : splitChild? row17503Orientation.signs box17503_10_gram784_run8 0 0 1 8 (138186364133098) false = box17503_10_gram784_left := by decide +kernel

private def box17503_10_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram784_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram784_right : Option (Grid 11) := box17503_10_gram784_rightRows.map Grid.ofRows
private theorem box17503_10_gram784_right_eq : splitChild? row17503Orientation.signs box17503_10_gram784_run8 0 0 1 8 (138186364133098) true = box17503_10_gram784_right := by decide +kernel

private def box17503_10_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram784_left.bind (run row17503Orientation.signs 8 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a85198954397a14381a081a031a98053a8718387a184a1a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram785_run0 : Option (Grid 11) := box17503_10_gram785_run0Rows.map Grid.ofRows
private theorem box17503_10_gram785_run0_eq : (box17503_10_gram784_left.bind (run row17503Orientation.signs 8 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a85198954397a14381a081a031a98053a8718387a184a1a3819381a08190818031)) = box17503_10_gram785_run0 := by decide +kernel

private def box17503_10_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram785_run0.bind (run row17503Orientation.signs 8 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a85198954397a14381a081a031a98053a8))).map Grid.toRows)
private def box17503_10_gram785_run8 : Option (Grid 11) := box17503_10_gram785_run8Rows.map Grid.ofRows
private theorem box17503_10_gram785_run8_eq : (box17503_10_gram785_run0.bind (run row17503Orientation.signs 8 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a85198954397a14381a081a031a98053a8)) = box17503_10_gram785_run8 := by decide +kernel

private def box17503_10_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram785_run8.bind (run row17503Orientation.signs 8 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a8))).map Grid.toRows)
private def box17503_10_gram785_run16 : Option (Grid 11) := box17503_10_gram785_run16Rows.map Grid.ofRows
private theorem box17503_10_gram785_run16_eq : (box17503_10_gram785_run8.bind (run row17503Orientation.signs 8 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a8)) = box17503_10_gram785_run16 := by decide +kernel

private def box17503_10_gram785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram785_run16.bind (run row17503Orientation.signs 8 0x821021a982a721a772969276a28592a17251))).map Grid.toRows)
private def box17503_10_gram785_run24 : Option (Grid 11) := box17503_10_gram785_run24Rows.map Grid.ofRows
private theorem box17503_10_gram785_run24_eq : (box17503_10_gram785_run16.bind (run row17503Orientation.signs 8 0x821021a982a721a772969276a28592a17251)) = box17503_10_gram785_run24 := by decide +kernel

private def box17503_10_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram785_run24.bind (run row17503Orientation.signs 1 0x8210))).map Grid.toRows)
private def box17503_10_gram785_run32 : Option (Grid 11) := box17503_10_gram785_run32Rows.map Grid.ofRows
private theorem box17503_10_gram785_run32_eq : (box17503_10_gram785_run24.bind (run row17503Orientation.signs 1 0x8210)) = box17503_10_gram785_run32 := by decide +kernel

private theorem box17503_10_gram785_run : box17503_10_gram784_left.bind (run row17503Orientation.signs 33 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a85198954397a14381a081a031a98053a8718387a184a1a3819381a08190818031) = box17503_10_gram785_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a85198954397a14381a081a031a98053a8718387a184a1a3819381a08190818031 box17503_10_gram785_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a85198954397a14381a081a031a98053a8 box17503_10_gram785_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a8 box17503_10_gram785_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x821021a982a721a772969276a28592a17251 box17503_10_gram785_run24_eq (box17503_10_gram785_run32_eq))))

def box17503_10_gram785 : Tree 11 := .close 33 0x821021a982a721a772969276a28592a1725182a02180213032a8a28575a182a051a85198954397a14381a081a031a98053a8718387a184a1a3819381a08190818031
private theorem box17503_10_gram785_checked : box17503_10_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram784_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram785_run (by decide +kernel)

private def box17503_10_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram784_right.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a851a850a85198a09895a37183504387a184a1a981a3819381a081908140818031))).map Grid.toRows)
private def box17503_10_gram786_run0 : Option (Grid 11) := box17503_10_gram786_run0Rows.map Grid.ofRows
private theorem box17503_10_gram786_run0_eq : (box17503_10_gram784_right.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a851a850a85198a09895a37183504387a184a1a981a3819381a081908140818031)) = box17503_10_gram786_run0 := by decide +kernel

private def box17503_10_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram786_run0.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a851a850a85198a09895a37183504387a1))).map Grid.toRows)
private def box17503_10_gram786_run8 : Option (Grid 11) := box17503_10_gram786_run8Rows.map Grid.ofRows
private theorem box17503_10_gram786_run8_eq : (box17503_10_gram786_run0.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a851a850a85198a09895a37183504387a1)) = box17503_10_gram786_run8 := by decide +kernel

private def box17503_10_gram786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram786_run8.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a8))).map Grid.toRows)
private def box17503_10_gram786_run16 : Option (Grid 11) := box17503_10_gram786_run16Rows.map Grid.ofRows
private theorem box17503_10_gram786_run16_eq : (box17503_10_gram786_run8.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a8)) = box17503_10_gram786_run16 := by decide +kernel

private def box17503_10_gram786_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram786_run16.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781))).map Grid.toRows)
private def box17503_10_gram786_run24 : Option (Grid 11) := box17503_10_gram786_run24Rows.map Grid.ofRows
private theorem box17503_10_gram786_run24_eq : (box17503_10_gram786_run16.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781)) = box17503_10_gram786_run24 := by decide +kernel

private def box17503_10_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram786_run24.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a18490))).map Grid.toRows)
private def box17503_10_gram786_run32 : Option (Grid 11) := box17503_10_gram786_run32Rows.map Grid.ofRows
private theorem box17503_10_gram786_run32_eq : (box17503_10_gram786_run24.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a18490)) = box17503_10_gram786_run32 := by decide +kernel

private def box17503_10_gram786_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram786_run32.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571))).map Grid.toRows)
private def box17503_10_gram786_run40 : Option (Grid 11) := box17503_10_gram786_run40Rows.map Grid.ofRows
private theorem box17503_10_gram786_run40_eq : (box17503_10_gram786_run32.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571)) = box17503_10_gram786_run40 := by decide +kernel

private def box17503_10_gram786_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram786_run40.bind (run row17503Orientation.signs 8 0x60516521502121802150823061306320512032105098217690766194615260526571))).map Grid.toRows)
private def box17503_10_gram786_run48 : Option (Grid 11) := box17503_10_gram786_run48Rows.map Grid.ofRows
private theorem box17503_10_gram786_run48_eq : (box17503_10_gram786_run40.bind (run row17503Orientation.signs 8 0x60516521502121802150823061306320512032105098217690766194615260526571)) = box17503_10_gram786_run48 := by decide +kernel

private def box17503_10_gram786_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram786_run48.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120))).map Grid.toRows)
private def box17503_10_gram786_run56 : Option (Grid 11) := box17503_10_gram786_run56Rows.map Grid.ofRows
private theorem box17503_10_gram786_run56_eq : (box17503_10_gram786_run48.bind (run row17503Orientation.signs 8 0x605165215021218021508230613063205120)) = box17503_10_gram786_run56 := by decide +kernel

private def box17503_10_gram786_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram786_run56.bind (run row17503Orientation.signs 1 0x6051))).map Grid.toRows)
private def box17503_10_gram786_run64 : Option (Grid 11) := box17503_10_gram786_run64Rows.map Grid.ofRows
private theorem box17503_10_gram786_run64_eq : (box17503_10_gram786_run56.bind (run row17503Orientation.signs 1 0x6051)) = box17503_10_gram786_run64 := by decide +kernel

private theorem box17503_10_gram786_run : box17503_10_gram784_right.bind (run row17503Orientation.signs 65 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a851a850a85198a09895a37183504387a184a1a981a3819381a081908140818031) = box17503_10_gram786_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a851a850a85198a09895a37183504387a184a1a981a3819381a081908140818031 box17503_10_gram786_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a851a850a85198a09895a37183504387a1 box17503_10_gram786_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a8 box17503_10_gram786_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781 box17503_10_gram786_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a18490 box17503_10_gram786_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571 box17503_10_gram786_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x60516521502121802150823061306320512032105098217690766194615260526571 box17503_10_gram786_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x605165215021218021508230613063205120 box17503_10_gram786_run56_eq (box17503_10_gram786_run64_eq))))))))

def box17503_10_gram786 : Tree 11 := .close 65 0x605165215021218021508230613063205120321050982176907661946152605265717251648061205198605275a186716571403195a851986194954375a154a1849061a9519864a7954397a174a154a19781938143814081a9417031849053a891a851a850a85198a09895a37183504387a184a1a981a3819381a081908140818031
private theorem box17503_10_gram786_checked : box17503_10_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram784_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram786_run (by decide +kernel)

def box17503_10_gram784 : Tree 11 := .split 13 0x53a8748354a190a14381a371a94191a851a882a587a184a1a081 1 8 (138186364133098) box17503_10_gram785 box17503_10_gram786
private theorem box17503_10_gram784_checked : box17503_10_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram783_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram784_run box17503_10_gram784_left_eq box17503_10_gram784_right_eq box17503_10_gram785_checked box17503_10_gram786_checked

private def box17503_10_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram783_right.bind (run row17503Orientation.signs 3 0xa03191a8a381))).map Grid.toRows)
private def box17503_10_gram787_run0 : Option (Grid 11) := box17503_10_gram787_run0Rows.map Grid.ofRows
private theorem box17503_10_gram787_run0_eq : (box17503_10_gram783_right.bind (run row17503Orientation.signs 3 0xa03191a8a381)) = box17503_10_gram787_run0 := by decide +kernel

private theorem box17503_10_gram787_run : box17503_10_gram783_right.bind (run row17503Orientation.signs 3 0xa03191a8a381) = box17503_10_gram787_run0 :=
  box17503_10_gram787_run0_eq

private def box17503_10_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram787_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram787_left : Option (Grid 11) := box17503_10_gram787_leftRows.map Grid.ofRows
private theorem box17503_10_gram787_left_eq : splitChild? row17503Orientation.signs box17503_10_gram787_run0 0 0 1 8 (138186364133098) false = box17503_10_gram787_left := by decide +kernel

private def box17503_10_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram787_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram787_right : Option (Grid 11) := box17503_10_gram787_rightRows.map Grid.ofRows
private theorem box17503_10_gram787_right_eq : splitChild? row17503Orientation.signs box17503_10_gram787_run0 0 0 1 8 (138186364133098) true = box17503_10_gram787_right := by decide +kernel

private def box17503_10_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram787_left.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a121a0a980a28582a0958050a8908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_10_gram788_run0 : Option (Grid 11) := box17503_10_gram788_run0Rows.map Grid.ofRows
private theorem box17503_10_gram788_run0_eq : (box17503_10_gram787_left.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a121a0a980a28582a0958050a8908484a190a140a1a981a0818031)) = box17503_10_gram788_run0 := by decide +kernel

private def box17503_10_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram788_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a121a0a980a28582a09580))).map Grid.toRows)
private def box17503_10_gram788_run8 : Option (Grid 11) := box17503_10_gram788_run8Rows.map Grid.ofRows
private theorem box17503_10_gram788_run8_eq : (box17503_10_gram788_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a121a0a980a28582a09580)) = box17503_10_gram788_run8 := by decide +kernel

private def box17503_10_gram788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram788_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098))).map Grid.toRows)
private def box17503_10_gram788_run16 : Option (Grid 11) := box17503_10_gram788_run16Rows.map Grid.ofRows
private theorem box17503_10_gram788_run16_eq : (box17503_10_gram788_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098)) = box17503_10_gram788_run16 := by decide +kernel

private def box17503_10_gram788_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram788_run16.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_10_gram788_run24 : Option (Grid 11) := box17503_10_gram788_run24Rows.map Grid.ofRows
private theorem box17503_10_gram788_run24_eq : (box17503_10_gram788_run16.bind (run row17503Orientation.signs 1 0x9084)) = box17503_10_gram788_run24 := by decide +kernel

private theorem box17503_10_gram788_run : box17503_10_gram787_left.bind (run row17503Orientation.signs 25 0x908490a240a1a941a0418490a9809180409890a2905292a121a0a980a28582a0958050a8908484a190a140a1a981a0818031) = box17503_10_gram788_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x908490a240a1a941a0418490a9809180409890a2905292a121a0a980a28582a0958050a8908484a190a140a1a981a0818031 box17503_10_gram788_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a240a1a941a0418490a9809180409890a2905292a121a0a980a28582a09580 box17503_10_gram788_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a240a1a941a0418490a98091804098 box17503_10_gram788_run16_eq (box17503_10_gram788_run24_eq)))

def box17503_10_gram788 : Tree 11 := .close 25 0x908490a240a1a941a0418490a9809180409890a2905292a121a0a980a28582a0958050a8908484a190a140a1a981a0818031
private theorem box17503_10_gram788_checked : box17503_10_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram787_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram788_run (by decide +kernel)

private def box17503_10_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram787_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a14381a081908153a891a851a87183a08387a184a190a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram789_run0 : Option (Grid 11) := box17503_10_gram789_run0Rows.map Grid.ofRows
private theorem box17503_10_gram789_run0_eq : (box17503_10_gram787_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a14381a081908153a891a851a87183a08387a184a190a1a981a3819381a0818031)) = box17503_10_gram789_run0 := by decide +kernel

private def box17503_10_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram789_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a14381a081908153a891a851a87183a083))).map Grid.toRows)
private def box17503_10_gram789_run8 : Option (Grid 11) := box17503_10_gram789_run8Rows.map Grid.ofRows
private theorem box17503_10_gram789_run8_eq : (box17503_10_gram789_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a14381a081908153a891a851a87183a083)) = box17503_10_gram789_run8 := by decide +kernel

private def box17503_10_gram789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram789_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a1))).map Grid.toRows)
private def box17503_10_gram789_run16 : Option (Grid 11) := box17503_10_gram789_run16Rows.map Grid.ofRows
private theorem box17503_10_gram789_run16_eq : (box17503_10_gram789_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a1)) = box17503_10_gram789_run16 := by decide +kernel

private def box17503_10_gram789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram789_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a285))).map Grid.toRows)
private def box17503_10_gram789_run24 : Option (Grid 11) := box17503_10_gram789_run24Rows.map Grid.ofRows
private theorem box17503_10_gram789_run24_eq : (box17503_10_gram789_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a285)) = box17503_10_gram789_run24 := by decide +kernel

private def box17503_10_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram789_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a9))).map Grid.toRows)
private def box17503_10_gram789_run32 : Option (Grid 11) := box17503_10_gram789_run32Rows.map Grid.ofRows
private theorem box17503_10_gram789_run32_eq : (box17503_10_gram789_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a17251823121a0321021a9)) = box17503_10_gram789_run32 := by decide +kernel

private def box17503_10_gram789_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram789_run32.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_10_gram789_run40 : Option (Grid 11) := box17503_10_gram789_run40Rows.map Grid.ofRows
private theorem box17503_10_gram789_run40_eq : (box17503_10_gram789_run32.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_10_gram789_run40 := by decide +kernel

private theorem box17503_10_gram789_run : box17503_10_gram787_right.bind (run row17503Orientation.signs 44 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a14381a081908153a891a851a87183a08387a184a190a1a981a3819381a0818031) = box17503_10_gram789_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a14381a081908153a891a851a87183a08387a184a190a1a981a3819381a0818031 box17503_10_gram789_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a14381a081908153a891a851a87183a083 box17503_10_gram789_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a1 box17503_10_gram789_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a285 box17503_10_gram789_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a285976292a17251823121a0321021a9 box17503_10_gram789_run32_eq (box17503_10_gram789_run40_eq)))))

def box17503_10_gram789 : Tree 11 := .close 44 0x21a7219772969276a285976292a17251823121a0321021a972969276a28592a1725182a021a0a28575a182a0a98051a85198954397a154a14381a081908153a891a851a87183a08387a184a190a1a981a3819381a0818031
private theorem box17503_10_gram789_checked : box17503_10_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram787_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram789_run (by decide +kernel)

def box17503_10_gram787 : Tree 11 := .split 3 0xa03191a8a381 1 8 (138186364133098) box17503_10_gram788 box17503_10_gram789
private theorem box17503_10_gram787_checked : box17503_10_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram783_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram787_run box17503_10_gram787_left_eq box17503_10_gram787_right_eq box17503_10_gram788_checked box17503_10_gram789_checked

def box17503_10_gram783 : Tree 11 := .split 3 0x903191a451a4 8 10 (-136319630653018) box17503_10_gram784 box17503_10_gram787
private theorem box17503_10_gram783_checked : box17503_10_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram775_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram783_run box17503_10_gram783_left_eq box17503_10_gram783_right_eq box17503_10_gram784_checked box17503_10_gram787_checked

def box17503_10_gram775 : Tree 11 := .split 2 0x938191a8 1 10 (111268983051703) box17503_10_gram776 box17503_10_gram783
private theorem box17503_10_gram775_checked : box17503_10_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram763_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram775_run box17503_10_gram775_left_eq box17503_10_gram775_right_eq box17503_10_gram776_checked box17503_10_gram783_checked

def box17503_10_gram763 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram764 box17503_10_gram775
theorem box17503_10_gram763_checked : box17503_10_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram762_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram763_run box17503_10_gram763_left_eq box17503_10_gram763_right_eq box17503_10_gram764_checked box17503_10_gram775_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
