module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram715_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram723_run0 : Option (Grid 11) := box17503_13_gram723_run0Rows.map Grid.ofRows
private theorem box17503_13_gram723_run0_eq : (box17503_13_gram715_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram723_run0 := by decide +kernel

private theorem box17503_13_gram723_run : box17503_13_gram715_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram723_run0 :=
  box17503_13_gram723_run0_eq

private def box17503_13_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram723_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
private def box17503_13_gram723_left : Option (Grid 11) := box17503_13_gram723_leftRows.map Grid.ofRows
private theorem box17503_13_gram723_left_eq : splitChild? row17503Orientation.signs box17503_13_gram723_run0 0 0 1 10 (125969007956762) false = box17503_13_gram723_left := by decide +kernel

private def box17503_13_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram723_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
private def box17503_13_gram723_right : Option (Grid 11) := box17503_13_gram723_rightRows.map Grid.ofRows
private theorem box17503_13_gram723_right_eq : splitChild? row17503Orientation.signs box17503_13_gram723_run0 0 0 1 10 (125969007956762) true = box17503_13_gram723_right := by decide +kernel

private def box17503_13_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram723_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_13_gram724_run0 : Option (Grid 11) := box17503_13_gram724_run0Rows.map Grid.ofRows
private theorem box17503_13_gram724_run0_eq : (box17503_13_gram723_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_13_gram724_run0 := by decide +kernel

private theorem box17503_13_gram724_run : box17503_13_gram723_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_13_gram724_run0 :=
  box17503_13_gram724_run0_eq

private def box17503_13_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram724_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram724_left : Option (Grid 11) := box17503_13_gram724_leftRows.map Grid.ofRows
private theorem box17503_13_gram724_left_eq : splitChild? row17503Orientation.signs box17503_13_gram724_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram724_left := by decide +kernel

private def box17503_13_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram724_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram724_right : Option (Grid 11) := box17503_13_gram724_rightRows.map Grid.ofRows
private theorem box17503_13_gram724_right_eq : splitChild? row17503Orientation.signs box17503_13_gram724_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram724_right := by decide +kernel

private def box17503_13_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram724_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1))).map Grid.toRows)
private def box17503_13_gram725_run0 : Option (Grid 11) := box17503_13_gram725_run0Rows.map Grid.ofRows
private theorem box17503_13_gram725_run0_eq : (box17503_13_gram724_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1)) = box17503_13_gram725_run0 := by decide +kernel

private theorem box17503_13_gram725_run : box17503_13_gram724_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1) = box17503_13_gram725_run0 :=
  box17503_13_gram725_run0_eq

private def box17503_13_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram725_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram725_left : Option (Grid 11) := box17503_13_gram725_leftRows.map Grid.ofRows
private theorem box17503_13_gram725_left_eq : splitChild? row17503Orientation.signs box17503_13_gram725_run0 0 0 1 8 (80014236450439) false = box17503_13_gram725_left := by decide +kernel

private def box17503_13_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram725_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram725_right : Option (Grid 11) := box17503_13_gram725_rightRows.map Grid.ofRows
private theorem box17503_13_gram725_right_eq : splitChild? row17503Orientation.signs box17503_13_gram725_run0 0 0 1 8 (80014236450439) true = box17503_13_gram725_right := by decide +kernel

private def box17503_13_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram725_left.bind (run row17503Orientation.signs 8 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a14081904184a082a021a8a285918482a1408184a0a9802180a0814081803184a0))).map Grid.toRows)
private def box17503_13_gram726_run0 : Option (Grid 11) := box17503_13_gram726_run0Rows.map Grid.ofRows
private theorem box17503_13_gram726_run0_eq : (box17503_13_gram725_left.bind (run row17503Orientation.signs 8 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a14081904184a082a021a8a285918482a1408184a0a9802180a0814081803184a0)) = box17503_13_gram726_run0 := by decide +kernel

private def box17503_13_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram726_run0.bind (run row17503Orientation.signs 8 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a14081904184a082a021a8a285918482a1))).map Grid.toRows)
private def box17503_13_gram726_run8 : Option (Grid 11) := box17503_13_gram726_run8Rows.map Grid.ofRows
private theorem box17503_13_gram726_run8_eq : (box17503_13_gram726_run0.bind (run row17503Orientation.signs 8 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a14081904184a082a021a8a285918482a1)) = box17503_13_gram726_run8 := by decide +kernel

private def box17503_13_gram726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram726_run8.bind (run row17503Orientation.signs 8 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a1))).map Grid.toRows)
private def box17503_13_gram726_run16 : Option (Grid 11) := box17503_13_gram726_run16Rows.map Grid.ofRows
private theorem box17503_13_gram726_run16_eq : (box17503_13_gram726_run8.bind (run row17503Orientation.signs 8 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a1)) = box17503_13_gram726_run16 := by decide +kernel

private def box17503_13_gram726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram726_run16.bind (run row17503Orientation.signs 6 0xa9429281a92182a042a021a0))).map Grid.toRows)
private def box17503_13_gram726_run24 : Option (Grid 11) := box17503_13_gram726_run24Rows.map Grid.ofRows
private theorem box17503_13_gram726_run24_eq : (box17503_13_gram726_run16.bind (run row17503Orientation.signs 6 0xa9429281a92182a042a021a0)) = box17503_13_gram726_run24 := by decide +kernel

private theorem box17503_13_gram726_run : box17503_13_gram725_left.bind (run row17503Orientation.signs 30 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a14081904184a082a021a8a285918482a1408184a0a9802180a0814081803184a0) = box17503_13_gram726_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a14081904184a082a021a8a285918482a1408184a0a9802180a0814081803184a0 box17503_13_gram726_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a14081904184a082a021a8a285918482a1 box17503_13_gram726_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a1 box17503_13_gram726_run16_eq (box17503_13_gram726_run24_eq)))

def box17503_13_gram726 : Tree 11 := .close 30 0xa9429281a92182a042a021a0a9204298a285918490849182a08292a14081904184a082a021a8a285918482a1408184a0a9802180a0814081803184a0
private theorem box17503_13_gram726_checked : box17503_13_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram725_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram726_run (by decide +kernel)

private def box17503_13_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram725_right.bind (run row17503Orientation.signs 5 0x518353a8a38187318031))).map Grid.toRows)
private def box17503_13_gram727_run0 : Option (Grid 11) := box17503_13_gram727_run0Rows.map Grid.ofRows
private theorem box17503_13_gram727_run0_eq : (box17503_13_gram725_right.bind (run row17503Orientation.signs 5 0x518353a8a38187318031)) = box17503_13_gram727_run0 := by decide +kernel

private theorem box17503_13_gram727_run : box17503_13_gram725_right.bind (run row17503Orientation.signs 5 0x518353a8a38187318031) = box17503_13_gram727_run0 :=
  box17503_13_gram727_run0_eq

private def box17503_13_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram727_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram727_left : Option (Grid 11) := box17503_13_gram727_leftRows.map Grid.ofRows
private theorem box17503_13_gram727_left_eq : splitChild? row17503Orientation.signs box17503_13_gram727_run0 0 0 1 10 (113591201807175) false = box17503_13_gram727_left := by decide +kernel

private def box17503_13_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram727_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram727_right : Option (Grid 11) := box17503_13_gram727_rightRows.map Grid.ofRows
private theorem box17503_13_gram727_right_eq : splitChild? row17503Orientation.signs box17503_13_gram727_run0 0 0 1 10 (113591201807175) true = box17503_13_gram727_right := by decide +kernel

private def box17503_13_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram727_left.bind (run row17503Orientation.signs 4 0x408184a084a1a081))).map Grid.toRows)
private def box17503_13_gram728_run0 : Option (Grid 11) := box17503_13_gram728_run0Rows.map Grid.ofRows
private theorem box17503_13_gram728_run0_eq : (box17503_13_gram727_left.bind (run row17503Orientation.signs 4 0x408184a084a1a081)) = box17503_13_gram728_run0 := by decide +kernel

private theorem box17503_13_gram728_run : box17503_13_gram727_left.bind (run row17503Orientation.signs 4 0x408184a084a1a081) = box17503_13_gram728_run0 :=
  box17503_13_gram728_run0_eq

private def box17503_13_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram728_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram728_left : Option (Grid 11) := box17503_13_gram728_leftRows.map Grid.ofRows
private theorem box17503_13_gram728_left_eq : splitChild? row17503Orientation.signs box17503_13_gram728_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram728_left := by decide +kernel

private def box17503_13_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram728_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram728_right : Option (Grid 11) := box17503_13_gram728_rightRows.map Grid.ofRows
private theorem box17503_13_gram728_right_eq : splitChild? row17503Orientation.signs box17503_13_gram728_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram728_right := by decide +kernel

private def box17503_13_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram728_left.bind (run row17503Orientation.signs 8 0x321021a932a89276a285918482a197817281a371a25184a0a980218051a882a591849084718387a1a381a08184a0))).map Grid.toRows)
private def box17503_13_gram729_run0 : Option (Grid 11) := box17503_13_gram729_run0Rows.map Grid.ofRows
private theorem box17503_13_gram729_run0_eq : (box17503_13_gram728_left.bind (run row17503Orientation.signs 8 0x321021a932a89276a285918482a197817281a371a25184a0a980218051a882a591849084718387a1a381a08184a0)) = box17503_13_gram729_run0 := by decide +kernel

private def box17503_13_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram729_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a285918482a197817281a371a25184a0a980218051a8))).map Grid.toRows)
private def box17503_13_gram729_run8 : Option (Grid 11) := box17503_13_gram729_run8Rows.map Grid.ofRows
private theorem box17503_13_gram729_run8_eq : (box17503_13_gram729_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a285918482a197817281a371a25184a0a980218051a8)) = box17503_13_gram729_run8 := by decide +kernel

private def box17503_13_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram729_run8.bind (run row17503Orientation.signs 7 0x321021a932a89276a285918482a1))).map Grid.toRows)
private def box17503_13_gram729_run16 : Option (Grid 11) := box17503_13_gram729_run16Rows.map Grid.ofRows
private theorem box17503_13_gram729_run16_eq : (box17503_13_gram729_run8.bind (run row17503Orientation.signs 7 0x321021a932a89276a285918482a1)) = box17503_13_gram729_run16 := by decide +kernel

private theorem box17503_13_gram729_run : box17503_13_gram728_left.bind (run row17503Orientation.signs 23 0x321021a932a89276a285918482a197817281a371a25184a0a980218051a882a591849084718387a1a381a08184a0) = box17503_13_gram729_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321021a932a89276a285918482a197817281a371a25184a0a980218051a882a591849084718387a1a381a08184a0 box17503_13_gram729_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a89276a285918482a197817281a371a25184a0a980218051a8 box17503_13_gram729_run8_eq (box17503_13_gram729_run16_eq))

def box17503_13_gram729 : Tree 11 := .close 23 0x321021a932a89276a285918482a197817281a371a25184a0a980218051a882a591849084718387a1a381a08184a0
private theorem box17503_13_gram729_checked : box17503_13_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram728_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram729_run (by decide +kernel)

private def box17503_13_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram728_right.bind (run row17503Orientation.signs 8 0xa291a981a281218021308210321021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a0877183708387a1a081408184a0))).map Grid.toRows)
private def box17503_13_gram730_run0 : Option (Grid 11) := box17503_13_gram730_run0Rows.map Grid.ofRows
private theorem box17503_13_gram730_run0_eq : (box17503_13_gram728_right.bind (run row17503Orientation.signs 8 0xa291a981a281218021308210321021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a0877183708387a1a081408184a0)) = box17503_13_gram730_run0 := by decide +kernel

private def box17503_13_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram730_run0.bind (run row17503Orientation.signs 8 0xa291a981a281218021308210321021a99276a28572859184a981978184a08240421075a8a08791844081873184a0))).map Grid.toRows)
private def box17503_13_gram730_run8 : Option (Grid 11) := box17503_13_gram730_run8Rows.map Grid.ofRows
private theorem box17503_13_gram730_run8_eq : (box17503_13_gram730_run0.bind (run row17503Orientation.signs 8 0xa291a981a281218021308210321021a99276a28572859184a981978184a08240421075a8a08791844081873184a0)) = box17503_13_gram730_run8 := by decide +kernel

private def box17503_13_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram730_run8.bind (run row17503Orientation.signs 8 0xa291a981a281218021308210321021a99276a28572859184a981978184a0))).map Grid.toRows)
private def box17503_13_gram730_run16 : Option (Grid 11) := box17503_13_gram730_run16Rows.map Grid.ofRows
private theorem box17503_13_gram730_run16_eq : (box17503_13_gram730_run8.bind (run row17503Orientation.signs 8 0xa291a981a281218021308210321021a99276a28572859184a981978184a0)) = box17503_13_gram730_run16 := by decide +kernel

private def box17503_13_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram730_run16.bind (run row17503Orientation.signs 7 0xa291a981a2812180213082103210))).map Grid.toRows)
private def box17503_13_gram730_run24 : Option (Grid 11) := box17503_13_gram730_run24Rows.map Grid.ofRows
private theorem box17503_13_gram730_run24_eq : (box17503_13_gram730_run16.bind (run row17503Orientation.signs 7 0xa291a981a2812180213082103210)) = box17503_13_gram730_run24 := by decide +kernel

private theorem box17503_13_gram730_run : box17503_13_gram728_right.bind (run row17503Orientation.signs 31 0xa291a981a281218021308210321021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a0877183708387a1a081408184a0) = box17503_13_gram730_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa291a981a281218021308210321021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a0877183708387a1a081408184a0 box17503_13_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa291a981a281218021308210321021a99276a28572859184a981978184a08240421075a8a08791844081873184a0 box17503_13_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa291a981a281218021308210321021a99276a28572859184a981978184a0 box17503_13_gram730_run16_eq (box17503_13_gram730_run24_eq)))

def box17503_13_gram730 : Tree 11 := .close 31 0xa291a981a281218021308210321021a99276a28572859184a981978184a08240421075a8a08791844081873184a042a0a0877183708387a1a081408184a0
private theorem box17503_13_gram730_checked : box17503_13_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram728_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram730_run (by decide +kernel)

def box17503_13_gram728 : Tree 11 := .split 4 0x408184a084a1a081 8 10 (-138346814106351) box17503_13_gram729 box17503_13_gram730
private theorem box17503_13_gram728_checked : box17503_13_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram727_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram728_run box17503_13_gram728_left_eq box17503_13_gram728_right_eq box17503_13_gram729_checked box17503_13_gram730_checked

private def box17503_13_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram727_right.bind (run row17503Orientation.signs 4 0x4081904191a4a041))).map Grid.toRows)
private def box17503_13_gram731_run0 : Option (Grid 11) := box17503_13_gram731_run0Rows.map Grid.ofRows
private theorem box17503_13_gram731_run0_eq : (box17503_13_gram727_right.bind (run row17503Orientation.signs 4 0x4081904191a4a041)) = box17503_13_gram731_run0 := by decide +kernel

private theorem box17503_13_gram731_run : box17503_13_gram727_right.bind (run row17503Orientation.signs 4 0x4081904191a4a041) = box17503_13_gram731_run0 :=
  box17503_13_gram731_run0_eq

private def box17503_13_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram731_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram731_left : Option (Grid 11) := box17503_13_gram731_leftRows.map Grid.ofRows
private theorem box17503_13_gram731_left_eq : splitChild? row17503Orientation.signs box17503_13_gram731_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram731_left := by decide +kernel

private def box17503_13_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram731_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram731_right : Option (Grid 11) := box17503_13_gram731_rightRows.map Grid.ofRows
private theorem box17503_13_gram731_right_eq : splitChild? row17503Orientation.signs box17503_13_gram731_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram731_right := by decide +kernel

private def box17503_13_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram731_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a184a082a0a980a28582a190814081a251904184a0218051a882a591849084a081408184a0))).map Grid.toRows)
private def box17503_13_gram732_run0 : Option (Grid 11) := box17503_13_gram732_run0Rows.map Grid.ofRows
private theorem box17503_13_gram732_run0_eq : (box17503_13_gram731_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a184a082a0a980a28582a190814081a251904184a0218051a882a591849084a081408184a0)) = box17503_13_gram732_run0 := by decide +kernel

private def box17503_13_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram732_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292a184a082a0a980a28582a190814081a251904184a0))).map Grid.toRows)
private def box17503_13_gram732_run8 : Option (Grid 11) := box17503_13_gram732_run8Rows.map Grid.ofRows
private theorem box17503_13_gram732_run8_eq : (box17503_13_gram732_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292a184a082a0a980a28582a190814081a251904184a0)) = box17503_13_gram732_run8 := by decide +kernel

private def box17503_13_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram732_run8.bind (run row17503Orientation.signs 6 0x809490a2a08292a184a082a0))).map Grid.toRows)
private def box17503_13_gram732_run16 : Option (Grid 11) := box17503_13_gram732_run16Rows.map Grid.ofRows
private theorem box17503_13_gram732_run16_eq : (box17503_13_gram732_run8.bind (run row17503Orientation.signs 6 0x809490a2a08292a184a082a0)) = box17503_13_gram732_run16 := by decide +kernel

private theorem box17503_13_gram732_run : box17503_13_gram731_left.bind (run row17503Orientation.signs 22 0x809490a2a08292a184a082a0a980a28582a190814081a251904184a0218051a882a591849084a081408184a0) = box17503_13_gram732_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2a08292a184a082a0a980a28582a190814081a251904184a0218051a882a591849084a081408184a0 box17503_13_gram732_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2a08292a184a082a0a980a28582a190814081a251904184a0 box17503_13_gram732_run8_eq (box17503_13_gram732_run16_eq))

def box17503_13_gram732 : Tree 11 := .close 22 0x809490a2a08292a184a082a0a980a28582a190814081a251904184a0218051a882a591849084a081408184a0
private theorem box17503_13_gram732_checked : box17503_13_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram732_run (by decide +kernel)

private def box17503_13_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram731_right.bind (run row17503Orientation.signs 8 0x84a042a09184408184a0408184a051a887a1a081))).map Grid.toRows)
private def box17503_13_gram733_run0 : Option (Grid 11) := box17503_13_gram733_run0Rows.map Grid.ofRows
private theorem box17503_13_gram733_run0_eq : (box17503_13_gram731_right.bind (run row17503Orientation.signs 8 0x84a042a09184408184a0408184a051a887a1a081)) = box17503_13_gram733_run0 := by decide +kernel

private def box17503_13_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram733_run0.bind (run row17503Orientation.signs 2 0x84a042a0))).map Grid.toRows)
private def box17503_13_gram733_run8 : Option (Grid 11) := box17503_13_gram733_run8Rows.map Grid.ofRows
private theorem box17503_13_gram733_run8_eq : (box17503_13_gram733_run0.bind (run row17503Orientation.signs 2 0x84a042a0)) = box17503_13_gram733_run8 := by decide +kernel

private theorem box17503_13_gram733_run : box17503_13_gram731_right.bind (run row17503Orientation.signs 10 0x84a042a09184408184a0408184a051a887a1a081) = box17503_13_gram733_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a042a09184408184a0408184a051a887a1a081 box17503_13_gram733_run0_eq (box17503_13_gram733_run8_eq)

private def box17503_13_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram733_run8 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram733_left : Option (Grid 11) := box17503_13_gram733_leftRows.map Grid.ofRows
private theorem box17503_13_gram733_left_eq : splitChild? row17503Orientation.signs box17503_13_gram733_run8 0 0 1 8 (92036397290824) false = box17503_13_gram733_left := by decide +kernel

private def box17503_13_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram733_run8 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram733_right : Option (Grid 11) := box17503_13_gram733_rightRows.map Grid.ofRows
private theorem box17503_13_gram733_right_eq : splitChild? row17503Orientation.signs box17503_13_gram733_run8 0 0 1 8 (92036397290824) true = box17503_13_gram733_right := by decide +kernel

private def box17503_13_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram733_left.bind (run row17503Orientation.signs 8 0x21a721877296a28587a192a182a1a9819781a2512180))).map Grid.toRows)
private def box17503_13_gram734_run0 : Option (Grid 11) := box17503_13_gram734_run0Rows.map Grid.ofRows
private theorem box17503_13_gram734_run0_eq : (box17503_13_gram733_left.bind (run row17503Orientation.signs 8 0x21a721877296a28587a192a182a1a9819781a2512180)) = box17503_13_gram734_run0 := by decide +kernel

private def box17503_13_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram734_run0.bind (run row17503Orientation.signs 3 0x21a721877296))).map Grid.toRows)
private def box17503_13_gram734_run8 : Option (Grid 11) := box17503_13_gram734_run8Rows.map Grid.ofRows
private theorem box17503_13_gram734_run8_eq : (box17503_13_gram734_run0.bind (run row17503Orientation.signs 3 0x21a721877296)) = box17503_13_gram734_run8 := by decide +kernel

private theorem box17503_13_gram734_run : box17503_13_gram733_left.bind (run row17503Orientation.signs 11 0x21a721877296a28587a192a182a1a9819781a2512180) = box17503_13_gram734_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a721877296a28587a192a182a1a9819781a2512180 box17503_13_gram734_run0_eq (box17503_13_gram734_run8_eq)

def box17503_13_gram734 : Tree 11 := .close 11 0x21a721877296a28587a192a182a1a9819781a2512180
private theorem box17503_13_gram734_checked : box17503_13_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram733_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram734_run (by decide +kernel)

private def box17503_13_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram733_right.bind (run row17503Orientation.signs 8 0x806486926092605292a182a1a281a25182a0a980218021508240421050a89184908450a2a08140818031))).map Grid.toRows)
private def box17503_13_gram735_run0 : Option (Grid 11) := box17503_13_gram735_run0Rows.map Grid.ofRows
private theorem box17503_13_gram735_run0_eq : (box17503_13_gram733_right.bind (run row17503Orientation.signs 8 0x806486926092605292a182a1a281a25182a0a980218021508240421050a89184908450a2a08140818031)) = box17503_13_gram735_run0 := by decide +kernel

private def box17503_13_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram735_run0.bind (run row17503Orientation.signs 8 0x806486926092605292a182a1a281a25182a0a980218021508240))).map Grid.toRows)
private def box17503_13_gram735_run8 : Option (Grid 11) := box17503_13_gram735_run8Rows.map Grid.ofRows
private theorem box17503_13_gram735_run8_eq : (box17503_13_gram735_run0.bind (run row17503Orientation.signs 8 0x806486926092605292a182a1a281a25182a0a980218021508240)) = box17503_13_gram735_run8 := by decide +kernel

private def box17503_13_gram735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram735_run8.bind (run row17503Orientation.signs 5 0x806486926092605292a1))).map Grid.toRows)
private def box17503_13_gram735_run16 : Option (Grid 11) := box17503_13_gram735_run16Rows.map Grid.ofRows
private theorem box17503_13_gram735_run16_eq : (box17503_13_gram735_run8.bind (run row17503Orientation.signs 5 0x806486926092605292a1)) = box17503_13_gram735_run16 := by decide +kernel

private theorem box17503_13_gram735_run : box17503_13_gram733_right.bind (run row17503Orientation.signs 21 0x806486926092605292a182a1a281a25182a0a980218021508240421050a89184908450a2a08140818031) = box17503_13_gram735_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x806486926092605292a182a1a281a25182a0a980218021508240421050a89184908450a2a08140818031 box17503_13_gram735_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x806486926092605292a182a1a281a25182a0a980218021508240 box17503_13_gram735_run8_eq (box17503_13_gram735_run16_eq))

def box17503_13_gram735 : Tree 11 := .close 21 0x806486926092605292a182a1a281a25182a0a980218021508240421050a89184908450a2a08140818031
private theorem box17503_13_gram735_checked : box17503_13_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram733_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram735_run (by decide +kernel)

def box17503_13_gram733 : Tree 11 := .split 10 0x84a042a09184408184a0408184a051a887a1a081 1 8 (92036397290824) box17503_13_gram734 box17503_13_gram735
private theorem box17503_13_gram733_checked : box17503_13_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram731_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram733_run box17503_13_gram733_left_eq box17503_13_gram733_right_eq box17503_13_gram734_checked box17503_13_gram735_checked

def box17503_13_gram731 : Tree 11 := .split 4 0x4081904191a4a041 8 10 (-138346814106351) box17503_13_gram732 box17503_13_gram733
private theorem box17503_13_gram731_checked : box17503_13_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram727_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram731_run box17503_13_gram731_left_eq box17503_13_gram731_right_eq box17503_13_gram732_checked box17503_13_gram733_checked

def box17503_13_gram727 : Tree 11 := .split 5 0x518353a8a38187318031 1 10 (113591201807175) box17503_13_gram728 box17503_13_gram731
private theorem box17503_13_gram727_checked : box17503_13_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram725_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram727_run box17503_13_gram727_left_eq box17503_13_gram727_right_eq box17503_13_gram728_checked box17503_13_gram731_checked

def box17503_13_gram725 : Tree 11 := .split 6 0xa081a041408182a5a28584a1 1 8 (80014236450439) box17503_13_gram726 box17503_13_gram727
private theorem box17503_13_gram725_checked : box17503_13_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram724_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram725_run box17503_13_gram725_left_eq box17503_13_gram725_right_eq box17503_13_gram726_checked box17503_13_gram727_checked

private def box17503_13_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram724_right.bind (run row17503Orientation.signs 5 0x408184a051a050a8a081))).map Grid.toRows)
private def box17503_13_gram736_run0 : Option (Grid 11) := box17503_13_gram736_run0Rows.map Grid.ofRows
private theorem box17503_13_gram736_run0_eq : (box17503_13_gram724_right.bind (run row17503Orientation.signs 5 0x408184a051a050a8a081)) = box17503_13_gram736_run0 := by decide +kernel

private theorem box17503_13_gram736_run : box17503_13_gram724_right.bind (run row17503Orientation.signs 5 0x408184a051a050a8a081) = box17503_13_gram736_run0 :=
  box17503_13_gram736_run0_eq

private def box17503_13_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram736_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram736_left : Option (Grid 11) := box17503_13_gram736_leftRows.map Grid.ofRows
private theorem box17503_13_gram736_left_eq : splitChild? row17503Orientation.signs box17503_13_gram736_run0 0 0 1 8 (80014236450439) false = box17503_13_gram736_left := by decide +kernel

private def box17503_13_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram736_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram736_right : Option (Grid 11) := box17503_13_gram736_rightRows.map Grid.ofRows
private theorem box17503_13_gram736_right_eq : splitChild? row17503Orientation.signs box17503_13_gram736_run0 0 0 1 8 (80014236450439) true = box17503_13_gram736_right := by decide +kernel

private def box17503_13_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram736_left.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8a285918482a14081904184a021a0a25070a850a850a2a08140818731803184a0))).map Grid.toRows)
private def box17503_13_gram737_run0 : Option (Grid 11) := box17503_13_gram737_run0Rows.map Grid.ofRows
private theorem box17503_13_gram737_run0_eq : (box17503_13_gram736_left.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8a285918482a14081904184a021a0a25070a850a850a2a08140818731803184a0)) = box17503_13_gram737_run0 := by decide +kernel

private def box17503_13_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram737_run0.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8a285918482a14081904184a021a0a250))).map Grid.toRows)
private def box17503_13_gram737_run8 : Option (Grid 11) := box17503_13_gram737_run8Rows.map Grid.ofRows
private theorem box17503_13_gram737_run8_eq : (box17503_13_gram737_run0.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8a285918482a14081904184a021a0a250)) = box17503_13_gram737_run8 := by decide +kernel

private def box17503_13_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram737_run8.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8))).map Grid.toRows)
private def box17503_13_gram737_run16 : Option (Grid 11) := box17503_13_gram737_run16Rows.map Grid.ofRows
private theorem box17503_13_gram737_run16_eq : (box17503_13_gram737_run8.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8)) = box17503_13_gram737_run16 := by decide +kernel

private def box17503_13_gram737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram737_run16.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1))).map Grid.toRows)
private def box17503_13_gram737_run24 : Option (Grid 11) := box17503_13_gram737_run24Rows.map Grid.ofRows
private theorem box17503_13_gram737_run24_eq : (box17503_13_gram737_run16.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1)) = box17503_13_gram737_run24 := by decide +kernel

private def box17503_13_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram737_run24.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a9819081))).map Grid.toRows)
private def box17503_13_gram737_run32 : Option (Grid 11) := box17503_13_gram737_run32Rows.map Grid.ofRows
private theorem box17503_13_gram737_run32_eq : (box17503_13_gram737_run24.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a9819081)) = box17503_13_gram737_run32 := by decide +kernel

private def box17503_13_gram737_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram737_run32.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296))).map Grid.toRows)
private def box17503_13_gram737_run40 : Option (Grid 11) := box17503_13_gram737_run40Rows.map Grid.ofRows
private theorem box17503_13_gram737_run40_eq : (box17503_13_gram737_run32.bind (run row17503Orientation.signs 8 0xa94292a1a29142a09180a940a9204298219821a77296)) = box17503_13_gram737_run40 := by decide +kernel

private def box17503_13_gram737_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram737_run40.bind (run row17503Orientation.signs 3 0xa94292a1a291))).map Grid.toRows)
private def box17503_13_gram737_run48 : Option (Grid 11) := box17503_13_gram737_run48Rows.map Grid.ofRows
private theorem box17503_13_gram737_run48_eq : (box17503_13_gram737_run40.bind (run row17503Orientation.signs 3 0xa94292a1a291)) = box17503_13_gram737_run48 := by decide +kernel

private theorem box17503_13_gram737_run : box17503_13_gram736_left.bind (run row17503Orientation.signs 51 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8a285918482a14081904184a021a0a25070a850a850a2a08140818731803184a0) = box17503_13_gram737_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8a285918482a14081904184a021a0a25070a850a850a2a08140818731803184a0 box17503_13_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8a285918482a14081904184a021a0a250 box17503_13_gram737_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8 box17503_13_gram737_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1 box17503_13_gram737_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a9819081 box17503_13_gram737_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa94292a1a29142a09180a940a9204298219821a77296 box17503_13_gram737_run40_eq (box17503_13_gram737_run48_eq))))))

def box17503_13_gram737 : Tree 11 := .close 51 0xa94292a1a29142a09180a940a9204298219821a77296a28590a29062603292a172a1a981908182a02130a92032109076a285918492a1a9819781908184a082a02130321021a8a285918482a14081904184a021a0a25070a850a850a2a08140818731803184a0
private theorem box17503_13_gram737_checked : box17503_13_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram736_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram737_run (by decide +kernel)

private def box17503_13_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram736_right.bind (run row17503Orientation.signs 3 0x904187318031))).map Grid.toRows)
private def box17503_13_gram738_run0 : Option (Grid 11) := box17503_13_gram738_run0Rows.map Grid.ofRows
private theorem box17503_13_gram738_run0_eq : (box17503_13_gram736_right.bind (run row17503Orientation.signs 3 0x904187318031)) = box17503_13_gram738_run0 := by decide +kernel

private theorem box17503_13_gram738_run : box17503_13_gram736_right.bind (run row17503Orientation.signs 3 0x904187318031) = box17503_13_gram738_run0 :=
  box17503_13_gram738_run0_eq

private def box17503_13_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram738_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram738_left : Option (Grid 11) := box17503_13_gram738_leftRows.map Grid.ofRows
private theorem box17503_13_gram738_left_eq : splitChild? row17503Orientation.signs box17503_13_gram738_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram738_left := by decide +kernel

private def box17503_13_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram738_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram738_right : Option (Grid 11) := box17503_13_gram738_rightRows.map Grid.ofRows
private theorem box17503_13_gram738_right_eq : splitChild? row17503Orientation.signs box17503_13_gram738_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram738_right := by decide +kernel

private def box17503_13_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram738_left.bind (run row17503Orientation.signs 6 0x918484a051a882a5408184a0))).map Grid.toRows)
private def box17503_13_gram739_run0 : Option (Grid 11) := box17503_13_gram739_run0Rows.map Grid.ofRows
private theorem box17503_13_gram739_run0_eq : (box17503_13_gram738_left.bind (run row17503Orientation.signs 6 0x918484a051a882a5408184a0)) = box17503_13_gram739_run0 := by decide +kernel

private theorem box17503_13_gram739_run : box17503_13_gram738_left.bind (run row17503Orientation.signs 6 0x918484a051a882a5408184a0) = box17503_13_gram739_run0 :=
  box17503_13_gram739_run0_eq

private def box17503_13_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram739_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram739_left : Option (Grid 11) := box17503_13_gram739_leftRows.map Grid.ofRows
private theorem box17503_13_gram739_left_eq : splitChild? row17503Orientation.signs box17503_13_gram739_run0 0 0 1 10 (113591201807175) false = box17503_13_gram739_left := by decide +kernel

private def box17503_13_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram739_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram739_right : Option (Grid 11) := box17503_13_gram739_rightRows.map Grid.ofRows
private theorem box17503_13_gram739_right_eq : splitChild? row17503Orientation.signs box17503_13_gram739_run0 0 0 1 10 (113591201807175) true = box17503_13_gram739_right := by decide +kernel

private def box17503_13_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram739_left.bind (run row17503Orientation.signs 8 0x9276728592a1978182a02130321075a821a8a28587a182a1a981a251))).map Grid.toRows)
private def box17503_13_gram740_run0 : Option (Grid 11) := box17503_13_gram740_run0Rows.map Grid.ofRows
private theorem box17503_13_gram740_run0_eq : (box17503_13_gram739_left.bind (run row17503Orientation.signs 8 0x9276728592a1978182a02130321075a821a8a28587a182a1a981a251)) = box17503_13_gram740_run0 := by decide +kernel

private def box17503_13_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram740_run0.bind (run row17503Orientation.signs 6 0x9276728592a1978182a02130))).map Grid.toRows)
private def box17503_13_gram740_run8 : Option (Grid 11) := box17503_13_gram740_run8Rows.map Grid.ofRows
private theorem box17503_13_gram740_run8_eq : (box17503_13_gram740_run0.bind (run row17503Orientation.signs 6 0x9276728592a1978182a02130)) = box17503_13_gram740_run8 := by decide +kernel

private theorem box17503_13_gram740_run : box17503_13_gram739_left.bind (run row17503Orientation.signs 14 0x9276728592a1978182a02130321075a821a8a28587a182a1a981a251) = box17503_13_gram740_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9276728592a1978182a02130321075a821a8a28587a182a1a981a251 box17503_13_gram740_run0_eq (box17503_13_gram740_run8_eq)

def box17503_13_gram740 : Tree 11 := .close 14 0x9276728592a1978182a02130321075a821a8a28587a182a1a981a251
private theorem box17503_13_gram740_checked : box17503_13_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram739_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram740_run (by decide +kernel)

private def box17503_13_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram739_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a981978184a082a0824075a89184718387a14081a251425184a042a051a887a354a1a381a041))).map Grid.toRows)
private def box17503_13_gram741_run0 : Option (Grid 11) := box17503_13_gram741_run0Rows.map Grid.ofRows
private theorem box17503_13_gram741_run0_eq : (box17503_13_gram739_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a981978184a082a0824075a89184718387a14081a251425184a042a051a887a354a1a381a041)) = box17503_13_gram741_run0 := by decide +kernel

private def box17503_13_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram741_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a981978184a082a0824075a89184718387a14081a251))).map Grid.toRows)
private def box17503_13_gram741_run8 : Option (Grid 11) := box17503_13_gram741_run8Rows.map Grid.ofRows
private theorem box17503_13_gram741_run8_eq : (box17503_13_gram741_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a981978184a082a0824075a89184718387a14081a251)) = box17503_13_gram741_run8 := by decide +kernel

private def box17503_13_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram741_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a981978184a0))).map Grid.toRows)
private def box17503_13_gram741_run16 : Option (Grid 11) := box17503_13_gram741_run16Rows.map Grid.ofRows
private theorem box17503_13_gram741_run16_eq : (box17503_13_gram741_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a981978184a0)) = box17503_13_gram741_run16 := by decide +kernel

private def box17503_13_gram741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram741_run16.bind (run row17503Orientation.signs 4 0x2180213082103210))).map Grid.toRows)
private def box17503_13_gram741_run24 : Option (Grid 11) := box17503_13_gram741_run24Rows.map Grid.ofRows
private theorem box17503_13_gram741_run24_eq : (box17503_13_gram741_run16.bind (run row17503Orientation.signs 4 0x2180213082103210)) = box17503_13_gram741_run24 := by decide +kernel

private theorem box17503_13_gram741_run : box17503_13_gram739_right.bind (run row17503Orientation.signs 28 0x218021308210321021a99276a28572859184a981978184a082a0824075a89184718387a14081a251425184a042a051a887a354a1a381a041) = box17503_13_gram741_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x218021308210321021a99276a28572859184a981978184a082a0824075a89184718387a14081a251425184a042a051a887a354a1a381a041 box17503_13_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x218021308210321021a99276a28572859184a981978184a082a0824075a89184718387a14081a251 box17503_13_gram741_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x218021308210321021a99276a28572859184a981978184a0 box17503_13_gram741_run16_eq (box17503_13_gram741_run24_eq)))

def box17503_13_gram741 : Tree 11 := .close 28 0x218021308210321021a99276a28572859184a981978184a082a0824075a89184718387a14081a251425184a042a051a887a354a1a381a041
private theorem box17503_13_gram741_checked : box17503_13_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram739_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram741_run (by decide +kernel)

def box17503_13_gram739 : Tree 11 := .split 6 0x918484a051a882a5408184a0 1 10 (113591201807175) box17503_13_gram740 box17503_13_gram741
private theorem box17503_13_gram739_checked : box17503_13_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram738_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram739_run box17503_13_gram739_left_eq box17503_13_gram739_right_eq box17503_13_gram740_checked box17503_13_gram741_checked

private def box17503_13_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram738_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a9a28582a09580a28591849084a98184a082a082404210a285918482a14081a25184a042a051a850a8a081408184a0))).map Grid.toRows)
private def box17503_13_gram742_run0 : Option (Grid 11) := box17503_13_gram742_run0Rows.map Grid.ofRows
private theorem box17503_13_gram742_run0_eq : (box17503_13_gram738_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a9a28582a09580a28591849084a98184a082a082404210a285918482a14081a25184a042a051a850a8a081408184a0)) = box17503_13_gram742_run0 := by decide +kernel

private def box17503_13_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram742_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a9a28582a09580a28591849084a98184a082a082404210a285918482a14081))).map Grid.toRows)
private def box17503_13_gram742_run8 : Option (Grid 11) := box17503_13_gram742_run8Rows.map Grid.ofRows
private theorem box17503_13_gram742_run8_eq : (box17503_13_gram742_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a9a28582a09580a28591849084a98184a082a082404210a285918482a14081)) = box17503_13_gram742_run8 := by decide +kernel

private def box17503_13_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram742_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a9a28582a09580a28591849084a981))).map Grid.toRows)
private def box17503_13_gram742_run16 : Option (Grid 11) := box17503_13_gram742_run16Rows.map Grid.ofRows
private theorem box17503_13_gram742_run16_eq : (box17503_13_gram742_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a9a28582a09580a28591849084a981)) = box17503_13_gram742_run16 := by decide +kernel

private def box17503_13_gram742_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram742_run16.bind (run row17503Orientation.signs 5 0x8410409890a2905292a1))).map Grid.toRows)
private def box17503_13_gram742_run24 : Option (Grid 11) := box17503_13_gram742_run24Rows.map Grid.ofRows
private theorem box17503_13_gram742_run24_eq : (box17503_13_gram742_run16.bind (run row17503Orientation.signs 5 0x8410409890a2905292a1)) = box17503_13_gram742_run24 := by decide +kernel

private theorem box17503_13_gram742_run : box17503_13_gram738_right.bind (run row17503Orientation.signs 29 0x8410409890a2905292a121a9a28582a09580a28591849084a98184a082a082404210a285918482a14081a25184a042a051a850a8a081408184a0) = box17503_13_gram742_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8410409890a2905292a121a9a28582a09580a28591849084a98184a082a082404210a285918482a14081a25184a042a051a850a8a081408184a0 box17503_13_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8410409890a2905292a121a9a28582a09580a28591849084a98184a082a082404210a285918482a14081 box17503_13_gram742_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8410409890a2905292a121a9a28582a09580a28591849084a981 box17503_13_gram742_run16_eq (box17503_13_gram742_run24_eq)))

def box17503_13_gram742 : Tree 11 := .close 29 0x8410409890a2905292a121a9a28582a09580a28591849084a98184a082a082404210a285918482a14081a25184a042a051a850a8a081408184a0
private theorem box17503_13_gram742_checked : box17503_13_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram738_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram742_run (by decide +kernel)

def box17503_13_gram738 : Tree 11 := .split 3 0x904187318031 8 10 (-113591201807177) box17503_13_gram739 box17503_13_gram742
private theorem box17503_13_gram738_checked : box17503_13_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram736_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram738_run box17503_13_gram738_left_eq box17503_13_gram738_right_eq box17503_13_gram739_checked box17503_13_gram742_checked

def box17503_13_gram736 : Tree 11 := .split 5 0x408184a051a050a8a081 1 8 (80014236450439) box17503_13_gram737 box17503_13_gram738
private theorem box17503_13_gram736_checked : box17503_13_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram724_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram736_run box17503_13_gram736_left_eq box17503_13_gram736_right_eq box17503_13_gram737_checked box17503_13_gram738_checked

def box17503_13_gram724 : Tree 11 := .split 3 0xa041408184a1 8 10 (-125969007956764) box17503_13_gram725 box17503_13_gram736
private theorem box17503_13_gram724_checked : box17503_13_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram723_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram724_run box17503_13_gram724_left_eq box17503_13_gram724_right_eq box17503_13_gram725_checked box17503_13_gram736_checked

private def box17503_13_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram723_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_13_gram743_run0 : Option (Grid 11) := box17503_13_gram743_run0Rows.map Grid.ofRows
private theorem box17503_13_gram743_run0_eq : (box17503_13_gram723_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_13_gram743_run0 := by decide +kernel

private theorem box17503_13_gram743_run : box17503_13_gram723_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_13_gram743_run0 :=
  box17503_13_gram743_run0_eq

private def box17503_13_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram743_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram743_left : Option (Grid 11) := box17503_13_gram743_leftRows.map Grid.ofRows
private theorem box17503_13_gram743_left_eq : splitChild? row17503Orientation.signs box17503_13_gram743_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram743_left := by decide +kernel

private def box17503_13_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram743_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram743_right : Option (Grid 11) := box17503_13_gram743_rightRows.map Grid.ofRows
private theorem box17503_13_gram743_right_eq : splitChild? row17503Orientation.signs box17503_13_gram743_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram743_right := by decide +kernel

private def box17503_13_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram743_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_13_gram744_run0 : Option (Grid 11) := box17503_13_gram744_run0Rows.map Grid.ofRows
private theorem box17503_13_gram744_run0_eq : (box17503_13_gram743_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_13_gram744_run0 := by decide +kernel

private theorem box17503_13_gram744_run : box17503_13_gram743_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_13_gram744_run0 :=
  box17503_13_gram744_run0_eq

private def box17503_13_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram744_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram744_left : Option (Grid 11) := box17503_13_gram744_leftRows.map Grid.ofRows
private theorem box17503_13_gram744_left_eq : splitChild? row17503Orientation.signs box17503_13_gram744_run0 0 0 1 8 (80014236450439) false = box17503_13_gram744_left := by decide +kernel

private def box17503_13_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram744_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram744_right : Option (Grid 11) := box17503_13_gram744_rightRows.map Grid.ofRows
private theorem box17503_13_gram744_right_eq : splitChild? row17503Orientation.signs box17503_13_gram744_run0 0 0 1 8 (80014236450439) true = box17503_13_gram744_right := by decide +kernel

private def box17503_13_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram744_left.bind (run row17503Orientation.signs 8 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a491848254428184a0a9809580421050a8a08190814081a0419041218084a140818031))).map Grid.toRows)
private def box17503_13_gram745_run0 : Option (Grid 11) := box17503_13_gram745_run0Rows.map Grid.ofRows
private theorem box17503_13_gram745_run0_eq : (box17503_13_gram744_left.bind (run row17503Orientation.signs 8 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a491848254428184a0a9809580421050a8a08190814081a0419041218084a140818031)) = box17503_13_gram745_run0 := by decide +kernel

private def box17503_13_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram745_run0.bind (run row17503Orientation.signs 8 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a491848254428184a0a9809580421050a8a081))).map Grid.toRows)
private def box17503_13_gram745_run8 : Option (Grid 11) := box17503_13_gram745_run8Rows.map Grid.ofRows
private theorem box17503_13_gram745_run8_eq : (box17503_13_gram745_run0.bind (run row17503Orientation.signs 8 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a491848254428184a0a9809580421050a8a081)) = box17503_13_gram745_run8 := by decide +kernel

private def box17503_13_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram745_run8.bind (run row17503Orientation.signs 8 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a49184))).map Grid.toRows)
private def box17503_13_gram745_run16 : Option (Grid 11) := box17503_13_gram745_run16Rows.map Grid.ofRows
private theorem box17503_13_gram745_run16_eq : (box17503_13_gram745_run8.bind (run row17503Orientation.signs 8 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a49184)) = box17503_13_gram745_run16 := by decide +kernel

private def box17503_13_gram745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram745_run16.bind (run row17503Orientation.signs 8 0x84104098809490a29052928184a02180a940))).map Grid.toRows)
private def box17503_13_gram745_run24 : Option (Grid 11) := box17503_13_gram745_run24Rows.map Grid.ofRows
private theorem box17503_13_gram745_run24_eq : (box17503_13_gram745_run16.bind (run row17503Orientation.signs 8 0x84104098809490a29052928184a02180a940)) = box17503_13_gram745_run24 := by decide +kernel

private def box17503_13_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram745_run24.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_13_gram745_run32 : Option (Grid 11) := box17503_13_gram745_run32Rows.map Grid.ofRows
private theorem box17503_13_gram745_run32_eq : (box17503_13_gram745_run24.bind (run row17503Orientation.signs 1 0x8410)) = box17503_13_gram745_run32 := by decide +kernel

private theorem box17503_13_gram745_run : box17503_13_gram744_left.bind (run row17503Orientation.signs 33 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a491848254428184a0a9809580421050a8a08190814081a0419041218084a140818031) = box17503_13_gram745_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a491848254428184a0a9809580421050a8a08190814081a0419041218084a140818031 box17503_13_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a491848254428184a0a9809580421050a8a081 box17503_13_gram745_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a49184 box17503_13_gram745_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x84104098809490a29052928184a02180a940 box17503_13_gram745_run24_eq (box17503_13_gram745_run32_eq))))

def box17503_13_gram745 : Tree 11 := .close 33 0x84104098809490a29052928184a02180a940a28590529281408182a0a28592a491848254428184a0a9809580421050a8a08190814081a0419041218084a140818031
private theorem box17503_13_gram745_checked : box17503_13_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram744_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram745_run (by decide +kernel)

private def box17503_13_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram744_right.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_13_gram746_run0 : Option (Grid 11) := box17503_13_gram746_run0Rows.map Grid.ofRows
private theorem box17503_13_gram746_run0_eq : (box17503_13_gram744_right.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_13_gram746_run0 := by decide +kernel

private theorem box17503_13_gram746_run : box17503_13_gram744_right.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_13_gram746_run0 :=
  box17503_13_gram746_run0_eq

private def box17503_13_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram746_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram746_left : Option (Grid 11) := box17503_13_gram746_leftRows.map Grid.ofRows
private theorem box17503_13_gram746_left_eq : splitChild? row17503Orientation.signs box17503_13_gram746_run0 0 0 1 10 (138346814106349) false = box17503_13_gram746_left := by decide +kernel

private def box17503_13_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram746_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram746_right : Option (Grid 11) := box17503_13_gram746_rightRows.map Grid.ofRows
private theorem box17503_13_gram746_right_eq : splitChild? row17503Orientation.signs box17503_13_gram746_run0 0 0 1 10 (138346814106349) true = box17503_13_gram746_right := by decide +kernel

private def box17503_13_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram746_left.bind (run row17503Orientation.signs 8 0x9081904191845183408184a053a8a381a081))).map Grid.toRows)
private def box17503_13_gram747_run0 : Option (Grid 11) := box17503_13_gram747_run0Rows.map Grid.ofRows
private theorem box17503_13_gram747_run0_eq : (box17503_13_gram746_left.bind (run row17503Orientation.signs 8 0x9081904191845183408184a053a8a381a081)) = box17503_13_gram747_run0 := by decide +kernel

private def box17503_13_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram747_run0.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_13_gram747_run8 : Option (Grid 11) := box17503_13_gram747_run8Rows.map Grid.ofRows
private theorem box17503_13_gram747_run8_eq : (box17503_13_gram747_run0.bind (run row17503Orientation.signs 1 0x9081)) = box17503_13_gram747_run8 := by decide +kernel

private theorem box17503_13_gram747_run : box17503_13_gram746_left.bind (run row17503Orientation.signs 9 0x9081904191845183408184a053a8a381a081) = box17503_13_gram747_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9081904191845183408184a053a8a381a081 box17503_13_gram747_run0_eq (box17503_13_gram747_run8_eq)

private def box17503_13_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram747_run8 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram747_left : Option (Grid 11) := box17503_13_gram747_leftRows.map Grid.ofRows
private theorem box17503_13_gram747_left_eq : splitChild? row17503Orientation.signs box17503_13_gram747_run8 0 0 8 10 (-138346814106351) false = box17503_13_gram747_left := by decide +kernel

private def box17503_13_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram747_run8 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram747_right : Option (Grid 11) := box17503_13_gram747_rightRows.map Grid.ofRows
private theorem box17503_13_gram747_right_eq : splitChild? row17503Orientation.signs box17503_13_gram747_run8 0 0 8 10 (-138346814106351) true = box17503_13_gram747_right := by decide +kernel

private def box17503_13_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram747_left.bind (run row17503Orientation.signs 8 0x84104098809490a284a092a0a980a285a082905292a1a28182a0a9802180a2858254428184a042a09580218050a882a5a285))).map Grid.toRows)
private def box17503_13_gram748_run0 : Option (Grid 11) := box17503_13_gram748_run0Rows.map Grid.ofRows
private theorem box17503_13_gram748_run0_eq : (box17503_13_gram747_left.bind (run row17503Orientation.signs 8 0x84104098809490a284a092a0a980a285a082905292a1a28182a0a9802180a2858254428184a042a09580218050a882a5a285)) = box17503_13_gram748_run0 := by decide +kernel

private def box17503_13_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram748_run0.bind (run row17503Orientation.signs 8 0x84104098809490a284a092a0a980a285a082905292a1a28182a0a9802180a2858254))).map Grid.toRows)
private def box17503_13_gram748_run8 : Option (Grid 11) := box17503_13_gram748_run8Rows.map Grid.ofRows
private theorem box17503_13_gram748_run8_eq : (box17503_13_gram748_run0.bind (run row17503Orientation.signs 8 0x84104098809490a284a092a0a980a285a082905292a1a28182a0a9802180a2858254)) = box17503_13_gram748_run8 := by decide +kernel

private def box17503_13_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram748_run8.bind (run row17503Orientation.signs 8 0x84104098809490a284a092a0a980a285a082))).map Grid.toRows)
private def box17503_13_gram748_run16 : Option (Grid 11) := box17503_13_gram748_run16Rows.map Grid.ofRows
private theorem box17503_13_gram748_run16_eq : (box17503_13_gram748_run8.bind (run row17503Orientation.signs 8 0x84104098809490a284a092a0a980a285a082)) = box17503_13_gram748_run16 := by decide +kernel

private def box17503_13_gram748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram748_run16.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_13_gram748_run24 : Option (Grid 11) := box17503_13_gram748_run24Rows.map Grid.ofRows
private theorem box17503_13_gram748_run24_eq : (box17503_13_gram748_run16.bind (run row17503Orientation.signs 1 0x8410)) = box17503_13_gram748_run24 := by decide +kernel

private theorem box17503_13_gram748_run : box17503_13_gram747_left.bind (run row17503Orientation.signs 25 0x84104098809490a284a092a0a980a285a082905292a1a28182a0a9802180a2858254428184a042a09580218050a882a5a285) = box17503_13_gram748_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x84104098809490a284a092a0a980a285a082905292a1a28182a0a9802180a2858254428184a042a09580218050a882a5a285 box17503_13_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x84104098809490a284a092a0a980a285a082905292a1a28182a0a9802180a2858254 box17503_13_gram748_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x84104098809490a284a092a0a980a285a082 box17503_13_gram748_run16_eq (box17503_13_gram748_run24_eq)))

def box17503_13_gram748 : Tree 11 := .close 25 0x84104098809490a284a092a0a980a285a082905292a1a28182a0a9802180a2858254428184a042a09580218050a882a5a285
private theorem box17503_13_gram748_checked : box17503_13_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram747_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram748_run (by decide +kernel)

private def box17503_13_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram747_right.bind (run row17503Orientation.signs 6 0x84a0408184a0a98051a8a081))).map Grid.toRows)
private def box17503_13_gram749_run0 : Option (Grid 11) := box17503_13_gram749_run0Rows.map Grid.ofRows
private theorem box17503_13_gram749_run0_eq : (box17503_13_gram747_right.bind (run row17503Orientation.signs 6 0x84a0408184a0a98051a8a081)) = box17503_13_gram749_run0 := by decide +kernel

private theorem box17503_13_gram749_run : box17503_13_gram747_right.bind (run row17503Orientation.signs 6 0x84a0408184a0a98051a8a081) = box17503_13_gram749_run0 :=
  box17503_13_gram749_run0_eq

private def box17503_13_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram749_run0 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram749_left : Option (Grid 11) := box17503_13_gram749_leftRows.map Grid.ofRows
private theorem box17503_13_gram749_left_eq : splitChild? row17503Orientation.signs box17503_13_gram749_run0 0 0 1 8 (92036397290824) false = box17503_13_gram749_left := by decide +kernel

private def box17503_13_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram749_run0 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram749_right : Option (Grid 11) := box17503_13_gram749_rightRows.map Grid.ofRows
private theorem box17503_13_gram749_right_eq : splitChild? row17503Orientation.signs box17503_13_gram749_run0 0 0 1 8 (92036397290824) true = box17503_13_gram749_right := by decide +kernel

private def box17503_13_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram749_left.bind (run row17503Orientation.signs 8 0x90529281908182a09580a280218021a850a8a2859184908450a292a182a1a0814081a25180312180))).map Grid.toRows)
private def box17503_13_gram750_run0 : Option (Grid 11) := box17503_13_gram750_run0Rows.map Grid.ofRows
private theorem box17503_13_gram750_run0_eq : (box17503_13_gram749_left.bind (run row17503Orientation.signs 8 0x90529281908182a09580a280218021a850a8a2859184908450a292a182a1a0814081a25180312180)) = box17503_13_gram750_run0 := by decide +kernel

private def box17503_13_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram750_run0.bind (run row17503Orientation.signs 8 0x90529281908182a09580a280218021a850a8a28591849084))).map Grid.toRows)
private def box17503_13_gram750_run8 : Option (Grid 11) := box17503_13_gram750_run8Rows.map Grid.ofRows
private theorem box17503_13_gram750_run8_eq : (box17503_13_gram750_run0.bind (run row17503Orientation.signs 8 0x90529281908182a09580a280218021a850a8a28591849084)) = box17503_13_gram750_run8 := by decide +kernel

private def box17503_13_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram750_run8.bind (run row17503Orientation.signs 4 0x90529281908182a0))).map Grid.toRows)
private def box17503_13_gram750_run16 : Option (Grid 11) := box17503_13_gram750_run16Rows.map Grid.ofRows
private theorem box17503_13_gram750_run16_eq : (box17503_13_gram750_run8.bind (run row17503Orientation.signs 4 0x90529281908182a0)) = box17503_13_gram750_run16 := by decide +kernel

private theorem box17503_13_gram750_run : box17503_13_gram749_left.bind (run row17503Orientation.signs 20 0x90529281908182a09580a280218021a850a8a2859184908450a292a182a1a0814081a25180312180) = box17503_13_gram750_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90529281908182a09580a280218021a850a8a2859184908450a292a182a1a0814081a25180312180 box17503_13_gram750_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90529281908182a09580a280218021a850a8a28591849084 box17503_13_gram750_run8_eq (box17503_13_gram750_run16_eq))

def box17503_13_gram750 : Tree 11 := .close 20 0x90529281908182a09580a280218021a850a8a2859184908450a292a182a1a0814081a25180312180
private theorem box17503_13_gram750_checked : box17503_13_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram749_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram750_run (by decide +kernel)

private def box17503_13_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram749_right.bind (run row17503Orientation.signs 8 0x8120821021a9a285918492a182a1a281a25184a082a0a9802180215051a850a89084a08140818031))).map Grid.toRows)
private def box17503_13_gram751_run0 : Option (Grid 11) := box17503_13_gram751_run0Rows.map Grid.ofRows
private theorem box17503_13_gram751_run0_eq : (box17503_13_gram749_right.bind (run row17503Orientation.signs 8 0x8120821021a9a285918492a182a1a281a25184a082a0a9802180215051a850a89084a08140818031)) = box17503_13_gram751_run0 := by decide +kernel

private def box17503_13_gram751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram751_run0.bind (run row17503Orientation.signs 8 0x8120821021a9a285918492a182a1a281a25184a082a0a980))).map Grid.toRows)
private def box17503_13_gram751_run8 : Option (Grid 11) := box17503_13_gram751_run8Rows.map Grid.ofRows
private theorem box17503_13_gram751_run8_eq : (box17503_13_gram751_run0.bind (run row17503Orientation.signs 8 0x8120821021a9a285918492a182a1a281a25184a082a0a980)) = box17503_13_gram751_run8 := by decide +kernel

private def box17503_13_gram751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram751_run8.bind (run row17503Orientation.signs 4 0x8120821021a9a285))).map Grid.toRows)
private def box17503_13_gram751_run16 : Option (Grid 11) := box17503_13_gram751_run16Rows.map Grid.ofRows
private theorem box17503_13_gram751_run16_eq : (box17503_13_gram751_run8.bind (run row17503Orientation.signs 4 0x8120821021a9a285)) = box17503_13_gram751_run16 := by decide +kernel

private theorem box17503_13_gram751_run : box17503_13_gram749_right.bind (run row17503Orientation.signs 20 0x8120821021a9a285918492a182a1a281a25184a082a0a9802180215051a850a89084a08140818031) = box17503_13_gram751_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8120821021a9a285918492a182a1a281a25184a082a0a9802180215051a850a89084a08140818031 box17503_13_gram751_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8120821021a9a285918492a182a1a281a25184a082a0a980 box17503_13_gram751_run8_eq (box17503_13_gram751_run16_eq))

def box17503_13_gram751 : Tree 11 := .close 20 0x8120821021a9a285918492a182a1a281a25184a082a0a9802180215051a850a89084a08140818031
private theorem box17503_13_gram751_checked : box17503_13_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram749_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram751_run (by decide +kernel)

def box17503_13_gram749 : Tree 11 := .split 6 0x84a0408184a0a98051a8a081 1 8 (92036397290824) box17503_13_gram750 box17503_13_gram751
private theorem box17503_13_gram749_checked : box17503_13_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram747_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram749_run box17503_13_gram749_left_eq box17503_13_gram749_right_eq box17503_13_gram750_checked box17503_13_gram751_checked

def box17503_13_gram747 : Tree 11 := .split 9 0x9081904191845183408184a053a8a381a081 8 10 (-138346814106351) box17503_13_gram748 box17503_13_gram749
private theorem box17503_13_gram747_checked : box17503_13_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram746_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram747_run box17503_13_gram747_left_eq box17503_13_gram747_right_eq box17503_13_gram748_checked box17503_13_gram749_checked

private def box17503_13_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram746_right.bind (run row17503Orientation.signs 4 0x9081904191a451a4))).map Grid.toRows)
private def box17503_13_gram752_run0 : Option (Grid 11) := box17503_13_gram752_run0Rows.map Grid.ofRows
private theorem box17503_13_gram752_run0_eq : (box17503_13_gram746_right.bind (run row17503Orientation.signs 4 0x9081904191a451a4)) = box17503_13_gram752_run0 := by decide +kernel

private theorem box17503_13_gram752_run : box17503_13_gram746_right.bind (run row17503Orientation.signs 4 0x9081904191a451a4) = box17503_13_gram752_run0 :=
  box17503_13_gram752_run0_eq

private def box17503_13_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram752_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram752_left : Option (Grid 11) := box17503_13_gram752_leftRows.map Grid.ofRows
private theorem box17503_13_gram752_left_eq : splitChild? row17503Orientation.signs box17503_13_gram752_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram752_left := by decide +kernel

private def box17503_13_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram752_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram752_right : Option (Grid 11) := box17503_13_gram752_rightRows.map Grid.ofRows
private theorem box17503_13_gram752_right_eq : splitChild? row17503Orientation.signs box17503_13_gram752_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram752_right := by decide +kernel

private def box17503_13_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram752_left.bind (run row17503Orientation.signs 8 0xa421218082404296a2856480869292a182a02180a285605282a0a98091a850a882a5a28584a1a081))).map Grid.toRows)
private def box17503_13_gram753_run0 : Option (Grid 11) := box17503_13_gram753_run0Rows.map Grid.ofRows
private theorem box17503_13_gram753_run0_eq : (box17503_13_gram752_left.bind (run row17503Orientation.signs 8 0xa421218082404296a2856480869292a182a02180a285605282a0a98091a850a882a5a28584a1a081)) = box17503_13_gram753_run0 := by decide +kernel

private def box17503_13_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram753_run0.bind (run row17503Orientation.signs 8 0xa421218082404296a2856480869292a182a02180a2856052))).map Grid.toRows)
private def box17503_13_gram753_run8 : Option (Grid 11) := box17503_13_gram753_run8Rows.map Grid.ofRows
private theorem box17503_13_gram753_run8_eq : (box17503_13_gram753_run0.bind (run row17503Orientation.signs 8 0xa421218082404296a2856480869292a182a02180a2856052)) = box17503_13_gram753_run8 := by decide +kernel

private def box17503_13_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram753_run8.bind (run row17503Orientation.signs 4 0xa421218082404296))).map Grid.toRows)
private def box17503_13_gram753_run16 : Option (Grid 11) := box17503_13_gram753_run16Rows.map Grid.ofRows
private theorem box17503_13_gram753_run16_eq : (box17503_13_gram753_run8.bind (run row17503Orientation.signs 4 0xa421218082404296)) = box17503_13_gram753_run16 := by decide +kernel

private theorem box17503_13_gram753_run : box17503_13_gram752_left.bind (run row17503Orientation.signs 20 0xa421218082404296a2856480869292a182a02180a285605282a0a98091a850a882a5a28584a1a081) = box17503_13_gram753_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa421218082404296a2856480869292a182a02180a285605282a0a98091a850a882a5a28584a1a081 box17503_13_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa421218082404296a2856480869292a182a02180a2856052 box17503_13_gram753_run8_eq (box17503_13_gram753_run16_eq))

def box17503_13_gram753 : Tree 11 := .close 20 0xa421218082404296a2856480869292a182a02180a285605282a0a98091a850a882a5a28584a1a081
private theorem box17503_13_gram753_checked : box17503_13_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram752_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram753_run (by decide +kernel)

private def box17503_13_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram752_right.bind (run row17503Orientation.signs 7 0x84a054a1408184a0a98051a8a081))).map Grid.toRows)
private def box17503_13_gram754_run0 : Option (Grid 11) := box17503_13_gram754_run0Rows.map Grid.ofRows
private theorem box17503_13_gram754_run0_eq : (box17503_13_gram752_right.bind (run row17503Orientation.signs 7 0x84a054a1408184a0a98051a8a081)) = box17503_13_gram754_run0 := by decide +kernel

private theorem box17503_13_gram754_run : box17503_13_gram752_right.bind (run row17503Orientation.signs 7 0x84a054a1408184a0a98051a8a081) = box17503_13_gram754_run0 :=
  box17503_13_gram754_run0_eq

private def box17503_13_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram754_run0 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram754_left : Option (Grid 11) := box17503_13_gram754_leftRows.map Grid.ofRows
private theorem box17503_13_gram754_left_eq : splitChild? row17503Orientation.signs box17503_13_gram754_run0 0 0 1 8 (92036397290824) false = box17503_13_gram754_left := by decide +kernel

private def box17503_13_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram754_run0 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram754_right : Option (Grid 11) := box17503_13_gram754_rightRows.map Grid.ofRows
private theorem box17503_13_gram754_right_eq : splitChild? row17503Orientation.signs box17503_13_gram754_run0 0 0 1 8 (92036397290824) true = box17503_13_gram754_right := by decide +kernel

private def box17503_13_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram754_left.bind (run row17503Orientation.signs 8 0x821021989184928184a082a02180a2859184825484a192a14281a0814081425180312180))).map Grid.toRows)
private def box17503_13_gram755_run0 : Option (Grid 11) := box17503_13_gram755_run0Rows.map Grid.ofRows
private theorem box17503_13_gram755_run0_eq : (box17503_13_gram754_left.bind (run row17503Orientation.signs 8 0x821021989184928184a082a02180a2859184825484a192a14281a0814081425180312180)) = box17503_13_gram755_run0 := by decide +kernel

private def box17503_13_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram755_run0.bind (run row17503Orientation.signs 8 0x821021989184928184a082a02180a28591848254))).map Grid.toRows)
private def box17503_13_gram755_run8 : Option (Grid 11) := box17503_13_gram755_run8Rows.map Grid.ofRows
private theorem box17503_13_gram755_run8_eq : (box17503_13_gram755_run0.bind (run row17503Orientation.signs 8 0x821021989184928184a082a02180a28591848254)) = box17503_13_gram755_run8 := by decide +kernel

private def box17503_13_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram755_run8.bind (run row17503Orientation.signs 2 0x82102198))).map Grid.toRows)
private def box17503_13_gram755_run16 : Option (Grid 11) := box17503_13_gram755_run16Rows.map Grid.ofRows
private theorem box17503_13_gram755_run16_eq : (box17503_13_gram755_run8.bind (run row17503Orientation.signs 2 0x82102198)) = box17503_13_gram755_run16 := by decide +kernel

private theorem box17503_13_gram755_run : box17503_13_gram754_left.bind (run row17503Orientation.signs 18 0x821021989184928184a082a02180a2859184825484a192a14281a0814081425180312180) = box17503_13_gram755_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x821021989184928184a082a02180a2859184825484a192a14281a0814081425180312180 box17503_13_gram755_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x821021989184928184a082a02180a28591848254 box17503_13_gram755_run8_eq (box17503_13_gram755_run16_eq))

def box17503_13_gram755 : Tree 11 := .close 18 0x821021989184928184a082a02180a2859184825484a192a14281a0814081425180312180
private theorem box17503_13_gram755_checked : box17503_13_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram754_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram755_run (by decide +kernel)

private def box17503_13_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram754_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a0a98095802180215050a8a08140818031))).map Grid.toRows)
private def box17503_13_gram756_run0 : Option (Grid 11) := box17503_13_gram756_run0Rows.map Grid.ofRows
private theorem box17503_13_gram756_run0_eq : (box17503_13_gram754_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a0a98095802180215050a8a08140818031)) = box17503_13_gram756_run0 := by decide +kernel

private def box17503_13_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram756_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a28582a0))).map Grid.toRows)
private def box17503_13_gram756_run8 : Option (Grid 11) := box17503_13_gram756_run8Rows.map Grid.ofRows
private theorem box17503_13_gram756_run8_eq : (box17503_13_gram756_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a28582a0)) = box17503_13_gram756_run8 := by decide +kernel

private theorem box17503_13_gram756_run : box17503_13_gram754_right.bind (run row17503Orientation.signs 14 0x809490a2905292a1a28582a0a98095802180215050a8a08140818031) = box17503_13_gram756_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a28582a0a98095802180215050a8a08140818031 box17503_13_gram756_run0_eq (box17503_13_gram756_run8_eq)

def box17503_13_gram756 : Tree 11 := .close 14 0x809490a2905292a1a28582a0a98095802180215050a8a08140818031
private theorem box17503_13_gram756_checked : box17503_13_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram754_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram756_run (by decide +kernel)

def box17503_13_gram754 : Tree 11 := .split 7 0x84a054a1408184a0a98051a8a081 1 8 (92036397290824) box17503_13_gram755 box17503_13_gram756
private theorem box17503_13_gram754_checked : box17503_13_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram752_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram754_run box17503_13_gram754_left_eq box17503_13_gram754_right_eq box17503_13_gram755_checked box17503_13_gram756_checked

def box17503_13_gram752 : Tree 11 := .split 4 0x9081904191a451a4 8 10 (-138346814106351) box17503_13_gram753 box17503_13_gram754
private theorem box17503_13_gram752_checked : box17503_13_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram746_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram752_run box17503_13_gram752_left_eq box17503_13_gram752_right_eq box17503_13_gram753_checked box17503_13_gram754_checked

def box17503_13_gram746 : Tree 11 := .split 3 0xa04140818031 1 10 (138346814106349) box17503_13_gram747 box17503_13_gram752
private theorem box17503_13_gram746_checked : box17503_13_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram744_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram746_run box17503_13_gram746_left_eq box17503_13_gram746_right_eq box17503_13_gram747_checked box17503_13_gram752_checked

def box17503_13_gram744 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (80014236450439) box17503_13_gram745 box17503_13_gram746
private theorem box17503_13_gram744_checked : box17503_13_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram743_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram744_run box17503_13_gram744_left_eq box17503_13_gram744_right_eq box17503_13_gram745_checked box17503_13_gram746_checked

private def box17503_13_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram743_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_13_gram757_run0 : Option (Grid 11) := box17503_13_gram757_run0Rows.map Grid.ofRows
private theorem box17503_13_gram757_run0_eq : (box17503_13_gram743_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_13_gram757_run0 := by decide +kernel

private theorem box17503_13_gram757_run : box17503_13_gram743_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_13_gram757_run0 :=
  box17503_13_gram757_run0_eq

private def box17503_13_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram757_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram757_left : Option (Grid 11) := box17503_13_gram757_leftRows.map Grid.ofRows
private theorem box17503_13_gram757_left_eq : splitChild? row17503Orientation.signs box17503_13_gram757_run0 0 0 1 8 (80014236450439) false = box17503_13_gram757_left := by decide +kernel

private def box17503_13_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram757_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram757_right : Option (Grid 11) := box17503_13_gram757_rightRows.map Grid.ofRows
private theorem box17503_13_gram757_right_eq : splitChild? row17503Orientation.signs box17503_13_gram757_run0 0 0 1 8 (80014236450439) true = box17503_13_gram757_right := by decide +kernel

private def box17503_13_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram757_left.bind (run row17503Orientation.signs 8 0x809490a2905292a0a285928582a0a9809580a285824042109084408184a042a04081904184a050a8a0818031))).map Grid.toRows)
private def box17503_13_gram758_run0 : Option (Grid 11) := box17503_13_gram758_run0Rows.map Grid.ofRows
private theorem box17503_13_gram758_run0_eq : (box17503_13_gram757_left.bind (run row17503Orientation.signs 8 0x809490a2905292a0a285928582a0a9809580a285824042109084408184a042a04081904184a050a8a0818031)) = box17503_13_gram758_run0 := by decide +kernel

private def box17503_13_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram758_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a0a285928582a0a9809580a2858240421090844081))).map Grid.toRows)
private def box17503_13_gram758_run8 : Option (Grid 11) := box17503_13_gram758_run8Rows.map Grid.ofRows
private theorem box17503_13_gram758_run8_eq : (box17503_13_gram758_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a0a285928582a0a9809580a2858240421090844081)) = box17503_13_gram758_run8 := by decide +kernel

private def box17503_13_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram758_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a0a2859285))).map Grid.toRows)
private def box17503_13_gram758_run16 : Option (Grid 11) := box17503_13_gram758_run16Rows.map Grid.ofRows
private theorem box17503_13_gram758_run16_eq : (box17503_13_gram758_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a0a2859285)) = box17503_13_gram758_run16 := by decide +kernel

private theorem box17503_13_gram758_run : box17503_13_gram757_left.bind (run row17503Orientation.signs 22 0x809490a2905292a0a285928582a0a9809580a285824042109084408184a042a04081904184a050a8a0818031) = box17503_13_gram758_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a0a285928582a0a9809580a285824042109084408184a042a04081904184a050a8a0818031 box17503_13_gram758_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a0a285928582a0a9809580a2858240421090844081 box17503_13_gram758_run8_eq (box17503_13_gram758_run16_eq))

def box17503_13_gram758 : Tree 11 := .close 22 0x809490a2905292a0a285928582a0a9809580a285824042109084408184a042a04081904184a050a8a0818031
private theorem box17503_13_gram758_checked : box17503_13_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram757_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram758_run (by decide +kernel)

private def box17503_13_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram757_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031))).map Grid.toRows)
private def box17503_13_gram759_run0 : Option (Grid 11) := box17503_13_gram759_run0Rows.map Grid.ofRows
private theorem box17503_13_gram759_run0_eq : (box17503_13_gram757_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031)) = box17503_13_gram759_run0 := by decide +kernel

private theorem box17503_13_gram759_run : box17503_13_gram757_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031) = box17503_13_gram759_run0 :=
  box17503_13_gram759_run0_eq

private def box17503_13_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram759_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram759_left : Option (Grid 11) := box17503_13_gram759_leftRows.map Grid.ofRows
private theorem box17503_13_gram759_left_eq : splitChild? row17503Orientation.signs box17503_13_gram759_run0 0 0 1 10 (138346814106349) false = box17503_13_gram759_left := by decide +kernel

private def box17503_13_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram759_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram759_right : Option (Grid 11) := box17503_13_gram759_rightRows.map Grid.ofRows
private theorem box17503_13_gram759_right_eq : splitChild? row17503Orientation.signs box17503_13_gram759_run0 0 0 1 10 (138346814106349) true = box17503_13_gram759_right := by decide +kernel

private def box17503_13_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram759_left.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a081))).map Grid.toRows)
private def box17503_13_gram760_run0 : Option (Grid 11) := box17503_13_gram760_run0Rows.map Grid.ofRows
private theorem box17503_13_gram760_run0_eq : (box17503_13_gram759_left.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a081)) = box17503_13_gram760_run0 := by decide +kernel

private theorem box17503_13_gram760_run : box17503_13_gram759_left.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a081) = box17503_13_gram760_run0 :=
  box17503_13_gram760_run0_eq

private def box17503_13_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram760_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram760_left : Option (Grid 11) := box17503_13_gram760_leftRows.map Grid.ofRows
private theorem box17503_13_gram760_left_eq : splitChild? row17503Orientation.signs box17503_13_gram760_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram760_left := by decide +kernel

private def box17503_13_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram760_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram760_right : Option (Grid 11) := box17503_13_gram760_rightRows.map Grid.ofRows
private theorem box17503_13_gram760_right_eq : splitChild? row17503Orientation.signs box17503_13_gram760_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram760_right := by decide +kernel

private def box17503_13_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram760_left.bind (run row17503Orientation.signs 7 0x918484a04081a25151a8519882a5))).map Grid.toRows)
private def box17503_13_gram761_run0 : Option (Grid 11) := box17503_13_gram761_run0Rows.map Grid.ofRows
private theorem box17503_13_gram761_run0_eq : (box17503_13_gram760_left.bind (run row17503Orientation.signs 7 0x918484a04081a25151a8519882a5)) = box17503_13_gram761_run0 := by decide +kernel

private theorem box17503_13_gram761_run : box17503_13_gram760_left.bind (run row17503Orientation.signs 7 0x918484a04081a25151a8519882a5) = box17503_13_gram761_run0 :=
  box17503_13_gram761_run0_eq

private def box17503_13_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram761_run0 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram761_left : Option (Grid 11) := box17503_13_gram761_leftRows.map Grid.ofRows
private theorem box17503_13_gram761_left_eq : splitChild? row17503Orientation.signs box17503_13_gram761_run0 0 0 1 8 (92036397290824) false = box17503_13_gram761_left := by decide +kernel

private def box17503_13_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram761_run0 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram761_right : Option (Grid 11) := box17503_13_gram761_rightRows.map Grid.ofRows
private theorem box17503_13_gram761_right_eq : splitChild? row17503Orientation.signs box17503_13_gram761_run0 0 0 1 8 (92036397290824) true = box17503_13_gram761_right := by decide +kernel

private def box17503_13_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram761_left.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a25182a02180a250215050a8918450a2a0818031))).map Grid.toRows)
private def box17503_13_gram762_run0 : Option (Grid 11) := box17503_13_gram762_run0Rows.map Grid.ofRows
private theorem box17503_13_gram762_run0_eq : (box17503_13_gram761_left.bind (run row17503Orientation.signs 8 0x905292a1a981a2819081a25182a02180a250215050a8918450a2a0818031)) = box17503_13_gram762_run0 := by decide +kernel

private def box17503_13_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram762_run0.bind (run row17503Orientation.signs 7 0x905292a1a981a2819081a25182a0))).map Grid.toRows)
private def box17503_13_gram762_run8 : Option (Grid 11) := box17503_13_gram762_run8Rows.map Grid.ofRows
private theorem box17503_13_gram762_run8_eq : (box17503_13_gram762_run0.bind (run row17503Orientation.signs 7 0x905292a1a981a2819081a25182a0)) = box17503_13_gram762_run8 := by decide +kernel

private theorem box17503_13_gram762_run : box17503_13_gram761_left.bind (run row17503Orientation.signs 15 0x905292a1a981a2819081a25182a02180a250215050a8918450a2a0818031) = box17503_13_gram762_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292a1a981a2819081a25182a02180a250215050a8918450a2a0818031 box17503_13_gram762_run0_eq (box17503_13_gram762_run8_eq)

def box17503_13_gram762 : Tree 11 := .close 15 0x905292a1a981a2819081a25182a02180a250215050a8918450a2a0818031
private theorem box17503_13_gram762_checked : box17503_13_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram761_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram762_run (by decide +kernel)

private def box17503_13_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram761_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9a285918484a082a0a981a08140818031))).map Grid.toRows)
private def box17503_13_gram763_run0 : Option (Grid 11) := box17503_13_gram763_run0Rows.map Grid.ofRows
private theorem box17503_13_gram763_run0_eq : (box17503_13_gram761_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9a285918484a082a0a981a08140818031)) = box17503_13_gram763_run0 := by decide +kernel

private def box17503_13_gram763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram763_run0.bind (run row17503Orientation.signs 6 0xa921218021308210321021a9))).map Grid.toRows)
private def box17503_13_gram763_run8 : Option (Grid 11) := box17503_13_gram763_run8Rows.map Grid.ofRows
private theorem box17503_13_gram763_run8_eq : (box17503_13_gram763_run0.bind (run row17503Orientation.signs 6 0xa921218021308210321021a9)) = box17503_13_gram763_run8 := by decide +kernel

private theorem box17503_13_gram763_run : box17503_13_gram761_right.bind (run row17503Orientation.signs 14 0xa921218021308210321021a9a285918484a082a0a981a08140818031) = box17503_13_gram763_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa921218021308210321021a9a285918484a082a0a981a08140818031 box17503_13_gram763_run0_eq (box17503_13_gram763_run8_eq)

def box17503_13_gram763 : Tree 11 := .close 14 0xa921218021308210321021a9a285918484a082a0a981a08140818031
private theorem box17503_13_gram763_checked : box17503_13_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram761_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram763_run (by decide +kernel)

def box17503_13_gram761 : Tree 11 := .split 7 0x918484a04081a25151a8519882a5 1 8 (92036397290824) box17503_13_gram762 box17503_13_gram763
private theorem box17503_13_gram761_checked : box17503_13_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram760_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram761_run box17503_13_gram761_left_eq box17503_13_gram761_right_eq box17503_13_gram762_checked box17503_13_gram763_checked

private def box17503_13_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram760_right.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908450a282a09580a25184a051a850a85198a081408184a0))).map Grid.toRows)
private def box17503_13_gram764_run0 : Option (Grid 11) := box17503_13_gram764_run0Rows.map Grid.ofRows
private theorem box17503_13_gram764_run0_eq : (box17503_13_gram760_right.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908450a282a09580a25184a051a850a85198a081408184a0)) = box17503_13_gram764_run0 := by decide +kernel

private def box17503_13_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram764_run0.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908450a282a09580))).map Grid.toRows)
private def box17503_13_gram764_run8 : Option (Grid 11) := box17503_13_gram764_run8Rows.map Grid.ofRows
private theorem box17503_13_gram764_run8_eq : (box17503_13_gram764_run0.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908450a282a09580)) = box17503_13_gram764_run8 := by decide +kernel

private def box17503_13_gram764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram764_run8.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_13_gram764_run16 : Option (Grid 11) := box17503_13_gram764_run16Rows.map Grid.ofRows
private theorem box17503_13_gram764_run16_eq : (box17503_13_gram764_run8.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_13_gram764_run16 := by decide +kernel

private theorem box17503_13_gram764_run : box17503_13_gram760_right.bind (run row17503Orientation.signs 18 0x905292a1a98121a0a2859184908450a282a09580a25184a051a850a85198a081408184a0) = box17503_13_gram764_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a1a98121a0a2859184908450a282a09580a25184a051a850a85198a081408184a0 box17503_13_gram764_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a98121a0a2859184908450a282a09580 box17503_13_gram764_run8_eq (box17503_13_gram764_run16_eq))

def box17503_13_gram764 : Tree 11 := .close 18 0x905292a1a98121a0a2859184908450a282a09580a25184a051a850a85198a081408184a0
private theorem box17503_13_gram764_checked : box17503_13_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram760_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram764_run (by decide +kernel)

def box17503_13_gram760 : Tree 11 := .split 7 0x9580908484a0408184a050a8a081 8 10 (-113591201807177) box17503_13_gram761 box17503_13_gram764
private theorem box17503_13_gram760_checked : box17503_13_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram759_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram760_run box17503_13_gram760_left_eq box17503_13_gram760_right_eq box17503_13_gram761_checked box17503_13_gram764_checked

private def box17503_13_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram759_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_13_gram765_run0 : Option (Grid 11) := box17503_13_gram765_run0Rows.map Grid.ofRows
private theorem box17503_13_gram765_run0_eq : (box17503_13_gram759_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_13_gram765_run0 := by decide +kernel

private theorem box17503_13_gram765_run : box17503_13_gram759_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_13_gram765_run0 :=
  box17503_13_gram765_run0_eq

private def box17503_13_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram765_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram765_left : Option (Grid 11) := box17503_13_gram765_leftRows.map Grid.ofRows
private theorem box17503_13_gram765_left_eq : splitChild? row17503Orientation.signs box17503_13_gram765_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram765_left := by decide +kernel

private def box17503_13_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram765_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram765_right : Option (Grid 11) := box17503_13_gram765_rightRows.map Grid.ofRows
private theorem box17503_13_gram765_right_eq : splitChild? row17503Orientation.signs box17503_13_gram765_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram765_right := by decide +kernel

private def box17503_13_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram765_left.bind (run row17503Orientation.signs 6 0x84a04081a25184a051a882a5))).map Grid.toRows)
private def box17503_13_gram766_run0 : Option (Grid 11) := box17503_13_gram766_run0Rows.map Grid.ofRows
private theorem box17503_13_gram766_run0_eq : (box17503_13_gram765_left.bind (run row17503Orientation.signs 6 0x84a04081a25184a051a882a5)) = box17503_13_gram766_run0 := by decide +kernel

private theorem box17503_13_gram766_run : box17503_13_gram765_left.bind (run row17503Orientation.signs 6 0x84a04081a25184a051a882a5) = box17503_13_gram766_run0 :=
  box17503_13_gram766_run0_eq

private def box17503_13_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram766_run0 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram766_left : Option (Grid 11) := box17503_13_gram766_leftRows.map Grid.ofRows
private theorem box17503_13_gram766_left_eq : splitChild? row17503Orientation.signs box17503_13_gram766_run0 0 0 1 8 (92036397290824) false = box17503_13_gram766_left := by decide +kernel

private def box17503_13_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram766_run0 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram766_right : Option (Grid 11) := box17503_13_gram766_rightRows.map Grid.ofRows
private theorem box17503_13_gram766_right_eq : splitChild? row17503Orientation.signs box17503_13_gram766_run0 0 0 1 8 (92036397290824) true = box17503_13_gram766_right := by decide +kernel

private def box17503_13_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram766_left.bind (run row17503Orientation.signs 8 0x932121808210321021a9a2859384918482a14381a25184a0a9802180215051a850a89084a08140818031))).map Grid.toRows)
private def box17503_13_gram767_run0 : Option (Grid 11) := box17503_13_gram767_run0Rows.map Grid.ofRows
private theorem box17503_13_gram767_run0_eq : (box17503_13_gram766_left.bind (run row17503Orientation.signs 8 0x932121808210321021a9a2859384918482a14381a25184a0a9802180215051a850a89084a08140818031)) = box17503_13_gram767_run0 := by decide +kernel

private def box17503_13_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram767_run0.bind (run row17503Orientation.signs 8 0x932121808210321021a9a2859384918482a14381a25184a0a980))).map Grid.toRows)
private def box17503_13_gram767_run8 : Option (Grid 11) := box17503_13_gram767_run8Rows.map Grid.ofRows
private theorem box17503_13_gram767_run8_eq : (box17503_13_gram767_run0.bind (run row17503Orientation.signs 8 0x932121808210321021a9a2859384918482a14381a25184a0a980)) = box17503_13_gram767_run8 := by decide +kernel

private def box17503_13_gram767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram767_run8.bind (run row17503Orientation.signs 5 0x932121808210321021a9))).map Grid.toRows)
private def box17503_13_gram767_run16 : Option (Grid 11) := box17503_13_gram767_run16Rows.map Grid.ofRows
private theorem box17503_13_gram767_run16_eq : (box17503_13_gram767_run8.bind (run row17503Orientation.signs 5 0x932121808210321021a9)) = box17503_13_gram767_run16 := by decide +kernel

private theorem box17503_13_gram767_run : box17503_13_gram766_left.bind (run row17503Orientation.signs 21 0x932121808210321021a9a2859384918482a14381a25184a0a9802180215051a850a89084a08140818031) = box17503_13_gram767_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x932121808210321021a9a2859384918482a14381a25184a0a9802180215051a850a89084a08140818031 box17503_13_gram767_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x932121808210321021a9a2859384918482a14381a25184a0a980 box17503_13_gram767_run8_eq (box17503_13_gram767_run16_eq))

def box17503_13_gram767 : Tree 11 := .close 21 0x932121808210321021a9a2859384918482a14381a25184a0a9802180215051a850a89084a08140818031
private theorem box17503_13_gram767_checked : box17503_13_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram766_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram767_run (by decide +kernel)

private def box17503_13_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram766_right.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1908121802130321021a9a285918484a082a0a9809580215051a850a89084a08140818031))).map Grid.toRows)
private def box17503_13_gram768_run0 : Option (Grid 11) := box17503_13_gram768_run0Rows.map Grid.ofRows
private theorem box17503_13_gram768_run0_eq : (box17503_13_gram766_right.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1908121802130321021a9a285918484a082a0a9809580215051a850a89084a08140818031)) = box17503_13_gram768_run0 := by decide +kernel

private def box17503_13_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram768_run0.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1908121802130321021a9a285918484a082a0a980))).map Grid.toRows)
private def box17503_13_gram768_run8 : Option (Grid 11) := box17503_13_gram768_run8Rows.map Grid.ofRows
private theorem box17503_13_gram768_run8_eq : (box17503_13_gram768_run0.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1908121802130321021a9a285918484a082a0a980)) = box17503_13_gram768_run8 := by decide +kernel

private def box17503_13_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram768_run8.bind (run row17503Orientation.signs 7 0x50a2a0925092905292a190812180))).map Grid.toRows)
private def box17503_13_gram768_run16 : Option (Grid 11) := box17503_13_gram768_run16Rows.map Grid.ofRows
private theorem box17503_13_gram768_run16_eq : (box17503_13_gram768_run8.bind (run row17503Orientation.signs 7 0x50a2a0925092905292a190812180)) = box17503_13_gram768_run16 := by decide +kernel

private theorem box17503_13_gram768_run : box17503_13_gram766_right.bind (run row17503Orientation.signs 23 0x50a2a0925092905292a1908121802130321021a9a285918484a082a0a9809580215051a850a89084a08140818031) = box17503_13_gram768_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x50a2a0925092905292a1908121802130321021a9a285918484a082a0a9809580215051a850a89084a08140818031 box17503_13_gram768_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x50a2a0925092905292a1908121802130321021a9a285918484a082a0a980 box17503_13_gram768_run8_eq (box17503_13_gram768_run16_eq))

def box17503_13_gram768 : Tree 11 := .close 23 0x50a2a0925092905292a1908121802130321021a9a285918484a082a0a9809580215051a850a89084a08140818031
private theorem box17503_13_gram768_checked : box17503_13_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram766_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram768_run (by decide +kernel)

def box17503_13_gram766 : Tree 11 := .split 6 0x84a04081a25184a051a882a5 1 8 (92036397290824) box17503_13_gram767 box17503_13_gram768
private theorem box17503_13_gram766_checked : box17503_13_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram765_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram766_run box17503_13_gram766_left_eq box17503_13_gram766_right_eq box17503_13_gram767_checked box17503_13_gram768_checked

private def box17503_13_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram765_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a9809580a28591849084408184a082a04081a25151a850a8a08184a0))).map Grid.toRows)
private def box17503_13_gram769_run0 : Option (Grid 11) := box17503_13_gram769_run0Rows.map Grid.ofRows
private theorem box17503_13_gram769_run0_eq : (box17503_13_gram765_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a9809580a28591849084408184a082a04081a25151a850a8a08184a0)) = box17503_13_gram769_run0 := by decide +kernel

private def box17503_13_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram769_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a9809580a285918490844081))).map Grid.toRows)
private def box17503_13_gram769_run8 : Option (Grid 11) := box17503_13_gram769_run8Rows.map Grid.ofRows
private theorem box17503_13_gram769_run8_eq : (box17503_13_gram769_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a9809580a285918490844081)) = box17503_13_gram769_run8 := by decide +kernel

private def box17503_13_gram769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram769_run8.bind (run row17503Orientation.signs 4 0x4098809490a29052))).map Grid.toRows)
private def box17503_13_gram769_run16 : Option (Grid 11) := box17503_13_gram769_run16Rows.map Grid.ofRows
private theorem box17503_13_gram769_run16_eq : (box17503_13_gram769_run8.bind (run row17503Orientation.signs 4 0x4098809490a29052)) = box17503_13_gram769_run16 := by decide +kernel

private theorem box17503_13_gram769_run : box17503_13_gram765_right.bind (run row17503Orientation.signs 20 0x4098809490a2905292a121a0a9809580a28591849084408184a082a04081a25151a850a8a08184a0) = box17503_13_gram769_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4098809490a2905292a121a0a9809580a28591849084408184a082a04081a25151a850a8a08184a0 box17503_13_gram769_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490a2905292a121a0a9809580a285918490844081 box17503_13_gram769_run8_eq (box17503_13_gram769_run16_eq))

def box17503_13_gram769 : Tree 11 := .close 20 0x4098809490a2905292a121a0a9809580a28591849084408184a082a04081a25151a850a8a08184a0
private theorem box17503_13_gram769_checked : box17503_13_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram765_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram769_run (by decide +kernel)

def box17503_13_gram765 : Tree 11 := .split 2 0x51a4a041 8 10 (-113591201807177) box17503_13_gram766 box17503_13_gram769
private theorem box17503_13_gram765_checked : box17503_13_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram759_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram765_run box17503_13_gram765_left_eq box17503_13_gram765_right_eq box17503_13_gram766_checked box17503_13_gram769_checked

def box17503_13_gram759 : Tree 11 := .split 5 0xa081a041904140818031 1 10 (138346814106349) box17503_13_gram760 box17503_13_gram765
private theorem box17503_13_gram759_checked : box17503_13_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram757_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram759_run box17503_13_gram759_left_eq box17503_13_gram759_right_eq box17503_13_gram760_checked box17503_13_gram765_checked

def box17503_13_gram757 : Tree 11 := .split 3 0xa041408184a1 1 8 (80014236450439) box17503_13_gram758 box17503_13_gram759
private theorem box17503_13_gram757_checked : box17503_13_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram743_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram757_run box17503_13_gram757_left_eq box17503_13_gram757_right_eq box17503_13_gram758_checked box17503_13_gram759_checked

def box17503_13_gram743 : Tree 11 := .split 1 0x91a4 8 10 (-125969007956764) box17503_13_gram744 box17503_13_gram757
private theorem box17503_13_gram743_checked : box17503_13_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram723_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram743_run box17503_13_gram743_left_eq box17503_13_gram743_right_eq box17503_13_gram744_checked box17503_13_gram757_checked

def box17503_13_gram723 : Tree 11 := .split 1 0x8031 1 10 (125969007956762) box17503_13_gram724 box17503_13_gram743
theorem box17503_13_gram723_checked : box17503_13_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram715_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram723_run box17503_13_gram723_left_eq box17503_13_gram723_right_eq box17503_13_gram724_checked box17503_13_gram743_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
