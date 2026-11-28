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
private theorem box17503_14_gram1823_run : box17503_14_gram1822_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1822_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1822_left

private def box17503_14_gram1823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1822_left 0 0 8 10 (-28069434922940) false).map Grid.toRows)
private def box17503_14_gram1823_left : Option (Grid 11) := box17503_14_gram1823_leftRows.map Grid.ofRows
private theorem box17503_14_gram1823_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1822_left 0 0 8 10 (-28069434922940) false = box17503_14_gram1823_left := by decide +kernel

private def box17503_14_gram1823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1822_left 0 0 8 10 (-28069434922940) true).map Grid.toRows)
private def box17503_14_gram1823_right : Option (Grid 11) := box17503_14_gram1823_rightRows.map Grid.ofRows
private theorem box17503_14_gram1823_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1822_left 0 0 8 10 (-28069434922940) true = box17503_14_gram1823_right := by decide +kernel

private def box17503_14_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1823_left.bind (run row17503Orientation.signs 3 0x53a8a08384a1))).map Grid.toRows)
private def box17503_14_gram1824_run0 : Option (Grid 11) := box17503_14_gram1824_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1824_run0_eq : (box17503_14_gram1823_left.bind (run row17503Orientation.signs 3 0x53a8a08384a1)) = box17503_14_gram1824_run0 := by decide +kernel

private theorem box17503_14_gram1824_run : box17503_14_gram1823_left.bind (run row17503Orientation.signs 3 0x53a8a08384a1) = box17503_14_gram1824_run0 :=
  box17503_14_gram1824_run0_eq

private def box17503_14_gram1824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1824_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1824_left : Option (Grid 11) := box17503_14_gram1824_leftRows.map Grid.ofRows
private theorem box17503_14_gram1824_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1824_run0 0 0 1 8 (128795131357800) false = box17503_14_gram1824_left := by decide +kernel

private def box17503_14_gram1824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1824_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1824_right : Option (Grid 11) := box17503_14_gram1824_rightRows.map Grid.ofRows
private theorem box17503_14_gram1824_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1824_run0 0 0 1 8 (128795131357800) true = box17503_14_gram1824_right := by decide +kernel

private def box17503_14_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1824_left.bind (run row17503Orientation.signs 8 0x21303210213032102130321051a8904121a0518050a891a45183a981a081408187318031))).map Grid.toRows)
private def box17503_14_gram1825_run0 : Option (Grid 11) := box17503_14_gram1825_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1825_run0_eq : (box17503_14_gram1824_left.bind (run row17503Orientation.signs 8 0x21303210213032102130321051a8904121a0518050a891a45183a981a081408187318031)) = box17503_14_gram1825_run0 := by decide +kernel

private def box17503_14_gram1825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1825_run0.bind (run row17503Orientation.signs 8 0x21303210213032102130321051a8904121a05180))).map Grid.toRows)
private def box17503_14_gram1825_run8 : Option (Grid 11) := box17503_14_gram1825_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1825_run8_eq : (box17503_14_gram1825_run0.bind (run row17503Orientation.signs 8 0x21303210213032102130321051a8904121a05180)) = box17503_14_gram1825_run8 := by decide +kernel

private def box17503_14_gram1825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1825_run8.bind (run row17503Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box17503_14_gram1825_run16 : Option (Grid 11) := box17503_14_gram1825_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1825_run16_eq : (box17503_14_gram1825_run8.bind (run row17503Orientation.signs 2 0x21303210)) = box17503_14_gram1825_run16 := by decide +kernel

private theorem box17503_14_gram1825_run : box17503_14_gram1824_left.bind (run row17503Orientation.signs 18 0x21303210213032102130321051a8904121a0518050a891a45183a981a081408187318031) = box17503_14_gram1825_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21303210213032102130321051a8904121a0518050a891a45183a981a081408187318031 box17503_14_gram1825_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21303210213032102130321051a8904121a05180 box17503_14_gram1825_run8_eq (box17503_14_gram1825_run16_eq))

private def box17503_14_gram1825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1825_run16 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1825_left : Option (Grid 11) := box17503_14_gram1825_leftRows.map Grid.ofRows
private theorem box17503_14_gram1825_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1825_run16 0 0 1 10 (114367572421611) false = box17503_14_gram1825_left := by decide +kernel

private def box17503_14_gram1825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1825_run16 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1825_right : Option (Grid 11) := box17503_14_gram1825_rightRows.map Grid.ofRows
private theorem box17503_14_gram1825_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1825_run16 0 0 1 10 (114367572421611) true = box17503_14_gram1825_right := by decide +kernel

private def box17503_14_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1825_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram1826_run0 : Option (Grid 11) := box17503_14_gram1826_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1826_run0_eq : (box17503_14_gram1825_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram1826_run0 := by decide +kernel

private theorem box17503_14_gram1826_run : box17503_14_gram1825_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram1826_run0 :=
  box17503_14_gram1826_run0_eq

def box17503_14_gram1826 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram1826_checked : box17503_14_gram1826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1825_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1826_run (by decide +kernel)

private def box17503_14_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1825_right.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a021303210a2859381908182a021a021303210a28591a482a1a981a381a251a04121a0))).map Grid.toRows)
private def box17503_14_gram1827_run0 : Option (Grid 11) := box17503_14_gram1827_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1827_run0_eq : (box17503_14_gram1825_right.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a021303210a2859381908182a021a021303210a28591a482a1a981a381a251a04121a0)) = box17503_14_gram1827_run0 := by decide +kernel

private def box17503_14_gram1827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1827_run0.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a021303210a2859381908182a021a021303210))).map Grid.toRows)
private def box17503_14_gram1827_run8 : Option (Grid 11) := box17503_14_gram1827_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1827_run8_eq : (box17503_14_gram1827_run0.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a021303210a2859381908182a021a021303210)) = box17503_14_gram1827_run8 := by decide +kernel

private def box17503_14_gram1827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1827_run8.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a02130))).map Grid.toRows)
private def box17503_14_gram1827_run16 : Option (Grid 11) := box17503_14_gram1827_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1827_run16_eq : (box17503_14_gram1827_run8.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a02130)) = box17503_14_gram1827_run16 := by decide +kernel

private def box17503_14_gram1827_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1827_run16.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a2859062))).map Grid.toRows)
private def box17503_14_gram1827_run24 : Option (Grid 11) := box17503_14_gram1827_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1827_run24_eq : (box17503_14_gram1827_run16.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a2859062)) = box17503_14_gram1827_run24 := by decide +kernel

private def box17503_14_gram1827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1827_run24.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a4))).map Grid.toRows)
private def box17503_14_gram1827_run32 : Option (Grid 11) := box17503_14_gram1827_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1827_run32_eq : (box17503_14_gram1827_run24.bind (run row17503Orientation.signs 8 0x8190918091a4906260329081923132a0a98091802130a28591a4)) = box17503_14_gram1827_run32 := by decide +kernel

private def box17503_14_gram1827_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1827_run32.bind (run row17503Orientation.signs 5 0x8190918091a490626032))).map Grid.toRows)
private def box17503_14_gram1827_run40 : Option (Grid 11) := box17503_14_gram1827_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1827_run40_eq : (box17503_14_gram1827_run32.bind (run row17503Orientation.signs 5 0x8190918091a490626032)) = box17503_14_gram1827_run40 := by decide +kernel

private theorem box17503_14_gram1827_run : box17503_14_gram1825_right.bind (run row17503Orientation.signs 45 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a021303210a2859381908182a021a021303210a28591a482a1a981a381a251a04121a0) = box17503_14_gram1827_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a021303210a2859381908182a021a021303210a28591a482a1a981a381a251a04121a0 box17503_14_gram1827_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a021303210a2859381908182a021a021303210 box17503_14_gram1827_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a02130 box17503_14_gram1827_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a2859062 box17503_14_gram1827_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8190918091a4906260329081923132a0a98091802130a28591a4 box17503_14_gram1827_run32_eq (box17503_14_gram1827_run40_eq)))))

def box17503_14_gram1827 : Tree 11 := .close 45 0x8190918091a4906260329081923132a0a98091802130a28591a490626032923182a032a0a980a28590626032923182a021303210a28582a021303210a2859381908182a021a021303210a28591a482a1a981a381a251a04121a0
private theorem box17503_14_gram1827_checked : box17503_14_gram1827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1825_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1827_run (by decide +kernel)

def box17503_14_gram1825 : Tree 11 := .split 18 0x21303210213032102130321051a8904121a0518050a891a45183a981a081408187318031 1 10 (114367572421611) box17503_14_gram1826 box17503_14_gram1827
private theorem box17503_14_gram1825_checked : box17503_14_gram1825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1824_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1825_run box17503_14_gram1825_left_eq box17503_14_gram1825_right_eq box17503_14_gram1826_checked box17503_14_gram1827_checked

private def box17503_14_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1824_right.bind (run row17503Orientation.signs 6 0x90319381918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram1828_run0 : Option (Grid 11) := box17503_14_gram1828_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1828_run0_eq : (box17503_14_gram1824_right.bind (run row17503Orientation.signs 6 0x90319381918484a1a0818031)) = box17503_14_gram1828_run0 := by decide +kernel

private theorem box17503_14_gram1828_run : box17503_14_gram1824_right.bind (run row17503Orientation.signs 6 0x90319381918484a1a0818031) = box17503_14_gram1828_run0 :=
  box17503_14_gram1828_run0_eq

private def box17503_14_gram1828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1828_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1828_left : Option (Grid 11) := box17503_14_gram1828_leftRows.map Grid.ofRows
private theorem box17503_14_gram1828_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1828_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1828_left := by decide +kernel

private def box17503_14_gram1828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1828_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1828_right : Option (Grid 11) := box17503_14_gram1828_rightRows.map Grid.ofRows
private theorem box17503_14_gram1828_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1828_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1828_right := by decide +kernel

private def box17503_14_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1828_left.bind (run row17503Orientation.signs 4 0x87a340a1a381a081))).map Grid.toRows)
private def box17503_14_gram1829_run0 : Option (Grid 11) := box17503_14_gram1829_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1829_run0_eq : (box17503_14_gram1828_left.bind (run row17503Orientation.signs 4 0x87a340a1a381a081)) = box17503_14_gram1829_run0 := by decide +kernel

private theorem box17503_14_gram1829_run : box17503_14_gram1828_left.bind (run row17503Orientation.signs 4 0x87a340a1a381a081) = box17503_14_gram1829_run0 :=
  box17503_14_gram1829_run0_eq

private def box17503_14_gram1829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1829_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram1829_left : Option (Grid 11) := box17503_14_gram1829_leftRows.map Grid.ofRows
private theorem box17503_14_gram1829_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1829_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram1829_left := by decide +kernel

private def box17503_14_gram1829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1829_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram1829_right : Option (Grid 11) := box17503_14_gram1829_rightRows.map Grid.ofRows
private theorem box17503_14_gram1829_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1829_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram1829_right := by decide +kernel

private def box17503_14_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1829_left.bind (run row17503Orientation.signs 8 0x721021a99276a28572859184a974718375a174a197817481873184a082a0a25051a850a8a0877183708387a1))).map Grid.toRows)
private def box17503_14_gram1830_run0 : Option (Grid 11) := box17503_14_gram1830_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1830_run0_eq : (box17503_14_gram1829_left.bind (run row17503Orientation.signs 8 0x721021a99276a28572859184a974718375a174a197817481873184a082a0a25051a850a8a0877183708387a1)) = box17503_14_gram1830_run0 := by decide +kernel

private def box17503_14_gram1830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1830_run0.bind (run row17503Orientation.signs 8 0x721021a99276a28572859184a974718375a174a197817481873184a0))).map Grid.toRows)
private def box17503_14_gram1830_run8 : Option (Grid 11) := box17503_14_gram1830_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1830_run8_eq : (box17503_14_gram1830_run0.bind (run row17503Orientation.signs 8 0x721021a99276a28572859184a974718375a174a197817481873184a0)) = box17503_14_gram1830_run8 := by decide +kernel

private def box17503_14_gram1830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1830_run8.bind (run row17503Orientation.signs 6 0x721021a99276a28572859184))).map Grid.toRows)
private def box17503_14_gram1830_run16 : Option (Grid 11) := box17503_14_gram1830_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1830_run16_eq : (box17503_14_gram1830_run8.bind (run row17503Orientation.signs 6 0x721021a99276a28572859184)) = box17503_14_gram1830_run16 := by decide +kernel

private theorem box17503_14_gram1830_run : box17503_14_gram1829_left.bind (run row17503Orientation.signs 22 0x721021a99276a28572859184a974718375a174a197817481873184a082a0a25051a850a8a0877183708387a1) = box17503_14_gram1830_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x721021a99276a28572859184a974718375a174a197817481873184a082a0a25051a850a8a0877183708387a1 box17503_14_gram1830_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x721021a99276a28572859184a974718375a174a197817481873184a0 box17503_14_gram1830_run8_eq (box17503_14_gram1830_run16_eq))

def box17503_14_gram1830 : Tree 11 := .close 22 0x721021a99276a28572859184a974718375a174a197817481873184a082a0a25051a850a8a0877183708387a1
private theorem box17503_14_gram1830_checked : box17503_14_gram1830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1829_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1830_run (by decide +kernel)

private def box17503_14_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1829_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_14_gram1831_run0 : Option (Grid 11) := box17503_14_gram1831_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1831_run0_eq : (box17503_14_gram1829_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_14_gram1831_run0 := by decide +kernel

private theorem box17503_14_gram1831_run : box17503_14_gram1829_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_14_gram1831_run0 :=
  box17503_14_gram1831_run0_eq

def box17503_14_gram1831 : Tree 11 := .close 2 0x817387a1
private theorem box17503_14_gram1831_checked : box17503_14_gram1831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1829_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1831_run (by decide +kernel)

def box17503_14_gram1829 : Tree 11 := .split 4 0x87a340a1a381a081 8 10 (-40397740279893) box17503_14_gram1830 box17503_14_gram1831
private theorem box17503_14_gram1829_checked : box17503_14_gram1829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1828_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1829_run box17503_14_gram1829_left_eq box17503_14_gram1829_right_eq box17503_14_gram1830_checked box17503_14_gram1831_checked

private def box17503_14_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1828_right.bind (run row17503Orientation.signs 4 0x51a484a140a1a041))).map Grid.toRows)
private def box17503_14_gram1832_run0 : Option (Grid 11) := box17503_14_gram1832_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1832_run0_eq : (box17503_14_gram1828_right.bind (run row17503Orientation.signs 4 0x51a484a140a1a041)) = box17503_14_gram1832_run0 := by decide +kernel

private theorem box17503_14_gram1832_run : box17503_14_gram1828_right.bind (run row17503Orientation.signs 4 0x51a484a140a1a041) = box17503_14_gram1832_run0 :=
  box17503_14_gram1832_run0_eq

private def box17503_14_gram1832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1832_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram1832_left : Option (Grid 11) := box17503_14_gram1832_leftRows.map Grid.ofRows
private theorem box17503_14_gram1832_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1832_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram1832_left := by decide +kernel

private def box17503_14_gram1832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1832_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram1832_right : Option (Grid 11) := box17503_14_gram1832_rightRows.map Grid.ofRows
private theorem box17503_14_gram1832_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1832_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram1832_right := by decide +kernel

private def box17503_14_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1832_left.bind (run row17503Orientation.signs 8 0x84104098905292a184a021a095809276a2857285908475a140a1a981978184a082a050a8a08791847183708387a1a25184a075a851a887a3a381408184a0))).map Grid.toRows)
private def box17503_14_gram1833_run0 : Option (Grid 11) := box17503_14_gram1833_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1833_run0_eq : (box17503_14_gram1832_left.bind (run row17503Orientation.signs 8 0x84104098905292a184a021a095809276a2857285908475a140a1a981978184a082a050a8a08791847183708387a1a25184a075a851a887a3a381408184a0)) = box17503_14_gram1833_run0 := by decide +kernel

private def box17503_14_gram1833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1833_run0.bind (run row17503Orientation.signs 8 0x84104098905292a184a021a095809276a2857285908475a140a1a981978184a082a050a8a08791847183708387a1))).map Grid.toRows)
private def box17503_14_gram1833_run8 : Option (Grid 11) := box17503_14_gram1833_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1833_run8_eq : (box17503_14_gram1833_run0.bind (run row17503Orientation.signs 8 0x84104098905292a184a021a095809276a2857285908475a140a1a981978184a082a050a8a08791847183708387a1)) = box17503_14_gram1833_run8 := by decide +kernel

private def box17503_14_gram1833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1833_run8.bind (run row17503Orientation.signs 8 0x84104098905292a184a021a095809276a2857285908475a140a1a9819781))).map Grid.toRows)
private def box17503_14_gram1833_run16 : Option (Grid 11) := box17503_14_gram1833_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1833_run16_eq : (box17503_14_gram1833_run8.bind (run row17503Orientation.signs 8 0x84104098905292a184a021a095809276a2857285908475a140a1a9819781)) = box17503_14_gram1833_run16 := by decide +kernel

private def box17503_14_gram1833_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1833_run16.bind (run row17503Orientation.signs 7 0x84104098905292a184a021a09580))).map Grid.toRows)
private def box17503_14_gram1833_run24 : Option (Grid 11) := box17503_14_gram1833_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1833_run24_eq : (box17503_14_gram1833_run16.bind (run row17503Orientation.signs 7 0x84104098905292a184a021a09580)) = box17503_14_gram1833_run24 := by decide +kernel

private theorem box17503_14_gram1833_run : box17503_14_gram1832_left.bind (run row17503Orientation.signs 31 0x84104098905292a184a021a095809276a2857285908475a140a1a981978184a082a050a8a08791847183708387a1a25184a075a851a887a3a381408184a0) = box17503_14_gram1833_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x84104098905292a184a021a095809276a2857285908475a140a1a981978184a082a050a8a08791847183708387a1a25184a075a851a887a3a381408184a0 box17503_14_gram1833_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x84104098905292a184a021a095809276a2857285908475a140a1a981978184a082a050a8a08791847183708387a1 box17503_14_gram1833_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x84104098905292a184a021a095809276a2857285908475a140a1a9819781 box17503_14_gram1833_run16_eq (box17503_14_gram1833_run24_eq)))

def box17503_14_gram1833 : Tree 11 := .close 31 0x84104098905292a184a021a095809276a2857285908475a140a1a981978184a082a050a8a08791847183708387a1a25184a075a851a887a3a381408184a0
private theorem box17503_14_gram1833_checked : box17503_14_gram1833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1832_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1833_run (by decide +kernel)

private def box17503_14_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1832_right.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781873184a082a0a08791847183708387a175a1a25184a075a851a887a3a381a081))).map Grid.toRows)
private def box17503_14_gram1834_run0 : Option (Grid 11) := box17503_14_gram1834_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1834_run0_eq : (box17503_14_gram1832_right.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781873184a082a0a08791847183708387a175a1a25184a075a851a887a3a381a081)) = box17503_14_gram1834_run0 := by decide +kernel

private def box17503_14_gram1834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1834_run0.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781873184a082a0a08791847183708387a1))).map Grid.toRows)
private def box17503_14_gram1834_run8 : Option (Grid 11) := box17503_14_gram1834_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1834_run8_eq : (box17503_14_gram1834_run0.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781873184a082a0a08791847183708387a1)) = box17503_14_gram1834_run8 := by decide +kernel

private def box17503_14_gram1834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1834_run8.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781))).map Grid.toRows)
private def box17503_14_gram1834_run16 : Option (Grid 11) := box17503_14_gram1834_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1834_run16_eq : (box17503_14_gram1834_run8.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781)) = box17503_14_gram1834_run16 := by decide +kernel

private def box17503_14_gram1834_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1834_run16.bind (run row17503Orientation.signs 7 0x905295a1a921952121a0958050a8))).map Grid.toRows)
private def box17503_14_gram1834_run24 : Option (Grid 11) := box17503_14_gram1834_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1834_run24_eq : (box17503_14_gram1834_run16.bind (run row17503Orientation.signs 7 0x905295a1a921952121a0958050a8)) = box17503_14_gram1834_run24 := by decide +kernel

private theorem box17503_14_gram1834_run : box17503_14_gram1832_right.bind (run row17503Orientation.signs 31 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781873184a082a0a08791847183708387a175a1a25184a075a851a887a3a381a081) = box17503_14_gram1834_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781873184a082a0a08791847183708387a175a1a25184a075a851a887a3a381a081 box17503_14_gram1834_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781873184a082a0a08791847183708387a1 box17503_14_gram1834_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781 box17503_14_gram1834_run16_eq (box17503_14_gram1834_run24_eq)))

def box17503_14_gram1834 : Tree 11 := .close 31 0x905295a1a921952121a0958050a8a0879276a28572859184908440a19781873184a082a0a08791847183708387a175a1a25184a075a851a887a3a381a081
private theorem box17503_14_gram1834_checked : box17503_14_gram1834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1832_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1834_run (by decide +kernel)

def box17503_14_gram1832 : Tree 11 := .split 4 0x51a484a140a1a041 8 10 (-40397740279893) box17503_14_gram1833 box17503_14_gram1834
private theorem box17503_14_gram1832_checked : box17503_14_gram1832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1828_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1832_run box17503_14_gram1832_left_eq box17503_14_gram1832_right_eq box17503_14_gram1833_checked box17503_14_gram1834_checked

def box17503_14_gram1828 : Tree 11 := .split 6 0x90319381918484a1a0818031 1 10 (114367572421611) box17503_14_gram1829 box17503_14_gram1832
private theorem box17503_14_gram1828_checked : box17503_14_gram1828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1824_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1828_run box17503_14_gram1828_left_eq box17503_14_gram1828_right_eq box17503_14_gram1829_checked box17503_14_gram1832_checked

def box17503_14_gram1824 : Tree 11 := .split 3 0x53a8a08384a1 1 8 (128795131357800) box17503_14_gram1825 box17503_14_gram1828
private theorem box17503_14_gram1824_checked : box17503_14_gram1824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1823_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1824_run box17503_14_gram1824_left_eq box17503_14_gram1824_right_eq box17503_14_gram1825_checked box17503_14_gram1828_checked

private def box17503_14_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1823_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_14_gram1835_run0 : Option (Grid 11) := box17503_14_gram1835_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1835_run0_eq : (box17503_14_gram1823_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_14_gram1835_run0 := by decide +kernel

private theorem box17503_14_gram1835_run : box17503_14_gram1823_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_14_gram1835_run0 :=
  box17503_14_gram1835_run0_eq

private def box17503_14_gram1835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1835_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1835_left : Option (Grid 11) := box17503_14_gram1835_leftRows.map Grid.ofRows
private theorem box17503_14_gram1835_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1835_run0 0 0 1 8 (128795131357800) false = box17503_14_gram1835_left := by decide +kernel

private def box17503_14_gram1835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1835_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1835_right : Option (Grid 11) := box17503_14_gram1835_rightRows.map Grid.ofRows
private theorem box17503_14_gram1835_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1835_run0 0 0 1 8 (128795131357800) true = box17503_14_gram1835_right := by decide +kernel

private def box17503_14_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1835_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_14_gram1836_run0 : Option (Grid 11) := box17503_14_gram1836_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1836_run0_eq : (box17503_14_gram1835_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_14_gram1836_run0 := by decide +kernel

private theorem box17503_14_gram1836_run : box17503_14_gram1835_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_14_gram1836_run0 :=
  box17503_14_gram1836_run0_eq

def box17503_14_gram1836 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_14_gram1836_checked : box17503_14_gram1836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1835_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1836_run (by decide +kernel)

private def box17503_14_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1835_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_14_gram1837_run0 : Option (Grid 11) := box17503_14_gram1837_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1837_run0_eq : (box17503_14_gram1835_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_14_gram1837_run0 := by decide +kernel

private theorem box17503_14_gram1837_run : box17503_14_gram1835_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_14_gram1837_run0 :=
  box17503_14_gram1837_run0_eq

private def box17503_14_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1837_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1837_left : Option (Grid 11) := box17503_14_gram1837_leftRows.map Grid.ofRows
private theorem box17503_14_gram1837_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1837_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1837_left := by decide +kernel

private def box17503_14_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1837_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1837_right : Option (Grid 11) := box17503_14_gram1837_rightRows.map Grid.ofRows
private theorem box17503_14_gram1837_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1837_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1837_right := by decide +kernel

private def box17503_14_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1837_left.bind (run row17503Orientation.signs 4 0x807387a187a3a381))).map Grid.toRows)
private def box17503_14_gram1838_run0 : Option (Grid 11) := box17503_14_gram1838_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1838_run0_eq : (box17503_14_gram1837_left.bind (run row17503Orientation.signs 4 0x807387a187a3a381)) = box17503_14_gram1838_run0 := by decide +kernel

private theorem box17503_14_gram1838_run : box17503_14_gram1837_left.bind (run row17503Orientation.signs 4 0x807387a187a3a381) = box17503_14_gram1838_run0 :=
  box17503_14_gram1838_run0_eq

def box17503_14_gram1838 : Tree 11 := .close 4 0x807387a187a3a381
private theorem box17503_14_gram1838_checked : box17503_14_gram1838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1837_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1838_run (by decide +kernel)

private def box17503_14_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1837_right.bind (run row17503Orientation.signs 8 0x21303210518321a053a840a1a381a041))).map Grid.toRows)
private def box17503_14_gram1839_run0 : Option (Grid 11) := box17503_14_gram1839_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1839_run0_eq : (box17503_14_gram1837_right.bind (run row17503Orientation.signs 8 0x21303210518321a053a840a1a381a041)) = box17503_14_gram1839_run0 := by decide +kernel

private theorem box17503_14_gram1839_run : box17503_14_gram1837_right.bind (run row17503Orientation.signs 8 0x21303210518321a053a840a1a381a041) = box17503_14_gram1839_run0 :=
  box17503_14_gram1839_run0_eq

private def box17503_14_gram1839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1839_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram1839_left : Option (Grid 11) := box17503_14_gram1839_leftRows.map Grid.ofRows
private theorem box17503_14_gram1839_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1839_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram1839_left := by decide +kernel

private def box17503_14_gram1839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1839_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram1839_right : Option (Grid 11) := box17503_14_gram1839_rightRows.map Grid.ofRows
private theorem box17503_14_gram1839_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1839_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram1839_right := by decide +kernel

private def box17503_14_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1839_left.bind (run row17503Orientation.signs 8 0x92769781923132a0a380723021303210a08771837083817387a19381a25121a051a8a285918487a3a38184a0))).map Grid.toRows)
private def box17503_14_gram1840_run0 : Option (Grid 11) := box17503_14_gram1840_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1840_run0_eq : (box17503_14_gram1839_left.bind (run row17503Orientation.signs 8 0x92769781923132a0a380723021303210a08771837083817387a19381a25121a051a8a285918487a3a38184a0)) = box17503_14_gram1840_run0 := by decide +kernel

private def box17503_14_gram1840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1840_run0.bind (run row17503Orientation.signs 8 0x92769781923132a0a380723021303210a08771837083817387a19381))).map Grid.toRows)
private def box17503_14_gram1840_run8 : Option (Grid 11) := box17503_14_gram1840_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1840_run8_eq : (box17503_14_gram1840_run0.bind (run row17503Orientation.signs 8 0x92769781923132a0a380723021303210a08771837083817387a19381)) = box17503_14_gram1840_run8 := by decide +kernel

private def box17503_14_gram1840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1840_run8.bind (run row17503Orientation.signs 6 0x92769781923132a0a3807230))).map Grid.toRows)
private def box17503_14_gram1840_run16 : Option (Grid 11) := box17503_14_gram1840_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1840_run16_eq : (box17503_14_gram1840_run8.bind (run row17503Orientation.signs 6 0x92769781923132a0a3807230)) = box17503_14_gram1840_run16 := by decide +kernel

private theorem box17503_14_gram1840_run : box17503_14_gram1839_left.bind (run row17503Orientation.signs 22 0x92769781923132a0a380723021303210a08771837083817387a19381a25121a051a8a285918487a3a38184a0) = box17503_14_gram1840_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x92769781923132a0a380723021303210a08771837083817387a19381a25121a051a8a285918487a3a38184a0 box17503_14_gram1840_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x92769781923132a0a380723021303210a08771837083817387a19381 box17503_14_gram1840_run8_eq (box17503_14_gram1840_run16_eq))

def box17503_14_gram1840 : Tree 11 := .close 22 0x92769781923132a0a380723021303210a08771837083817387a19381a25121a051a8a285918487a3a38184a0
private theorem box17503_14_gram1840_checked : box17503_14_gram1840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1839_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1840_run (by decide +kernel)

private def box17503_14_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1839_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_14_gram1841_run0 : Option (Grid 11) := box17503_14_gram1841_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1841_run0_eq : (box17503_14_gram1839_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_14_gram1841_run0 := by decide +kernel

private theorem box17503_14_gram1841_run : box17503_14_gram1839_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_14_gram1841_run0 :=
  box17503_14_gram1841_run0_eq

def box17503_14_gram1841 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_14_gram1841_checked : box17503_14_gram1841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1839_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1841_run (by decide +kernel)

def box17503_14_gram1839 : Tree 11 := .split 8 0x21303210518321a053a840a1a381a041 8 10 (-15741129565987) box17503_14_gram1840 box17503_14_gram1841
private theorem box17503_14_gram1839_checked : box17503_14_gram1839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1837_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1839_run box17503_14_gram1839_left_eq box17503_14_gram1839_right_eq box17503_14_gram1840_checked box17503_14_gram1841_checked

def box17503_14_gram1837 : Tree 11 := .split 2 0xa0818031 1 10 (114367572421611) box17503_14_gram1838 box17503_14_gram1839
private theorem box17503_14_gram1837_checked : box17503_14_gram1837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1835_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1837_run box17503_14_gram1837_left_eq box17503_14_gram1837_right_eq box17503_14_gram1838_checked box17503_14_gram1839_checked

def box17503_14_gram1835 : Tree 11 := .split 1 0xa083 1 8 (128795131357800) box17503_14_gram1836 box17503_14_gram1837
private theorem box17503_14_gram1835_checked : box17503_14_gram1835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1823_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1835_run box17503_14_gram1835_left_eq box17503_14_gram1835_right_eq box17503_14_gram1836_checked box17503_14_gram1837_checked

def box17503_14_gram1823 : Tree 11 := .split 0 0x0 8 10 (-28069434922940) box17503_14_gram1824 box17503_14_gram1835
theorem box17503_14_gram1823_checked : box17503_14_gram1823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1822_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1823_run box17503_14_gram1823_left_eq box17503_14_gram1823_right_eq box17503_14_gram1824_checked box17503_14_gram1835_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
