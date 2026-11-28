module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram490_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_12_gram491_run0 : Option (Grid 11) := box17503_12_gram491_run0Rows.map Grid.ofRows
private theorem box17503_12_gram491_run0_eq : (box17503_12_gram490_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_12_gram491_run0 := by decide +kernel

private theorem box17503_12_gram491_run : box17503_12_gram490_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_12_gram491_run0 :=
  box17503_12_gram491_run0_eq

private def box17503_12_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram491_run0 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram491_left : Option (Grid 11) := box17503_12_gram491_leftRows.map Grid.ofRows
private theorem box17503_12_gram491_left_eq : splitChild? row17503Orientation.signs box17503_12_gram491_run0 0 0 1 10 (75534551577465) false = box17503_12_gram491_left := by decide +kernel

private def box17503_12_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram491_run0 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram491_right : Option (Grid 11) := box17503_12_gram491_rightRows.map Grid.ofRows
private theorem box17503_12_gram491_right_eq : splitChild? row17503Orientation.signs box17503_12_gram491_run0 0 0 1 10 (75534551577465) true = box17503_12_gram491_right := by decide +kernel

private theorem box17503_12_gram492_run : box17503_12_gram491_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram491_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram491_left

private def box17503_12_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram491_left 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram492_left : Option (Grid 11) := box17503_12_gram492_leftRows.map Grid.ofRows
private theorem box17503_12_gram492_left_eq : splitChild? row17503Orientation.signs box17503_12_gram491_left 0 0 8 10 (-75534551577466) false = box17503_12_gram492_left := by decide +kernel

private def box17503_12_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram491_left 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram492_right : Option (Grid 11) := box17503_12_gram492_rightRows.map Grid.ofRows
private theorem box17503_12_gram492_right_eq : splitChild? row17503Orientation.signs box17503_12_gram491_left 0 0 8 10 (-75534551577466) true = box17503_12_gram492_right := by decide +kernel

private def box17503_12_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram492_left.bind (run row17503Orientation.signs 6 0xa25151a8518353a8a083a381))).map Grid.toRows)
private def box17503_12_gram493_run0 : Option (Grid 11) := box17503_12_gram493_run0Rows.map Grid.ofRows
private theorem box17503_12_gram493_run0_eq : (box17503_12_gram492_left.bind (run row17503Orientation.signs 6 0xa25151a8518353a8a083a381)) = box17503_12_gram493_run0 := by decide +kernel

private theorem box17503_12_gram493_run : box17503_12_gram492_left.bind (run row17503Orientation.signs 6 0xa25151a8518353a8a083a381) = box17503_12_gram493_run0 :=
  box17503_12_gram493_run0_eq

private def box17503_12_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram493_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram493_left : Option (Grid 11) := box17503_12_gram493_leftRows.map Grid.ofRows
private theorem box17503_12_gram493_left_eq : splitChild? row17503Orientation.signs box17503_12_gram493_run0 0 0 1 8 (127412003606019) false = box17503_12_gram493_left := by decide +kernel

private def box17503_12_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram493_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram493_right : Option (Grid 11) := box17503_12_gram493_rightRows.map Grid.ofRows
private theorem box17503_12_gram493_right_eq : splitChild? row17503Orientation.signs box17503_12_gram493_run0 0 0 1 8 (127412003606019) true = box17503_12_gram493_right := by decide +kernel

private def box17503_12_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram493_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_12_gram494_run0 : Option (Grid 11) := box17503_12_gram494_run0Rows.map Grid.ofRows
private theorem box17503_12_gram494_run0_eq : (box17503_12_gram493_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_12_gram494_run0 := by decide +kernel

private theorem box17503_12_gram494_run : box17503_12_gram493_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_12_gram494_run0 :=
  box17503_12_gram494_run0_eq

def box17503_12_gram494 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_12_gram494_checked : box17503_12_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram493_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram494_run (by decide +kernel)

private def box17503_12_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram493_right.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873184a082a0a1875187a087a28571837083817387a175a182a1408175a8a28587a384a182a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram495_run0 : Option (Grid 11) := box17503_12_gram495_run0Rows.map Grid.ofRows
private theorem box17503_12_gram495_run0_eq : (box17503_12_gram493_right.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873184a082a0a1875187a087a28571837083817387a175a182a1408175a8a28587a384a182a1a381a0818031)) = box17503_12_gram495_run0 := by decide +kernel

private def box17503_12_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram495_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873184a082a0a1875187a087a28571837083817387a175a182a14081))).map Grid.toRows)
private def box17503_12_gram495_run8 : Option (Grid 11) := box17503_12_gram495_run8Rows.map Grid.ofRows
private theorem box17503_12_gram495_run8_eq : (box17503_12_gram495_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873184a082a0a1875187a087a28571837083817387a175a182a14081)) = box17503_12_gram495_run8 := by decide +kernel

private def box17503_12_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram495_run8.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873184a082a0a1875187a087))).map Grid.toRows)
private def box17503_12_gram495_run16 : Option (Grid 11) := box17503_12_gram495_run16Rows.map Grid.ofRows
private theorem box17503_12_gram495_run16_eq : (box17503_12_gram495_run8.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873184a082a0a1875187a087)) = box17503_12_gram495_run16 := by decide +kernel

private def box17503_12_gram495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram495_run16.bind (run row17503Orientation.signs 6 0x927692857285957475a154a1))).map Grid.toRows)
private def box17503_12_gram495_run24 : Option (Grid 11) := box17503_12_gram495_run24Rows.map Grid.ofRows
private theorem box17503_12_gram495_run24_eq : (box17503_12_gram495_run16.bind (run row17503Orientation.signs 6 0x927692857285957475a154a1)) = box17503_12_gram495_run24 := by decide +kernel

private theorem box17503_12_gram495_run : box17503_12_gram493_right.bind (run row17503Orientation.signs 30 0x927692857285957475a154a197817481873184a082a0a1875187a087a28571837083817387a175a182a1408175a8a28587a384a182a1a381a0818031) = box17503_12_gram495_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x927692857285957475a154a197817481873184a082a0a1875187a087a28571837083817387a175a182a1408175a8a28587a384a182a1a381a0818031 box17503_12_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x927692857285957475a154a197817481873184a082a0a1875187a087a28571837083817387a175a182a14081 box17503_12_gram495_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x927692857285957475a154a197817481873184a082a0a1875187a087 box17503_12_gram495_run16_eq (box17503_12_gram495_run24_eq)))

def box17503_12_gram495 : Tree 11 := .close 30 0x927692857285957475a154a197817481873184a082a0a1875187a087a28571837083817387a175a182a1408175a8a28587a384a182a1a381a0818031
private theorem box17503_12_gram495_checked : box17503_12_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram493_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram495_run (by decide +kernel)

def box17503_12_gram493 : Tree 11 := .split 6 0xa25151a8518353a8a083a381 1 8 (127412003606019) box17503_12_gram494 box17503_12_gram495
private theorem box17503_12_gram493_checked : box17503_12_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram492_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram493_run box17503_12_gram493_left_eq box17503_12_gram493_right_eq box17503_12_gram494_checked box17503_12_gram495_checked

private def box17503_12_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram492_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram496_run0 : Option (Grid 11) := box17503_12_gram496_run0Rows.map Grid.ofRows
private theorem box17503_12_gram496_run0_eq : (box17503_12_gram492_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram496_run0 := by decide +kernel

private theorem box17503_12_gram496_run : box17503_12_gram492_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram496_run0 :=
  box17503_12_gram496_run0_eq

def box17503_12_gram496 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram496_checked : box17503_12_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram492_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram496_run (by decide +kernel)

def box17503_12_gram492 : Tree 11 := .split 0 0x0 8 10 (-75534551577466) box17503_12_gram493 box17503_12_gram496
private theorem box17503_12_gram492_checked : box17503_12_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram491_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram492_run box17503_12_gram492_left_eq box17503_12_gram492_right_eq box17503_12_gram493_checked box17503_12_gram496_checked

private theorem box17503_12_gram497_run : box17503_12_gram491_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram491_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram491_right

private def box17503_12_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram491_right 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram497_left : Option (Grid 11) := box17503_12_gram497_leftRows.map Grid.ofRows
private theorem box17503_12_gram497_left_eq : splitChild? row17503Orientation.signs box17503_12_gram491_right 0 0 8 10 (-75534551577466) false = box17503_12_gram497_left := by decide +kernel

private def box17503_12_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram491_right 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram497_right : Option (Grid 11) := box17503_12_gram497_rightRows.map Grid.ofRows
private theorem box17503_12_gram497_right_eq : splitChild? row17503Orientation.signs box17503_12_gram491_right 0 0 8 10 (-75534551577466) true = box17503_12_gram497_right := by decide +kernel

private def box17503_12_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram497_left.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381))).map Grid.toRows)
private def box17503_12_gram498_run0 : Option (Grid 11) := box17503_12_gram498_run0Rows.map Grid.ofRows
private theorem box17503_12_gram498_run0_eq : (box17503_12_gram497_left.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381)) = box17503_12_gram498_run0 := by decide +kernel

private theorem box17503_12_gram498_run : box17503_12_gram497_left.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381) = box17503_12_gram498_run0 :=
  box17503_12_gram498_run0_eq

private def box17503_12_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram498_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram498_left : Option (Grid 11) := box17503_12_gram498_leftRows.map Grid.ofRows
private theorem box17503_12_gram498_left_eq : splitChild? row17503Orientation.signs box17503_12_gram498_run0 0 0 1 8 (127412003606019) false = box17503_12_gram498_left := by decide +kernel

private def box17503_12_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram498_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram498_right : Option (Grid 11) := box17503_12_gram498_rightRows.map Grid.ofRows
private theorem box17503_12_gram498_right_eq : splitChild? row17503Orientation.signs box17503_12_gram498_run0 0 0 1 8 (127412003606019) true = box17503_12_gram498_right := by decide +kernel

private def box17503_12_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram498_left.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a28582a0a28582a1a285a07382a14081a25151a870a8518384a1a381a08187318031))).map Grid.toRows)
private def box17503_12_gram499_run0 : Option (Grid 11) := box17503_12_gram499_run0Rows.map Grid.ofRows
private theorem box17503_12_gram499_run0_eq : (box17503_12_gram498_left.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a28582a0a28582a1a285a07382a14081a25151a870a8518384a1a381a08187318031)) = box17503_12_gram499_run0 := by decide +kernel

private def box17503_12_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram499_run0.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a28582a0a28582a1a285a07382a14081a251))).map Grid.toRows)
private def box17503_12_gram499_run8 : Option (Grid 11) := box17503_12_gram499_run8Rows.map Grid.ofRows
private theorem box17503_12_gram499_run8_eq : (box17503_12_gram499_run0.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a28582a0a28582a1a285a07382a14081a251)) = box17503_12_gram499_run8 := by decide +kernel

private def box17503_12_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram499_run8.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a285))).map Grid.toRows)
private def box17503_12_gram499_run16 : Option (Grid 11) := box17503_12_gram499_run16Rows.map Grid.ofRows
private theorem box17503_12_gram499_run16_eq : (box17503_12_gram499_run8.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a285)) = box17503_12_gram499_run16 := by decide +kernel

private def box17503_12_gram499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram499_run16.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a0))).map Grid.toRows)
private def box17503_12_gram499_run24 : Option (Grid 11) := box17503_12_gram499_run24Rows.map Grid.ofRows
private theorem box17503_12_gram499_run24_eq : (box17503_12_gram499_run16.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a0)) = box17503_12_gram499_run24 := by decide +kernel

private def box17503_12_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram499_run24.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8))).map Grid.toRows)
private def box17503_12_gram499_run32 : Option (Grid 11) := box17503_12_gram499_run32Rows.map Grid.ofRows
private theorem box17503_12_gram499_run32_eq : (box17503_12_gram499_run24.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8)) = box17503_12_gram499_run32 := by decide +kernel

private def box17503_12_gram499_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram499_run32.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a285728591847183))).map Grid.toRows)
private def box17503_12_gram499_run40 : Option (Grid 11) := box17503_12_gram499_run40Rows.map Grid.ofRows
private theorem box17503_12_gram499_run40_eq : (box17503_12_gram499_run32.bind (run row17503Orientation.signs 8 0x92a1a981a8718731a92121a0a187a0879276a285728591847183)) = box17503_12_gram499_run40 := by decide +kernel

private def box17503_12_gram499_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram499_run40.bind (run row17503Orientation.signs 5 0x92a1a981a8718731a921))).map Grid.toRows)
private def box17503_12_gram499_run48 : Option (Grid 11) := box17503_12_gram499_run48Rows.map Grid.ofRows
private theorem box17503_12_gram499_run48_eq : (box17503_12_gram499_run40.bind (run row17503Orientation.signs 5 0x92a1a981a8718731a921)) = box17503_12_gram499_run48 := by decide +kernel

private theorem box17503_12_gram499_run : box17503_12_gram498_left.bind (run row17503Orientation.signs 53 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a28582a0a28582a1a285a07382a14081a25151a870a8518384a1a381a08187318031) = box17503_12_gram499_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a28582a0a28582a1a285a07382a14081a25151a870a8518384a1a381a08187318031 box17503_12_gram499_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a28582a0a28582a1a285a07382a14081a251 box17503_12_gram499_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a285 box17503_12_gram499_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a0 box17503_12_gram499_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8 box17503_12_gram499_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a981a8718731a92121a0a187a0879276a285728591847183 box17503_12_gram499_run40_eq (box17503_12_gram499_run48_eq))))))

def box17503_12_gram499 : Tree 11 := .close 53 0x92a1a981a8718731a92121a0a187a0879276a2857285918471837083817387a19781873184a082a071a8a08787a575a175a2a285918472a184a082a02130a28582a03280a28582a0a28582a0a28582a1a285a07382a14081a25151a870a8518384a1a381a08187318031
private theorem box17503_12_gram499_checked : box17503_12_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram498_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram499_run (by decide +kernel)

private def box17503_12_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram498_right.bind (run row17503Orientation.signs 8 0x408151a8518353a870a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram500_run0 : Option (Grid 11) := box17503_12_gram500_run0Rows.map Grid.ofRows
private theorem box17503_12_gram500_run0_eq : (box17503_12_gram498_right.bind (run row17503Orientation.signs 8 0x408151a8518353a870a884a1a381a0818031)) = box17503_12_gram500_run0 := by decide +kernel

private def box17503_12_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram500_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_12_gram500_run8 : Option (Grid 11) := box17503_12_gram500_run8Rows.map Grid.ofRows
private theorem box17503_12_gram500_run8_eq : (box17503_12_gram500_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_12_gram500_run8 := by decide +kernel

private theorem box17503_12_gram500_run : box17503_12_gram498_right.bind (run row17503Orientation.signs 9 0x408151a8518353a870a884a1a381a0818031) = box17503_12_gram500_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x408151a8518353a870a884a1a381a0818031 box17503_12_gram500_run0_eq (box17503_12_gram500_run8_eq)

private def box17503_12_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram500_run8 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram500_left : Option (Grid 11) := box17503_12_gram500_leftRows.map Grid.ofRows
private theorem box17503_12_gram500_left_eq : splitChild? row17503Orientation.signs box17503_12_gram500_run8 0 0 1 10 (87961694398547) false = box17503_12_gram500_left := by decide +kernel

private def box17503_12_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram500_run8 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram500_right : Option (Grid 11) := box17503_12_gram500_rightRows.map Grid.ofRows
private theorem box17503_12_gram500_right_eq : splitChild? row17503Orientation.signs box17503_12_gram500_run8 0 0 1 10 (87961694398547) true = box17503_12_gram500_right := by decide +kernel

private def box17503_12_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram500_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a251873182a021a0a9805187a087a28591847183708387a175a1904184a082a051a8a08787a5918475a184a1a081a251))).map Grid.toRows)
private def box17503_12_gram501_run0 : Option (Grid 11) := box17503_12_gram501_run0Rows.map Grid.ofRows
private theorem box17503_12_gram501_run0_eq : (box17503_12_gram500_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a251873182a021a0a9805187a087a28591847183708387a175a1904184a082a051a8a08787a5918475a184a1a081a251)) = box17503_12_gram501_run0 := by decide +kernel

private def box17503_12_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram501_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a251873182a021a0a9805187a087a28591847183708387a175a1904184a082a0))).map Grid.toRows)
private def box17503_12_gram501_run8 : Option (Grid 11) := box17503_12_gram501_run8Rows.map Grid.ofRows
private theorem box17503_12_gram501_run8_eq : (box17503_12_gram501_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a251873182a021a0a9805187a087a28591847183708387a175a1904184a082a0)) = box17503_12_gram501_run8 := by decide +kernel

private def box17503_12_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram501_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a251873182a021a0a9805187a087a285))).map Grid.toRows)
private def box17503_12_gram501_run16 : Option (Grid 11) := box17503_12_gram501_run16Rows.map Grid.ofRows
private theorem box17503_12_gram501_run16_eq : (box17503_12_gram501_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a251873182a021a0a9805187a087a285)) = box17503_12_gram501_run16 := by decide +kernel

private def box17503_12_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram501_run16.bind (run row17503Orientation.signs 5 0x7296728575a192a19781))).map Grid.toRows)
private def box17503_12_gram501_run24 : Option (Grid 11) := box17503_12_gram501_run24Rows.map Grid.ofRows
private theorem box17503_12_gram501_run24_eq : (box17503_12_gram501_run16.bind (run row17503Orientation.signs 5 0x7296728575a192a19781)) = box17503_12_gram501_run24 := by decide +kernel

private theorem box17503_12_gram501_run : box17503_12_gram500_left.bind (run row17503Orientation.signs 29 0x7296728575a192a19781a251873182a021a0a9805187a087a28591847183708387a175a1904184a082a051a8a08787a5918475a184a1a081a251) = box17503_12_gram501_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x7296728575a192a19781a251873182a021a0a9805187a087a28591847183708387a175a1904184a082a051a8a08787a5918475a184a1a081a251 box17503_12_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x7296728575a192a19781a251873182a021a0a9805187a087a28591847183708387a175a1904184a082a0 box17503_12_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x7296728575a192a19781a251873182a021a0a9805187a087a285 box17503_12_gram501_run16_eq (box17503_12_gram501_run24_eq)))

def box17503_12_gram501 : Tree 11 := .close 29 0x7296728575a192a19781a251873182a021a0a9805187a087a28591847183708387a175a1904184a082a051a8a08787a5918475a184a1a081a251
private theorem box17503_12_gram501_checked : box17503_12_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram500_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram501_run (by decide +kernel)

private def box17503_12_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram500_right.bind (run row17503Orientation.signs 8 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a197817481438184a082a0a0877183708387a14081a25175a851a8918487a384a1a371))).map Grid.toRows)
private def box17503_12_gram502_run0 : Option (Grid 11) := box17503_12_gram502_run0Rows.map Grid.ofRows
private theorem box17503_12_gram502_run0_eq : (box17503_12_gram500_right.bind (run row17503Orientation.signs 8 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a197817481438184a082a0a0877183708387a14081a25175a851a8918487a384a1a371)) = box17503_12_gram502_run0 := by decide +kernel

private def box17503_12_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram502_run0.bind (run row17503Orientation.signs 8 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a197817481438184a082a0a0877183708387a1))).map Grid.toRows)
private def box17503_12_gram502_run8 : Option (Grid 11) := box17503_12_gram502_run8Rows.map Grid.ofRows
private theorem box17503_12_gram502_run8_eq : (box17503_12_gram502_run0.bind (run row17503Orientation.signs 8 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a197817481438184a082a0a0877183708387a1)) = box17503_12_gram502_run8 := by decide +kernel

private def box17503_12_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram502_run8.bind (run row17503Orientation.signs 8 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a19781))).map Grid.toRows)
private def box17503_12_gram502_run16 : Option (Grid 11) := box17503_12_gram502_run16Rows.map Grid.ofRows
private theorem box17503_12_gram502_run16_eq : (box17503_12_gram502_run8.bind (run row17503Orientation.signs 8 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a19781)) = box17503_12_gram502_run16 := by decide +kernel

private def box17503_12_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram502_run16.bind (run row17503Orientation.signs 8 0x81434392934292a142a19381a92142a021a0321021a94296))).map Grid.toRows)
private def box17503_12_gram502_run24 : Option (Grid 11) := box17503_12_gram502_run24Rows.map Grid.ofRows
private theorem box17503_12_gram502_run24_eq : (box17503_12_gram502_run16.bind (run row17503Orientation.signs 8 0x81434392934292a142a19381a92142a021a0321021a94296)) = box17503_12_gram502_run24 := by decide +kernel

private def box17503_12_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram502_run24.bind (run row17503Orientation.signs 4 0x81434392934292a1))).map Grid.toRows)
private def box17503_12_gram502_run32 : Option (Grid 11) := box17503_12_gram502_run32Rows.map Grid.ofRows
private theorem box17503_12_gram502_run32_eq : (box17503_12_gram502_run24.bind (run row17503Orientation.signs 4 0x81434392934292a1)) = box17503_12_gram502_run32 := by decide +kernel

private theorem box17503_12_gram502_run : box17503_12_gram500_right.bind (run row17503Orientation.signs 36 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a197817481438184a082a0a0877183708387a14081a25175a851a8918487a384a1a371) = box17503_12_gram502_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a197817481438184a082a0a0877183708387a14081a25175a851a8918487a384a1a371 box17503_12_gram502_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a197817481438184a082a0a0877183708387a1 box17503_12_gram502_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a19781 box17503_12_gram502_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x81434392934292a142a19381a92142a021a0321021a94296 box17503_12_gram502_run24_eq (box17503_12_gram502_run32_eq))))

def box17503_12_gram502 : Tree 11 := .close 36 0x81434392934292a142a19381a92142a021a0321021a942969276a28572859184a97475a174a197817481438184a082a0a0877183708387a14081a25175a851a8918487a384a1a371
private theorem box17503_12_gram502_checked : box17503_12_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram500_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram502_run (by decide +kernel)

def box17503_12_gram500 : Tree 11 := .split 9 0x408151a8518353a870a884a1a381a0818031 1 10 (87961694398547) box17503_12_gram501 box17503_12_gram502
private theorem box17503_12_gram500_checked : box17503_12_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram498_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram500_run box17503_12_gram500_left_eq box17503_12_gram500_right_eq box17503_12_gram501_checked box17503_12_gram502_checked

def box17503_12_gram498 : Tree 11 := .split 5 0xa041408153a884a1a381 1 8 (127412003606019) box17503_12_gram499 box17503_12_gram500
private theorem box17503_12_gram498_checked : box17503_12_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram497_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram498_run box17503_12_gram498_left_eq box17503_12_gram498_right_eq box17503_12_gram499_checked box17503_12_gram500_checked

private def box17503_12_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram497_right.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_12_gram503_run0 : Option (Grid 11) := box17503_12_gram503_run0Rows.map Grid.ofRows
private theorem box17503_12_gram503_run0_eq : (box17503_12_gram497_right.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_12_gram503_run0 := by decide +kernel

private theorem box17503_12_gram503_run : box17503_12_gram497_right.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_12_gram503_run0 :=
  box17503_12_gram503_run0_eq

private def box17503_12_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram503_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram503_left : Option (Grid 11) := box17503_12_gram503_leftRows.map Grid.ofRows
private theorem box17503_12_gram503_left_eq : splitChild? row17503Orientation.signs box17503_12_gram503_run0 0 0 1 8 (127412003606019) false = box17503_12_gram503_left := by decide +kernel

private def box17503_12_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram503_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram503_right : Option (Grid 11) := box17503_12_gram503_rightRows.map Grid.ofRows
private theorem box17503_12_gram503_right_eq : splitChild? row17503Orientation.signs box17503_12_gram503_run0 0 0 1 8 (127412003606019) true = box17503_12_gram503_right := by decide +kernel

private def box17503_12_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram503_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_12_gram504_run0 : Option (Grid 11) := box17503_12_gram504_run0Rows.map Grid.ofRows
private theorem box17503_12_gram504_run0_eq : (box17503_12_gram503_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_12_gram504_run0 := by decide +kernel

private theorem box17503_12_gram504_run : box17503_12_gram503_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_12_gram504_run0 :=
  box17503_12_gram504_run0_eq

def box17503_12_gram504 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_12_gram504_checked : box17503_12_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram503_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram504_run (by decide +kernel)

private def box17503_12_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram503_right.bind (run row17503Orientation.signs 8 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8a08787a575a14081a25175a851a870a850a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram505_run0 : Option (Grid 11) := box17503_12_gram505_run0Rows.map Grid.ofRows
private theorem box17503_12_gram505_run0_eq : (box17503_12_gram503_right.bind (run row17503Orientation.signs 8 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8a08787a575a14081a25175a851a870a850a8918487a3518384a1a381a0818031)) = box17503_12_gram505_run0 := by decide +kernel

private def box17503_12_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram505_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8a08787a575a14081a25175a851a870a8))).map Grid.toRows)
private def box17503_12_gram505_run8 : Option (Grid 11) := box17503_12_gram505_run8Rows.map Grid.ofRows
private theorem box17503_12_gram505_run8_eq : (box17503_12_gram505_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8a08787a575a14081a25175a851a870a8)) = box17503_12_gram505_run8 := by decide +kernel

private def box17503_12_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram505_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8))).map Grid.toRows)
private def box17503_12_gram505_run16 : Option (Grid 11) := box17503_12_gram505_run16Rows.map Grid.ofRows
private theorem box17503_12_gram505_run16_eq : (box17503_12_gram505_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8)) = box17503_12_gram505_run16 := by decide +kernel

private def box17503_12_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram505_run16.bind (run row17503Orientation.signs 8 0x8094905295a192a150a14081a92184a021a05187a0879276a28572859184))).map Grid.toRows)
private def box17503_12_gram505_run24 : Option (Grid 11) := box17503_12_gram505_run24Rows.map Grid.ofRows
private theorem box17503_12_gram505_run24_eq : (box17503_12_gram505_run16.bind (run row17503Orientation.signs 8 0x8094905295a192a150a14081a92184a021a05187a0879276a28572859184)) = box17503_12_gram505_run24 := by decide +kernel

private def box17503_12_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram505_run24.bind (run row17503Orientation.signs 7 0x8094905295a192a150a14081a921))).map Grid.toRows)
private def box17503_12_gram505_run32 : Option (Grid 11) := box17503_12_gram505_run32Rows.map Grid.ofRows
private theorem box17503_12_gram505_run32_eq : (box17503_12_gram505_run24.bind (run row17503Orientation.signs 7 0x8094905295a192a150a14081a921)) = box17503_12_gram505_run32 := by decide +kernel

private theorem box17503_12_gram505_run : box17503_12_gram503_right.bind (run row17503Orientation.signs 39 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8a08787a575a14081a25175a851a870a850a8918487a3518384a1a381a0818031) = box17503_12_gram505_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8a08787a575a14081a25175a851a870a850a8918487a3518384a1a381a0818031 box17503_12_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8a08787a575a14081a25175a851a870a8 box17503_12_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8 box17503_12_gram505_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905295a192a150a14081a92184a021a05187a0879276a28572859184 box17503_12_gram505_run24_eq (box17503_12_gram505_run32_eq))))

def box17503_12_gram505 : Tree 11 := .close 39 0x8094905295a192a150a14081a92184a021a05187a0879276a2857285918487a175a197819041873184a082a071a8a08787a575a14081a25175a851a870a850a8918487a3518384a1a381a0818031
private theorem box17503_12_gram505_checked : box17503_12_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram503_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram505_run (by decide +kernel)

def box17503_12_gram503 : Tree 11 := .split 3 0x53a8a083a381 1 8 (127412003606019) box17503_12_gram504 box17503_12_gram505
private theorem box17503_12_gram503_checked : box17503_12_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram497_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram503_run box17503_12_gram503_left_eq box17503_12_gram503_right_eq box17503_12_gram504_checked box17503_12_gram505_checked

def box17503_12_gram497 : Tree 11 := .split 0 0x0 8 10 (-75534551577466) box17503_12_gram498 box17503_12_gram503
private theorem box17503_12_gram497_checked : box17503_12_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram491_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram497_run box17503_12_gram497_left_eq box17503_12_gram497_right_eq box17503_12_gram498_checked box17503_12_gram503_checked

def box17503_12_gram491 : Tree 11 := .split 2 0x40314381 1 10 (75534551577465) box17503_12_gram492 box17503_12_gram497
theorem box17503_12_gram491_checked : box17503_12_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram490_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram491_run box17503_12_gram491_left_eq box17503_12_gram491_right_eq box17503_12_gram492_checked box17503_12_gram497_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
