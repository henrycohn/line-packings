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
private def box17503_14_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram552_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_14_gram553_run0 : Option (Grid 11) := box17503_14_gram553_run0Rows.map Grid.ofRows
private theorem box17503_14_gram553_run0_eq : (box17503_14_gram552_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_14_gram553_run0 := by decide +kernel

private theorem box17503_14_gram553_run : box17503_14_gram552_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_14_gram553_run0 :=
  box17503_14_gram553_run0_eq

private def box17503_14_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram553_run0 0 0 1 10 (77382656350752) false).map Grid.toRows)
private def box17503_14_gram553_left : Option (Grid 11) := box17503_14_gram553_leftRows.map Grid.ofRows
private theorem box17503_14_gram553_left_eq : splitChild? row17503Orientation.signs box17503_14_gram553_run0 0 0 1 10 (77382656350752) false = box17503_14_gram553_left := by decide +kernel

private def box17503_14_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram553_run0 0 0 1 10 (77382656350752) true).map Grid.toRows)
private def box17503_14_gram553_right : Option (Grid 11) := box17503_14_gram553_rightRows.map Grid.ofRows
private theorem box17503_14_gram553_right_eq : splitChild? row17503Orientation.signs box17503_14_gram553_run0 0 0 1 10 (77382656350752) true = box17503_14_gram553_right := by decide +kernel

private def box17503_14_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram553_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_14_gram554_run0 : Option (Grid 11) := box17503_14_gram554_run0Rows.map Grid.ofRows
private theorem box17503_14_gram554_run0_eq : (box17503_14_gram553_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram554_run0 := by decide +kernel

private theorem box17503_14_gram554_run : box17503_14_gram553_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram554_run0 :=
  box17503_14_gram554_run0_eq

private def box17503_14_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram554_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram554_left : Option (Grid 11) := box17503_14_gram554_leftRows.map Grid.ofRows
private theorem box17503_14_gram554_left_eq : splitChild? row17503Orientation.signs box17503_14_gram554_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram554_left := by decide +kernel

private def box17503_14_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram554_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram554_right : Option (Grid 11) := box17503_14_gram554_rightRows.map Grid.ofRows
private theorem box17503_14_gram554_right_eq : splitChild? row17503Orientation.signs box17503_14_gram554_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram554_right := by decide +kernel

private def box17503_14_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram554_left.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_14_gram555_run0 : Option (Grid 11) := box17503_14_gram555_run0Rows.map Grid.ofRows
private theorem box17503_14_gram555_run0_eq : (box17503_14_gram554_left.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_14_gram555_run0 := by decide +kernel

private theorem box17503_14_gram555_run : box17503_14_gram554_left.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_14_gram555_run0 :=
  box17503_14_gram555_run0_eq

private def box17503_14_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram555_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram555_left : Option (Grid 11) := box17503_14_gram555_leftRows.map Grid.ofRows
private theorem box17503_14_gram555_left_eq : splitChild? row17503Orientation.signs box17503_14_gram555_run0 0 0 1 8 (128795131357800) false = box17503_14_gram555_left := by decide +kernel

private def box17503_14_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram555_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram555_right : Option (Grid 11) := box17503_14_gram555_rightRows.map Grid.ofRows
private theorem box17503_14_gram555_right_eq : splitChild? row17503Orientation.signs box17503_14_gram555_run0 0 0 1 8 (128795131357800) true = box17503_14_gram555_right := by decide +kernel

private def box17503_14_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram555_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_14_gram556_run0 : Option (Grid 11) := box17503_14_gram556_run0Rows.map Grid.ofRows
private theorem box17503_14_gram556_run0_eq : (box17503_14_gram555_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_14_gram556_run0 := by decide +kernel

private theorem box17503_14_gram556_run : box17503_14_gram555_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_14_gram556_run0 :=
  box17503_14_gram556_run0_eq

def box17503_14_gram556 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_14_gram556_checked : box17503_14_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram555_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram556_run (by decide +kernel)

private def box17503_14_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram555_right.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a082a071a8a08787a575a14081a25151a870a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram557_run0 : Option (Grid 11) := box17503_14_gram557_run0Rows.map Grid.ofRows
private theorem box17503_14_gram557_run0_eq : (box17503_14_gram555_right.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a082a071a8a08787a575a14081a25151a870a8918487a3518384a1a381a0818031)) = box17503_14_gram557_run0 := by decide +kernel

private def box17503_14_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram557_run0.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a082a071a8a08787a575a14081a25151a8))).map Grid.toRows)
private def box17503_14_gram557_run8 : Option (Grid 11) := box17503_14_gram557_run8Rows.map Grid.ofRows
private theorem box17503_14_gram557_run8_eq : (box17503_14_gram557_run0.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a082a071a8a08787a575a14081a25151a8)) = box17503_14_gram557_run8 := by decide +kernel

private def box17503_14_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram557_run8.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a0))).map Grid.toRows)
private def box17503_14_gram557_run16 : Option (Grid 11) := box17503_14_gram557_run16Rows.map Grid.ofRows
private theorem box17503_14_gram557_run16_eq : (box17503_14_gram557_run8.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a0)) = box17503_14_gram557_run16 := by decide +kernel

private def box17503_14_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram557_run16.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a285918471837083))).map Grid.toRows)
private def box17503_14_gram557_run24 : Option (Grid 11) := box17503_14_gram557_run24Rows.map Grid.ofRows
private theorem box17503_14_gram557_run24_eq : (box17503_14_gram557_run16.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a285918471837083)) = box17503_14_gram557_run24 := by decide +kernel

private def box17503_14_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram557_run24.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a0))).map Grid.toRows)
private def box17503_14_gram557_run32 : Option (Grid 11) := box17503_14_gram557_run32Rows.map Grid.ofRows
private theorem box17503_14_gram557_run32_eq : (box17503_14_gram557_run24.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a0)) = box17503_14_gram557_run32 := by decide +kernel

private def box17503_14_gram557_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram557_run32.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a1))).map Grid.toRows)
private def box17503_14_gram557_run40 : Option (Grid 11) := box17503_14_gram557_run40Rows.map Grid.ofRows
private theorem box17503_14_gram557_run40_eq : (box17503_14_gram557_run32.bind (run row17503Orientation.signs 8 0x21a921a7a18772969276a28572859184a97474a1)) = box17503_14_gram557_run40 := by decide +kernel

private def box17503_14_gram557_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram557_run40.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_14_gram557_run48 : Option (Grid 11) := box17503_14_gram557_run48Rows.map Grid.ofRows
private theorem box17503_14_gram557_run48_eq : (box17503_14_gram557_run40.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_14_gram557_run48 := by decide +kernel

private theorem box17503_14_gram557_run : box17503_14_gram555_right.bind (run row17503Orientation.signs 50 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a082a071a8a08787a575a14081a25151a870a8918487a3518384a1a381a0818031) = box17503_14_gram557_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a082a071a8a08787a575a14081a25151a870a8918487a3518384a1a381a0818031 box17503_14_gram557_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a082a071a8a08787a575a14081a25151a8 box17503_14_gram557_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a0 box17503_14_gram557_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a285918471837083 box17503_14_gram557_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a0 box17503_14_gram557_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a7a18772969276a28572859184a97474a1 box17503_14_gram557_run40_eq (box17503_14_gram557_run48_eq))))))

def box17503_14_gram557 : Tree 11 := .close 50 0x21a921a7a18772969276a28572859184a97474a192a197817481a871a251873184a082a021a0a9805187a087a2859184718370838173904387a1438140819041873184a082a071a8a08787a575a14081a25151a870a8918487a3518384a1a381a0818031
private theorem box17503_14_gram557_checked : box17503_14_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram555_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram557_run (by decide +kernel)

def box17503_14_gram555 : Tree 11 := .split 3 0x53a8a083a381 1 8 (128795131357800) box17503_14_gram556 box17503_14_gram557
private theorem box17503_14_gram555_checked : box17503_14_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram554_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram555_run box17503_14_gram555_left_eq box17503_14_gram555_right_eq box17503_14_gram556_checked box17503_14_gram557_checked

private theorem box17503_14_gram558_run : box17503_14_gram554_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram554_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram554_right

private def box17503_14_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram554_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram558_left : Option (Grid 11) := box17503_14_gram558_leftRows.map Grid.ofRows
private theorem box17503_14_gram558_left_eq : splitChild? row17503Orientation.signs box17503_14_gram554_right 0 0 1 8 (128795131357800) false = box17503_14_gram558_left := by decide +kernel

private def box17503_14_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram554_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram558_right : Option (Grid 11) := box17503_14_gram558_rightRows.map Grid.ofRows
private theorem box17503_14_gram558_right_eq : splitChild? row17503Orientation.signs box17503_14_gram554_right 0 0 1 8 (128795131357800) true = box17503_14_gram558_right := by decide +kernel

private def box17503_14_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram558_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram559_run0 : Option (Grid 11) := box17503_14_gram559_run0Rows.map Grid.ofRows
private theorem box17503_14_gram559_run0_eq : (box17503_14_gram558_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram559_run0 := by decide +kernel

private theorem box17503_14_gram559_run : box17503_14_gram558_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram559_run0 :=
  box17503_14_gram559_run0_eq

def box17503_14_gram559 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram559_checked : box17503_14_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram558_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram559_run (by decide +kernel)

private def box17503_14_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram558_right.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031))).map Grid.toRows)
private def box17503_14_gram560_run0 : Option (Grid 11) := box17503_14_gram560_run0Rows.map Grid.ofRows
private theorem box17503_14_gram560_run0_eq : (box17503_14_gram558_right.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031)) = box17503_14_gram560_run0 := by decide +kernel

private theorem box17503_14_gram560_run : box17503_14_gram558_right.bind (run row17503Orientation.signs 5 0x807387a187a3a3818031) = box17503_14_gram560_run0 :=
  box17503_14_gram560_run0_eq

def box17503_14_gram560 : Tree 11 := .close 5 0x807387a187a3a3818031
private theorem box17503_14_gram560_checked : box17503_14_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram558_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram560_run (by decide +kernel)

def box17503_14_gram558 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram559 box17503_14_gram560
private theorem box17503_14_gram558_checked : box17503_14_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram554_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram558_run box17503_14_gram558_left_eq box17503_14_gram558_right_eq box17503_14_gram559_checked box17503_14_gram560_checked

def box17503_14_gram554 : Tree 11 := .split 1 0xa371 8 10 (-77382656350752) box17503_14_gram555 box17503_14_gram558
private theorem box17503_14_gram554_checked : box17503_14_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram553_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram554_run box17503_14_gram554_left_eq box17503_14_gram554_right_eq box17503_14_gram555_checked box17503_14_gram558_checked

private def box17503_14_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram553_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_14_gram561_run0 : Option (Grid 11) := box17503_14_gram561_run0Rows.map Grid.ofRows
private theorem box17503_14_gram561_run0_eq : (box17503_14_gram553_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram561_run0 := by decide +kernel

private theorem box17503_14_gram561_run : box17503_14_gram553_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram561_run0 :=
  box17503_14_gram561_run0_eq

private def box17503_14_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram561_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram561_left : Option (Grid 11) := box17503_14_gram561_leftRows.map Grid.ofRows
private theorem box17503_14_gram561_left_eq : splitChild? row17503Orientation.signs box17503_14_gram561_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram561_left := by decide +kernel

private def box17503_14_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram561_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram561_right : Option (Grid 11) := box17503_14_gram561_rightRows.map Grid.ofRows
private theorem box17503_14_gram561_right_eq : splitChild? row17503Orientation.signs box17503_14_gram561_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram561_right := by decide +kernel

private def box17503_14_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram561_left.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381))).map Grid.toRows)
private def box17503_14_gram562_run0 : Option (Grid 11) := box17503_14_gram562_run0Rows.map Grid.ofRows
private theorem box17503_14_gram562_run0_eq : (box17503_14_gram561_left.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381)) = box17503_14_gram562_run0 := by decide +kernel

private theorem box17503_14_gram562_run : box17503_14_gram561_left.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381) = box17503_14_gram562_run0 :=
  box17503_14_gram562_run0_eq

private def box17503_14_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram562_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram562_left : Option (Grid 11) := box17503_14_gram562_leftRows.map Grid.ofRows
private theorem box17503_14_gram562_left_eq : splitChild? row17503Orientation.signs box17503_14_gram562_run0 0 0 1 8 (128795131357800) false = box17503_14_gram562_left := by decide +kernel

private def box17503_14_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram562_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram562_right : Option (Grid 11) := box17503_14_gram562_rightRows.map Grid.ofRows
private theorem box17503_14_gram562_right_eq : splitChild? row17503Orientation.signs box17503_14_gram562_run0 0 0 1 8 (128795131357800) true = box17503_14_gram562_right := by decide +kernel

private def box17503_14_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram562_left.bind (run row17503Orientation.signs 8 0x82a1a28582a1a28582a1a25151a85183a0818031))).map Grid.toRows)
private def box17503_14_gram563_run0 : Option (Grid 11) := box17503_14_gram563_run0Rows.map Grid.ofRows
private theorem box17503_14_gram563_run0_eq : (box17503_14_gram562_left.bind (run row17503Orientation.signs 8 0x82a1a28582a1a28582a1a25151a85183a0818031)) = box17503_14_gram563_run0 := by decide +kernel

private def box17503_14_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram563_run0.bind (run row17503Orientation.signs 2 0x82a1a285))).map Grid.toRows)
private def box17503_14_gram563_run8 : Option (Grid 11) := box17503_14_gram563_run8Rows.map Grid.ofRows
private theorem box17503_14_gram563_run8_eq : (box17503_14_gram563_run0.bind (run row17503Orientation.signs 2 0x82a1a285)) = box17503_14_gram563_run8 := by decide +kernel

private theorem box17503_14_gram563_run : box17503_14_gram562_left.bind (run row17503Orientation.signs 10 0x82a1a28582a1a28582a1a25151a85183a0818031) = box17503_14_gram563_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a1a28582a1a28582a1a25151a85183a0818031 box17503_14_gram563_run0_eq (box17503_14_gram563_run8_eq)

private def box17503_14_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram563_run8 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram563_left : Option (Grid 11) := box17503_14_gram563_leftRows.map Grid.ofRows
private theorem box17503_14_gram563_left_eq : splitChild? row17503Orientation.signs box17503_14_gram563_run8 0 0 1 10 (89710961707705) false = box17503_14_gram563_left := by decide +kernel

private def box17503_14_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram563_run8 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram563_right : Option (Grid 11) := box17503_14_gram563_rightRows.map Grid.ofRows
private theorem box17503_14_gram563_right_eq : splitChild? row17503Orientation.signs box17503_14_gram563_run8 0 0 1 10 (89710961707705) true = box17503_14_gram563_right := by decide +kernel

private def box17503_14_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram563_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_14_gram564_run0 : Option (Grid 11) := box17503_14_gram564_run0Rows.map Grid.ofRows
private theorem box17503_14_gram564_run0_eq : (box17503_14_gram563_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_14_gram564_run0 := by decide +kernel

private theorem box17503_14_gram564_run : box17503_14_gram563_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_14_gram564_run0 :=
  box17503_14_gram564_run0_eq

def box17503_14_gram564 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_14_gram564_checked : box17503_14_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram563_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram564_run (by decide +kernel)

private def box17503_14_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram563_right.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978121a05187a087a28571837083817387a1873182a075a8a285918487a384a1a381a041))).map Grid.toRows)
private def box17503_14_gram565_run0 : Option (Grid 11) := box17503_14_gram565_run0Rows.map Grid.ofRows
private theorem box17503_14_gram565_run0_eq : (box17503_14_gram563_right.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978121a05187a087a28571837083817387a1873182a075a8a285918487a384a1a381a041)) = box17503_14_gram565_run0 := by decide +kernel

private def box17503_14_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram565_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978121a05187a087a28571837083817387a18731))).map Grid.toRows)
private def box17503_14_gram565_run8 : Option (Grid 11) := box17503_14_gram565_run8Rows.map Grid.ofRows
private theorem box17503_14_gram565_run8_eq : (box17503_14_gram565_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a981978121a05187a087a28571837083817387a18731)) = box17503_14_gram565_run8 := by decide +kernel

private def box17503_14_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram565_run8.bind (run row17503Orientation.signs 7 0x9276728575a192a1a981978121a0))).map Grid.toRows)
private def box17503_14_gram565_run16 : Option (Grid 11) := box17503_14_gram565_run16Rows.map Grid.ofRows
private theorem box17503_14_gram565_run16_eq : (box17503_14_gram565_run8.bind (run row17503Orientation.signs 7 0x9276728575a192a1a981978121a0)) = box17503_14_gram565_run16 := by decide +kernel

private theorem box17503_14_gram565_run : box17503_14_gram563_right.bind (run row17503Orientation.signs 23 0x9276728575a192a1a981978121a05187a087a28571837083817387a1873182a075a8a285918487a384a1a381a041) = box17503_14_gram565_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9276728575a192a1a981978121a05187a087a28571837083817387a1873182a075a8a285918487a384a1a381a041 box17503_14_gram565_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9276728575a192a1a981978121a05187a087a28571837083817387a18731 box17503_14_gram565_run8_eq (box17503_14_gram565_run16_eq))

def box17503_14_gram565 : Tree 11 := .close 23 0x9276728575a192a1a981978121a05187a087a28571837083817387a1873182a075a8a285918487a384a1a381a041
private theorem box17503_14_gram565_checked : box17503_14_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram563_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram565_run (by decide +kernel)

def box17503_14_gram563 : Tree 11 := .split 10 0x82a1a28582a1a28582a1a25151a85183a0818031 1 10 (89710961707705) box17503_14_gram564 box17503_14_gram565
private theorem box17503_14_gram563_checked : box17503_14_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram562_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram563_run box17503_14_gram563_left_eq box17503_14_gram563_right_eq box17503_14_gram564_checked box17503_14_gram565_checked

private def box17503_14_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram562_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031))).map Grid.toRows)
private def box17503_14_gram566_run0 : Option (Grid 11) := box17503_14_gram566_run0Rows.map Grid.ofRows
private theorem box17503_14_gram566_run0_eq : (box17503_14_gram562_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031)) = box17503_14_gram566_run0 := by decide +kernel

private theorem box17503_14_gram566_run : box17503_14_gram562_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031) = box17503_14_gram566_run0 :=
  box17503_14_gram566_run0_eq

private def box17503_14_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram566_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram566_left : Option (Grid 11) := box17503_14_gram566_leftRows.map Grid.ofRows
private theorem box17503_14_gram566_left_eq : splitChild? row17503Orientation.signs box17503_14_gram566_run0 0 0 1 10 (89710961707705) false = box17503_14_gram566_left := by decide +kernel

private def box17503_14_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram566_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram566_right : Option (Grid 11) := box17503_14_gram566_rightRows.map Grid.ofRows
private theorem box17503_14_gram566_right_eq : splitChild? row17503Orientation.signs box17503_14_gram566_run0 0 0 1 10 (89710961707705) true = box17503_14_gram566_right := by decide +kernel

private def box17503_14_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram566_left.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a950a851879276a28572859184a97474a19781748184a082a0a0877183708387a175a14081a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram567_run0 : Option (Grid 11) := box17503_14_gram567_run0Rows.map Grid.ofRows
private theorem box17503_14_gram567_run0_eq : (box17503_14_gram566_left.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a950a851879276a28572859184a97474a19781748184a082a0a0877183708387a175a14081a25151a8918487a384a1a381a081)) = box17503_14_gram567_run0 := by decide +kernel

private def box17503_14_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram567_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a950a851879276a28572859184a97474a19781748184a082a0a0877183708387a175a1))).map Grid.toRows)
private def box17503_14_gram567_run8 : Option (Grid 11) := box17503_14_gram567_run8Rows.map Grid.ofRows
private theorem box17503_14_gram567_run8_eq : (box17503_14_gram567_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a950a851879276a28572859184a97474a19781748184a082a0a0877183708387a175a1)) = box17503_14_gram567_run8 := by decide +kernel

private def box17503_14_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram567_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a950a851879276a28572859184a97474a19781))).map Grid.toRows)
private def box17503_14_gram567_run16 : Option (Grid 11) := box17503_14_gram567_run16Rows.map Grid.ofRows
private theorem box17503_14_gram567_run16_eq : (box17503_14_gram567_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0512021a950a851879276a28572859184a97474a19781)) = box17503_14_gram567_run16 := by decide +kernel

private def box17503_14_gram567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram567_run16.bind (run row17503Orientation.signs 6 0xa291a25121a0512021a950a8))).map Grid.toRows)
private def box17503_14_gram567_run24 : Option (Grid 11) := box17503_14_gram567_run24Rows.map Grid.ofRows
private theorem box17503_14_gram567_run24_eq : (box17503_14_gram567_run16.bind (run row17503Orientation.signs 6 0xa291a25121a0512021a950a8)) = box17503_14_gram567_run24 := by decide +kernel

private theorem box17503_14_gram567_run : box17503_14_gram566_left.bind (run row17503Orientation.signs 30 0xa291a25121a0512021a950a851879276a28572859184a97474a19781748184a082a0a0877183708387a175a14081a25151a8918487a384a1a381a081) = box17503_14_gram567_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa291a25121a0512021a950a851879276a28572859184a97474a19781748184a082a0a0877183708387a175a14081a25151a8918487a384a1a381a081 box17503_14_gram567_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a25121a0512021a950a851879276a28572859184a97474a19781748184a082a0a0877183708387a175a1 box17503_14_gram567_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a25121a0512021a950a851879276a28572859184a97474a19781 box17503_14_gram567_run16_eq (box17503_14_gram567_run24_eq)))

def box17503_14_gram567 : Tree 11 := .close 30 0xa291a25121a0512021a950a851879276a28572859184a97474a19781748184a082a0a0877183708387a175a14081a25151a8918487a384a1a381a081
private theorem box17503_14_gram567_checked : box17503_14_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram566_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram567_run (by decide +kernel)

private def box17503_14_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram566_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0a28582a0a087708387a175a14081a25175a851a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_14_gram568_run0 : Option (Grid 11) := box17503_14_gram568_run0Rows.map Grid.ofRows
private theorem box17503_14_gram568_run0_eq : (box17503_14_gram566_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0a28582a0a087708387a175a14081a25175a851a8918487a384a1a381a081a371)) = box17503_14_gram568_run0 := by decide +kernel

private def box17503_14_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram568_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0a28582a0a087708387a175a14081a251))).map Grid.toRows)
private def box17503_14_gram568_run8 : Option (Grid 11) := box17503_14_gram568_run8Rows.map Grid.ofRows
private theorem box17503_14_gram568_run8_eq : (box17503_14_gram568_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0a28582a0a087708387a175a14081a251)) = box17503_14_gram568_run8 := by decide +kernel

private def box17503_14_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram568_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0))).map Grid.toRows)
private def box17503_14_gram568_run16 : Option (Grid 11) := box17503_14_gram568_run16Rows.map Grid.ofRows
private theorem box17503_14_gram568_run16_eq : (box17503_14_gram568_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0)) = box17503_14_gram568_run16 := by decide +kernel

private def box17503_14_gram568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram568_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0))).map Grid.toRows)
private def box17503_14_gram568_run24 : Option (Grid 11) := box17503_14_gram568_run24Rows.map Grid.ofRows
private theorem box17503_14_gram568_run24_eq : (box17503_14_gram568_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0)) = box17503_14_gram568_run24 := by decide +kernel

private def box17503_14_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram568_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285))).map Grid.toRows)
private def box17503_14_gram568_run32 : Option (Grid 11) := box17503_14_gram568_run32Rows.map Grid.ofRows
private theorem box17503_14_gram568_run32_eq : (box17503_14_gram568_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285)) = box17503_14_gram568_run32 := by decide +kernel

private theorem box17503_14_gram568_run : box17503_14_gram566_right.bind (run row17503Orientation.signs 40 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0a28582a0a087708387a175a14081a25175a851a8918487a384a1a381a081a371) = box17503_14_gram568_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0a28582a0a087708387a175a14081a25175a851a8918487a384a1a381a081a371 box17503_14_gram568_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0a28582a0a087708387a175a14081a251 box17503_14_gram568_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0 box17503_14_gram568_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0 box17503_14_gram568_run24_eq (box17503_14_gram568_run32_eq))))

def box17503_14_gram568 : Tree 11 := .close 40 0xa94292a142a1a92121a042989276a28591a292a172a182a021a09276a28582a0a28572859184a981978184a082a042a0a28582a0a087708387a175a14081a25175a851a8918487a384a1a381a081a371
private theorem box17503_14_gram568_checked : box17503_14_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram566_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram568_run (by decide +kernel)

def box17503_14_gram566 : Tree 11 := .split 4 0x518353a8a3818031 1 10 (89710961707705) box17503_14_gram567 box17503_14_gram568
private theorem box17503_14_gram566_checked : box17503_14_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram562_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram566_run box17503_14_gram566_left_eq box17503_14_gram566_right_eq box17503_14_gram567_checked box17503_14_gram568_checked

def box17503_14_gram562 : Tree 11 := .split 5 0xa041408153a884a1a381 1 8 (128795131357800) box17503_14_gram563 box17503_14_gram566
private theorem box17503_14_gram562_checked : box17503_14_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram561_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram562_run box17503_14_gram562_left_eq box17503_14_gram562_right_eq box17503_14_gram563_checked box17503_14_gram566_checked

private def box17503_14_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram561_right.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_14_gram569_run0 : Option (Grid 11) := box17503_14_gram569_run0Rows.map Grid.ofRows
private theorem box17503_14_gram569_run0_eq : (box17503_14_gram561_right.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_14_gram569_run0 := by decide +kernel

private theorem box17503_14_gram569_run : box17503_14_gram561_right.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_14_gram569_run0 :=
  box17503_14_gram569_run0_eq

private def box17503_14_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram569_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram569_left : Option (Grid 11) := box17503_14_gram569_leftRows.map Grid.ofRows
private theorem box17503_14_gram569_left_eq : splitChild? row17503Orientation.signs box17503_14_gram569_run0 0 0 1 8 (128795131357800) false = box17503_14_gram569_left := by decide +kernel

private def box17503_14_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram569_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram569_right : Option (Grid 11) := box17503_14_gram569_rightRows.map Grid.ofRows
private theorem box17503_14_gram569_right_eq : splitChild? row17503Orientation.signs box17503_14_gram569_run0 0 0 1 8 (128795131357800) true = box17503_14_gram569_right := by decide +kernel

private def box17503_14_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram569_left.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_14_gram570_run0 : Option (Grid 11) := box17503_14_gram570_run0Rows.map Grid.ofRows
private theorem box17503_14_gram570_run0_eq : (box17503_14_gram569_left.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_14_gram570_run0 := by decide +kernel

private theorem box17503_14_gram570_run : box17503_14_gram569_left.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_14_gram570_run0 :=
  box17503_14_gram570_run0_eq

private def box17503_14_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram570_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram570_left : Option (Grid 11) := box17503_14_gram570_leftRows.map Grid.ofRows
private theorem box17503_14_gram570_left_eq : splitChild? row17503Orientation.signs box17503_14_gram570_run0 0 0 1 10 (89710961707705) false = box17503_14_gram570_left := by decide +kernel

private def box17503_14_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram570_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram570_right : Option (Grid 11) := box17503_14_gram570_rightRows.map Grid.ofRows
private theorem box17503_14_gram570_right_eq : splitChild? row17503Orientation.signs box17503_14_gram570_run0 0 0 1 10 (89710961707705) true = box17503_14_gram570_right := by decide +kernel

private def box17503_14_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram570_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_14_gram571_run0 : Option (Grid 11) := box17503_14_gram571_run0Rows.map Grid.ofRows
private theorem box17503_14_gram571_run0_eq : (box17503_14_gram570_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_14_gram571_run0 := by decide +kernel

private theorem box17503_14_gram571_run : box17503_14_gram570_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_14_gram571_run0 :=
  box17503_14_gram571_run0_eq

def box17503_14_gram571 : Tree 11 := .close 1 0x87a1
private theorem box17503_14_gram571_checked : box17503_14_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram570_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram571_run (by decide +kernel)

private def box17503_14_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram570_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_14_gram572_run0 : Option (Grid 11) := box17503_14_gram572_run0Rows.map Grid.ofRows
private theorem box17503_14_gram572_run0_eq : (box17503_14_gram570_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_14_gram572_run0 := by decide +kernel

private theorem box17503_14_gram572_run : box17503_14_gram570_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_14_gram572_run0 :=
  box17503_14_gram572_run0_eq

def box17503_14_gram572 : Tree 11 := .close 2 0x817387a1
private theorem box17503_14_gram572_checked : box17503_14_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram570_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram572_run (by decide +kernel)

def box17503_14_gram570 : Tree 11 := .split 2 0x87a3a381 1 10 (89710961707705) box17503_14_gram571 box17503_14_gram572
private theorem box17503_14_gram570_checked : box17503_14_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram569_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram570_run box17503_14_gram570_left_eq box17503_14_gram570_right_eq box17503_14_gram571_checked box17503_14_gram572_checked

private def box17503_14_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram569_right.bind (run row17503Orientation.signs 3 0x5183a0818031))).map Grid.toRows)
private def box17503_14_gram573_run0 : Option (Grid 11) := box17503_14_gram573_run0Rows.map Grid.ofRows
private theorem box17503_14_gram573_run0_eq : (box17503_14_gram569_right.bind (run row17503Orientation.signs 3 0x5183a0818031)) = box17503_14_gram573_run0 := by decide +kernel

private theorem box17503_14_gram573_run : box17503_14_gram569_right.bind (run row17503Orientation.signs 3 0x5183a0818031) = box17503_14_gram573_run0 :=
  box17503_14_gram573_run0_eq

private def box17503_14_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram573_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram573_left : Option (Grid 11) := box17503_14_gram573_leftRows.map Grid.ofRows
private theorem box17503_14_gram573_left_eq : splitChild? row17503Orientation.signs box17503_14_gram573_run0 0 0 1 10 (89710961707705) false = box17503_14_gram573_left := by decide +kernel

private def box17503_14_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram573_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram573_right : Option (Grid 11) := box17503_14_gram573_rightRows.map Grid.ofRows
private theorem box17503_14_gram573_right_eq : splitChild? row17503Orientation.signs box17503_14_gram573_run0 0 0 1 10 (89710961707705) true = box17503_14_gram573_right := by decide +kernel

private def box17503_14_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram573_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_14_gram574_run0 : Option (Grid 11) := box17503_14_gram574_run0Rows.map Grid.ofRows
private theorem box17503_14_gram574_run0_eq : (box17503_14_gram573_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_14_gram574_run0 := by decide +kernel

private theorem box17503_14_gram574_run : box17503_14_gram573_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_14_gram574_run0 :=
  box17503_14_gram574_run0_eq

def box17503_14_gram574 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_14_gram574_checked : box17503_14_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram573_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram574_run (by decide +kernel)

private def box17503_14_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram573_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a197817481873184a082a075a85187a0877183708387a175a1a25151a8918487a384a140a1a381))).map Grid.toRows)
private def box17503_14_gram575_run0 : Option (Grid 11) := box17503_14_gram575_run0Rows.map Grid.ofRows
private theorem box17503_14_gram575_run0_eq : (box17503_14_gram573_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a197817481873184a082a075a85187a0877183708387a175a1a25151a8918487a384a140a1a381)) = box17503_14_gram575_run0 := by decide +kernel

private def box17503_14_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram575_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a197817481873184a082a075a85187a0877183708387a1))).map Grid.toRows)
private def box17503_14_gram575_run8 : Option (Grid 11) := box17503_14_gram575_run8Rows.map Grid.ofRows
private theorem box17503_14_gram575_run8_eq : (box17503_14_gram575_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a197817481873184a082a075a85187a0877183708387a1)) = box17503_14_gram575_run8 := by decide +kernel

private def box17503_14_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram575_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a1978174818731))).map Grid.toRows)
private def box17503_14_gram575_run16 : Option (Grid 11) := box17503_14_gram575_run16Rows.map Grid.ofRows
private theorem box17503_14_gram575_run16_eq : (box17503_14_gram575_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a174a1978174818731)) = box17503_14_gram575_run16 := by decide +kernel

private def box17503_14_gram575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram575_run16.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285))).map Grid.toRows)
private def box17503_14_gram575_run24 : Option (Grid 11) := box17503_14_gram575_run24Rows.map Grid.ofRows
private theorem box17503_14_gram575_run24_eq : (box17503_14_gram575_run16.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285)) = box17503_14_gram575_run24 := by decide +kernel

private theorem box17503_14_gram575_run : box17503_14_gram573_right.bind (run row17503Orientation.signs 29 0xa21021a9a0879276a28572859184a97475a174a197817481873184a082a075a85187a0877183708387a175a1a25151a8918487a384a140a1a381) = box17503_14_gram575_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a9a0879276a28572859184a97475a174a197817481873184a082a075a85187a0877183708387a175a1a25151a8918487a384a140a1a381 box17503_14_gram575_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a9a0879276a28572859184a97475a174a197817481873184a082a075a85187a0877183708387a1 box17503_14_gram575_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9a0879276a28572859184a97475a174a1978174818731 box17503_14_gram575_run16_eq (box17503_14_gram575_run24_eq)))

def box17503_14_gram575 : Tree 11 := .close 29 0xa21021a9a0879276a28572859184a97475a174a197817481873184a082a075a85187a0877183708387a175a1a25151a8918487a384a140a1a381
private theorem box17503_14_gram575_checked : box17503_14_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram573_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram575_run (by decide +kernel)

def box17503_14_gram573 : Tree 11 := .split 3 0x5183a0818031 1 10 (89710961707705) box17503_14_gram574 box17503_14_gram575
private theorem box17503_14_gram573_checked : box17503_14_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram569_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram573_run box17503_14_gram573_left_eq box17503_14_gram573_right_eq box17503_14_gram574_checked box17503_14_gram575_checked

def box17503_14_gram569 : Tree 11 := .split 3 0x53a8a083a381 1 8 (128795131357800) box17503_14_gram570 box17503_14_gram573
private theorem box17503_14_gram569_checked : box17503_14_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram561_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram569_run box17503_14_gram569_left_eq box17503_14_gram569_right_eq box17503_14_gram570_checked box17503_14_gram573_checked

def box17503_14_gram561 : Tree 11 := .split 1 0xa371 8 10 (-77382656350752) box17503_14_gram562 box17503_14_gram569
private theorem box17503_14_gram561_checked : box17503_14_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram553_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram561_run box17503_14_gram561_left_eq box17503_14_gram561_right_eq box17503_14_gram562_checked box17503_14_gram569_checked

def box17503_14_gram553 : Tree 11 := .split 2 0x40314381 1 10 (77382656350752) box17503_14_gram554 box17503_14_gram561
theorem box17503_14_gram553_checked : box17503_14_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram552_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram553_run box17503_14_gram553_left_eq box17503_14_gram553_right_eq box17503_14_gram554_checked box17503_14_gram561_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
