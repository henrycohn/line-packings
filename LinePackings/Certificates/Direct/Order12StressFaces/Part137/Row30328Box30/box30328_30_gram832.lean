module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram770_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_30_gram832_run0 : Option (Grid 12) := box30328_30_gram832_run0Rows.map Grid.ofRows
private theorem box30328_30_gram832_run0_eq : (box30328_30_gram770_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_30_gram832_run0 := by decide +kernel

private theorem box30328_30_gram832_run : box30328_30_gram770_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_30_gram832_run0 :=
  box30328_30_gram832_run0_eq

private def box30328_30_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram832_run0 0 0 0 5 (164604697760379) false).map Grid.toRows)
private def box30328_30_gram832_left : Option (Grid 12) := box30328_30_gram832_leftRows.map Grid.ofRows
private theorem box30328_30_gram832_left_eq : splitChild? row30328Orientation.signs box30328_30_gram832_run0 0 0 0 5 (164604697760379) false = box30328_30_gram832_left := by decide +kernel

private def box30328_30_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram832_run0 0 0 0 5 (164604697760379) true).map Grid.toRows)
private def box30328_30_gram832_right : Option (Grid 12) := box30328_30_gram832_rightRows.map Grid.ofRows
private theorem box30328_30_gram832_right_eq : splitChild? row30328Orientation.signs box30328_30_gram832_run0 0 0 0 5 (164604697760379) true = box30328_30_gram832_right := by decide +kernel

private theorem box30328_30_gram833_run : box30328_30_gram832_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram832_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram832_left

private def box30328_30_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram832_left 0 0 0 7 (164604697760379) false).map Grid.toRows)
private def box30328_30_gram833_left : Option (Grid 12) := box30328_30_gram833_leftRows.map Grid.ofRows
private theorem box30328_30_gram833_left_eq : splitChild? row30328Orientation.signs box30328_30_gram832_left 0 0 0 7 (164604697760379) false = box30328_30_gram833_left := by decide +kernel

private def box30328_30_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram832_left 0 0 0 7 (164604697760379) true).map Grid.toRows)
private def box30328_30_gram833_right : Option (Grid 12) := box30328_30_gram833_rightRows.map Grid.ofRows
private theorem box30328_30_gram833_right_eq : splitChild? row30328Orientation.signs box30328_30_gram832_left 0 0 0 7 (164604697760379) true = box30328_30_gram833_right := by decide +kernel

private theorem box30328_30_gram834_run : box30328_30_gram833_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram833_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram833_left

private def box30328_30_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram833_left 0 0 5 7 (-93275503996543) false).map Grid.toRows)
private def box30328_30_gram834_left : Option (Grid 12) := box30328_30_gram834_leftRows.map Grid.ofRows
private theorem box30328_30_gram834_left_eq : splitChild? row30328Orientation.signs box30328_30_gram833_left 0 0 5 7 (-93275503996543) false = box30328_30_gram834_left := by decide +kernel

private def box30328_30_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram833_left 0 0 5 7 (-93275503996543) true).map Grid.toRows)
private def box30328_30_gram834_right : Option (Grid 12) := box30328_30_gram834_rightRows.map Grid.ofRows
private theorem box30328_30_gram834_right_eq : splitChild? row30328Orientation.signs box30328_30_gram833_left 0 0 5 7 (-93275503996543) true = box30328_30_gram834_right := by decide +kernel

private def box30328_30_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram834_left.bind (run row30328Orientation.signs 8 0x807382b68675876565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_30_gram835_run0 : Option (Grid 12) := box30328_30_gram835_run0Rows.map Grid.ofRows
private theorem box30328_30_gram835_run0_eq : (box30328_30_gram834_left.bind (run row30328Orientation.signs 8 0x807382b68675876565b7b3a7b2a6ba75)) = box30328_30_gram835_run0 := by decide +kernel

private theorem box30328_30_gram835_run : box30328_30_gram834_left.bind (run row30328Orientation.signs 8 0x807382b68675876565b7b3a7b2a6ba75) = box30328_30_gram835_run0 :=
  box30328_30_gram835_run0_eq

private def box30328_30_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram835_run0 0 0 0 5 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram835_left : Option (Grid 12) := box30328_30_gram835_leftRows.map Grid.ofRows
private theorem box30328_30_gram835_left_eq : splitChild? row30328Orientation.signs box30328_30_gram835_run0 0 0 0 5 (142149976792583) false = box30328_30_gram835_left := by decide +kernel

private def box30328_30_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram835_run0 0 0 0 5 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram835_right : Option (Grid 12) := box30328_30_gram835_rightRows.map Grid.ofRows
private theorem box30328_30_gram835_right_eq : splitChild? row30328Orientation.signs box30328_30_gram835_run0 0 0 0 5 (142149976792583) true = box30328_30_gram835_right := by decide +kernel

private def box30328_30_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram835_left.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_30_gram836_run0 : Option (Grid 12) := box30328_30_gram836_run0Rows.map Grid.ofRows
private theorem box30328_30_gram836_run0_eq : (box30328_30_gram835_left.bind (run row30328Orientation.signs 1 0xb052)) = box30328_30_gram836_run0 := by decide +kernel

private theorem box30328_30_gram836_run : box30328_30_gram835_left.bind (run row30328Orientation.signs 1 0xb052) = box30328_30_gram836_run0 :=
  box30328_30_gram836_run0_eq

private def box30328_30_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram836_run0 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram836_left : Option (Grid 12) := box30328_30_gram836_leftRows.map Grid.ofRows
private theorem box30328_30_gram836_left_eq : splitChild? row30328Orientation.signs box30328_30_gram836_run0 0 0 0 7 (142149976792583) false = box30328_30_gram836_left := by decide +kernel

private def box30328_30_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram836_run0 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram836_right : Option (Grid 12) := box30328_30_gram836_rightRows.map Grid.ofRows
private theorem box30328_30_gram836_right_eq : splitChild? row30328Orientation.signs box30328_30_gram836_run0 0 0 0 7 (142149976792583) true = box30328_30_gram836_right := by decide +kernel

private def box30328_30_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram836_left.bind (run row30328Orientation.signs 21 0x60535362635260526532327063b853b76587b387728587308052825082b6867587308052825082303270))).map Grid.toRows)
private def box30328_30_gram837_run0 : Option (Grid 12) := box30328_30_gram837_run0Rows.map Grid.ofRows
private theorem box30328_30_gram837_run0_eq : (box30328_30_gram836_left.bind (run row30328Orientation.signs 21 0x60535362635260526532327063b853b76587b387728587308052825082b6867587308052825082303270)) = box30328_30_gram837_run0 := by decide +kernel

private theorem box30328_30_gram837_run : box30328_30_gram836_left.bind (run row30328Orientation.signs 21 0x60535362635260526532327063b853b76587b387728587308052825082b6867587308052825082303270) = box30328_30_gram837_run0 :=
  box30328_30_gram837_run0_eq

def box30328_30_gram837 : Tree 12 := .close 21 0x60535362635260526532327063b853b76587b387728587308052825082b6867587308052825082303270
private theorem box30328_30_gram837_checked : box30328_30_gram837.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram836_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram837_run (by decide +kernel)

private def box30328_30_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram836_right.bind (run row30328Orientation.signs 32 0x658086508520652060b865878276b083805286b086a0a830873082b672a6b3a58073a672a372a07260728052a8b0865082508230532053a7b0a782b672a686758765a0738073a6726572a372a072607232707230))).map Grid.toRows)
private def box30328_30_gram838_run0 : Option (Grid 12) := box30328_30_gram838_run0Rows.map Grid.ofRows
private theorem box30328_30_gram838_run0_eq : (box30328_30_gram836_right.bind (run row30328Orientation.signs 32 0x658086508520652060b865878276b083805286b086a0a830873082b672a6b3a58073a672a372a07260728052a8b0865082508230532053a7b0a782b672a686758765a0738073a6726572a372a072607232707230)) = box30328_30_gram838_run0 := by decide +kernel

private def box30328_30_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram838_run0.bind (run row30328Orientation.signs 10 0x658086508520652060b865878276b083805286b0))).map Grid.toRows)
private def box30328_30_gram838_run32 : Option (Grid 12) := box30328_30_gram838_run32Rows.map Grid.ofRows
private theorem box30328_30_gram838_run32_eq : (box30328_30_gram838_run0.bind (run row30328Orientation.signs 10 0x658086508520652060b865878276b083805286b0)) = box30328_30_gram838_run32 := by decide +kernel

private theorem box30328_30_gram838_run : box30328_30_gram836_right.bind (run row30328Orientation.signs 42 0x658086508520652060b865878276b083805286b086a0a830873082b672a6b3a58073a672a372a07260728052a8b0865082508230532053a7b0a782b672a686758765a0738073a6726572a372a072607232707230) = box30328_30_gram838_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x658086508520652060b865878276b083805286b086a0a830873082b672a6b3a58073a672a372a07260728052a8b0865082508230532053a7b0a782b672a686758765a0738073a6726572a372a072607232707230 box30328_30_gram838_run0_eq (box30328_30_gram838_run32_eq)

def box30328_30_gram838 : Tree 12 := .close 42 0x658086508520652060b865878276b083805286b086a0a830873082b672a6b3a58073a672a372a07260728052a8b0865082508230532053a7b0a782b672a686758765a0738073a6726572a372a072607232707230
private theorem box30328_30_gram838_checked : box30328_30_gram838.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram836_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram838_run (by decide +kernel)

def box30328_30_gram836 : Tree 12 := .split 1 0xb052 0 7 (142149976792583) box30328_30_gram837 box30328_30_gram838
private theorem box30328_30_gram836_checked : box30328_30_gram836.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram835_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram836_run box30328_30_gram836_left_eq box30328_30_gram836_right_eq box30328_30_gram837_checked box30328_30_gram838_checked

private def box30328_30_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram835_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_30_gram839_run0 : Option (Grid 12) := box30328_30_gram839_run0Rows.map Grid.ofRows
private theorem box30328_30_gram839_run0_eq : (box30328_30_gram835_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_30_gram839_run0 := by decide +kernel

private theorem box30328_30_gram839_run : box30328_30_gram835_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_30_gram839_run0 :=
  box30328_30_gram839_run0_eq

private def box30328_30_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram839_run0 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram839_left : Option (Grid 12) := box30328_30_gram839_leftRows.map Grid.ofRows
private theorem box30328_30_gram839_left_eq : splitChild? row30328Orientation.signs box30328_30_gram839_run0 0 0 0 7 (142149976792583) false = box30328_30_gram839_left := by decide +kernel

private def box30328_30_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram839_run0 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram839_right : Option (Grid 12) := box30328_30_gram839_rightRows.map Grid.ofRows
private theorem box30328_30_gram839_right_eq : splitChild? row30328Orientation.signs box30328_30_gram839_run0 0 0 0 7 (142149976792583) true = box30328_30_gram839_right := by decide +kernel

private def box30328_30_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram839_left.bind (run row30328Orientation.signs 11 0x7063605263b86587b387873080528250823063723270))).map Grid.toRows)
private def box30328_30_gram840_run0 : Option (Grid 12) := box30328_30_gram840_run0Rows.map Grid.ofRows
private theorem box30328_30_gram840_run0_eq : (box30328_30_gram839_left.bind (run row30328Orientation.signs 11 0x7063605263b86587b387873080528250823063723270)) = box30328_30_gram840_run0 := by decide +kernel

private theorem box30328_30_gram840_run : box30328_30_gram839_left.bind (run row30328Orientation.signs 11 0x7063605263b86587b387873080528250823063723270) = box30328_30_gram840_run0 :=
  box30328_30_gram840_run0_eq

def box30328_30_gram840 : Tree 12 := .close 11 0x7063605263b86587b387873080528250823063723270
private theorem box30328_30_gram840_checked : box30328_30_gram840.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram839_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram840_run (by decide +kernel)

private def box30328_30_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram839_right.bind (run row30328Orientation.signs 21 0x827676858675876582508730652060b8b0528052605286508250b2a672a682738073a672657232707230))).map Grid.toRows)
private def box30328_30_gram841_run0 : Option (Grid 12) := box30328_30_gram841_run0Rows.map Grid.ofRows
private theorem box30328_30_gram841_run0_eq : (box30328_30_gram839_right.bind (run row30328Orientation.signs 21 0x827676858675876582508730652060b8b0528052605286508250b2a672a682738073a672657232707230)) = box30328_30_gram841_run0 := by decide +kernel

private theorem box30328_30_gram841_run : box30328_30_gram839_right.bind (run row30328Orientation.signs 21 0x827676858675876582508730652060b8b0528052605286508250b2a672a682738073a672657232707230) = box30328_30_gram841_run0 :=
  box30328_30_gram841_run0_eq

def box30328_30_gram841 : Tree 12 := .close 21 0x827676858675876582508730652060b8b0528052605286508250b2a672a682738073a672657232707230
private theorem box30328_30_gram841_checked : box30328_30_gram841.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram839_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram841_run (by decide +kernel)

def box30328_30_gram839 : Tree 12 := .split 3 0x82b686506052 0 7 (142149976792583) box30328_30_gram840 box30328_30_gram841
private theorem box30328_30_gram839_checked : box30328_30_gram839.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram835_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram839_run box30328_30_gram839_left_eq box30328_30_gram839_right_eq box30328_30_gram840_checked box30328_30_gram841_checked

def box30328_30_gram835 : Tree 12 := .split 8 0x807382b68675876565b7b3a7b2a6ba75 0 5 (142149976792583) box30328_30_gram836 box30328_30_gram839
private theorem box30328_30_gram835_checked : box30328_30_gram835.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram834_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram835_run box30328_30_gram835_left_eq box30328_30_gram835_right_eq box30328_30_gram836_checked box30328_30_gram839_checked

private def box30328_30_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram834_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_30_gram842_run0 : Option (Grid 12) := box30328_30_gram842_run0Rows.map Grid.ofRows
private theorem box30328_30_gram842_run0_eq : (box30328_30_gram834_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_30_gram842_run0 := by decide +kernel

private theorem box30328_30_gram842_run : box30328_30_gram834_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_30_gram842_run0 :=
  box30328_30_gram842_run0_eq

def box30328_30_gram842 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_30_gram842_checked : box30328_30_gram842.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram834_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram842_run (by decide +kernel)

def box30328_30_gram834 : Tree 12 := .split 0 0x0 5 7 (-93275503996543) box30328_30_gram835 box30328_30_gram842
private theorem box30328_30_gram834_checked : box30328_30_gram834.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram833_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram834_run box30328_30_gram834_left_eq box30328_30_gram834_right_eq box30328_30_gram835_checked box30328_30_gram842_checked

private def box30328_30_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram833_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_30_gram843_run0 : Option (Grid 12) := box30328_30_gram843_run0Rows.map Grid.ofRows
private theorem box30328_30_gram843_run0_eq : (box30328_30_gram833_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_30_gram843_run0 := by decide +kernel

private theorem box30328_30_gram843_run : box30328_30_gram833_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_30_gram843_run0 :=
  box30328_30_gram843_run0_eq

def box30328_30_gram843 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_30_gram843_checked : box30328_30_gram843.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram833_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram843_run (by decide +kernel)

def box30328_30_gram833 : Tree 12 := .split 0 0x0 0 7 (164604697760379) box30328_30_gram834 box30328_30_gram843
private theorem box30328_30_gram833_checked : box30328_30_gram833.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram832_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram833_run box30328_30_gram833_left_eq box30328_30_gram833_right_eq box30328_30_gram834_checked box30328_30_gram843_checked

private def box30328_30_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram832_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052))).map Grid.toRows)
private def box30328_30_gram844_run0 : Option (Grid 12) := box30328_30_gram844_run0Rows.map Grid.ofRows
private theorem box30328_30_gram844_run0_eq : (box30328_30_gram832_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052)) = box30328_30_gram844_run0 := by decide +kernel

private theorem box30328_30_gram844_run : box30328_30_gram832_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052) = box30328_30_gram844_run0 :=
  box30328_30_gram844_run0_eq

private def box30328_30_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram844_run0 0 0 0 7 (158896576740971) false).map Grid.toRows)
private def box30328_30_gram844_left : Option (Grid 12) := box30328_30_gram844_leftRows.map Grid.ofRows
private theorem box30328_30_gram844_left_eq : splitChild? row30328Orientation.signs box30328_30_gram844_run0 0 0 0 7 (158896576740971) false = box30328_30_gram844_left := by decide +kernel

private def box30328_30_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram844_run0 0 0 0 7 (158896576740971) true).map Grid.toRows)
private def box30328_30_gram844_right : Option (Grid 12) := box30328_30_gram844_rightRows.map Grid.ofRows
private theorem box30328_30_gram844_right_eq : splitChild? row30328Orientation.signs box30328_30_gram844_run0 0 0 0 7 (158896576740971) true = box30328_30_gram844_right := by decide +kernel

private def box30328_30_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram844_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_30_gram845_run0 : Option (Grid 12) := box30328_30_gram845_run0Rows.map Grid.ofRows
private theorem box30328_30_gram845_run0_eq : (box30328_30_gram844_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_30_gram845_run0 := by decide +kernel

private theorem box30328_30_gram845_run : box30328_30_gram844_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_30_gram845_run0 :=
  box30328_30_gram845_run0_eq

private def box30328_30_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram845_run0 0 0 5 7 (-93275503996543) false).map Grid.toRows)
private def box30328_30_gram845_left : Option (Grid 12) := box30328_30_gram845_leftRows.map Grid.ofRows
private theorem box30328_30_gram845_left_eq : splitChild? row30328Orientation.signs box30328_30_gram845_run0 0 0 5 7 (-93275503996543) false = box30328_30_gram845_left := by decide +kernel

private def box30328_30_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram845_run0 0 0 5 7 (-93275503996543) true).map Grid.toRows)
private def box30328_30_gram845_right : Option (Grid 12) := box30328_30_gram845_rightRows.map Grid.ofRows
private theorem box30328_30_gram845_right_eq : splitChild? row30328Orientation.signs box30328_30_gram845_run0 0 0 5 7 (-93275503996543) true = box30328_30_gram845_right := by decide +kernel

private def box30328_30_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram845_left.bind (run row30328Orientation.signs 13 0x8073a2b5876563726052a8b765b7b3a782b6b2a6ba7586758765))).map Grid.toRows)
private def box30328_30_gram846_run0 : Option (Grid 12) := box30328_30_gram846_run0Rows.map Grid.ofRows
private theorem box30328_30_gram846_run0_eq : (box30328_30_gram845_left.bind (run row30328Orientation.signs 13 0x8073a2b5876563726052a8b765b7b3a782b6b2a6ba7586758765)) = box30328_30_gram846_run0 := by decide +kernel

private theorem box30328_30_gram846_run : box30328_30_gram845_left.bind (run row30328Orientation.signs 13 0x8073a2b5876563726052a8b765b7b3a782b6b2a6ba7586758765) = box30328_30_gram846_run0 :=
  box30328_30_gram846_run0_eq

private def box30328_30_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram846_run0 0 0 0 5 (187059418728175) false).map Grid.toRows)
private def box30328_30_gram846_left : Option (Grid 12) := box30328_30_gram846_leftRows.map Grid.ofRows
private theorem box30328_30_gram846_left_eq : splitChild? row30328Orientation.signs box30328_30_gram846_run0 0 0 0 5 (187059418728175) false = box30328_30_gram846_left := by decide +kernel

private def box30328_30_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram846_run0 0 0 0 5 (187059418728175) true).map Grid.toRows)
private def box30328_30_gram846_right : Option (Grid 12) := box30328_30_gram846_rightRows.map Grid.ofRows
private theorem box30328_30_gram846_right_eq : splitChild? row30328Orientation.signs box30328_30_gram846_run0 0 0 0 5 (187059418728175) true = box30328_30_gram846_right := by decide +kernel

private def box30328_30_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram846_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_30_gram847_run0 : Option (Grid 12) := box30328_30_gram847_run0Rows.map Grid.ofRows
private theorem box30328_30_gram847_run0_eq : (box30328_30_gram846_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_30_gram847_run0 := by decide +kernel

private theorem box30328_30_gram847_run : box30328_30_gram846_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_30_gram847_run0 :=
  box30328_30_gram847_run0_eq

private def box30328_30_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram847_run0 0 0 0 7 (139295916282879) false).map Grid.toRows)
private def box30328_30_gram847_left : Option (Grid 12) := box30328_30_gram847_leftRows.map Grid.ofRows
private theorem box30328_30_gram847_left_eq : splitChild? row30328Orientation.signs box30328_30_gram847_run0 0 0 0 7 (139295916282879) false = box30328_30_gram847_left := by decide +kernel

private def box30328_30_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram847_run0 0 0 0 7 (139295916282879) true).map Grid.toRows)
private def box30328_30_gram847_right : Option (Grid 12) := box30328_30_gram847_rightRows.map Grid.ofRows
private theorem box30328_30_gram847_right_eq : splitChild? row30328Orientation.signs box30328_30_gram847_run0 0 0 0 7 (139295916282879) true = box30328_30_gram847_right := by decide +kernel

private def box30328_30_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram847_left.bind (run row30328Orientation.signs 25 0x80767685867587656052873065206587607380528250873063b882b6b376867380528250823063b882b6b376867063703270))).map Grid.toRows)
private def box30328_30_gram848_run0 : Option (Grid 12) := box30328_30_gram848_run0Rows.map Grid.ofRows
private theorem box30328_30_gram848_run0_eq : (box30328_30_gram847_left.bind (run row30328Orientation.signs 25 0x80767685867587656052873065206587607380528250873063b882b6b376867380528250823063b882b6b376867063703270)) = box30328_30_gram848_run0 := by decide +kernel

private theorem box30328_30_gram848_run : box30328_30_gram847_left.bind (run row30328Orientation.signs 25 0x80767685867587656052873065206587607380528250873063b882b6b376867380528250823063b882b6b376867063703270) = box30328_30_gram848_run0 :=
  box30328_30_gram848_run0_eq

def box30328_30_gram848 : Tree 12 := .close 25 0x80767685867587656052873065206587607380528250873063b882b6b376867380528250823063b882b6b376867063703270
private theorem box30328_30_gram848_checked : box30328_30_gram848.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram847_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram848_run (by decide +kernel)

private def box30328_30_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram847_right.bind (run row30328Orientation.signs 19 0x8073805287a0a860a850a83082b6a3728052605286a065a082508273a0738073a67232707230))).map Grid.toRows)
private def box30328_30_gram849_run0 : Option (Grid 12) := box30328_30_gram849_run0Rows.map Grid.ofRows
private theorem box30328_30_gram849_run0_eq : (box30328_30_gram847_right.bind (run row30328Orientation.signs 19 0x8073805287a0a860a850a83082b6a3728052605286a065a082508273a0738073a67232707230)) = box30328_30_gram849_run0 := by decide +kernel

private theorem box30328_30_gram849_run : box30328_30_gram847_right.bind (run row30328Orientation.signs 19 0x8073805287a0a860a850a83082b6a3728052605286a065a082508273a0738073a67232707230) = box30328_30_gram849_run0 :=
  box30328_30_gram849_run0_eq

def box30328_30_gram849 : Tree 12 := .close 19 0x8073805287a0a860a850a83082b6a3728052605286a065a082508273a0738073a67232707230
private theorem box30328_30_gram849_checked : box30328_30_gram849.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram847_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram849_run (by decide +kernel)

def box30328_30_gram847 : Tree 12 := .split 1 0x6052 0 7 (139295916282879) box30328_30_gram848 box30328_30_gram849
private theorem box30328_30_gram847_checked : box30328_30_gram847.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram846_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram847_run box30328_30_gram847_left_eq box30328_30_gram847_right_eq box30328_30_gram848_checked box30328_30_gram849_checked

private def box30328_30_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram846_right.bind (run row30328Orientation.signs 32 0x72b6b286728682767685728586758765658282a0a86087308520a8b782b6a2b5867587658073a0528052605265a082a0ba60a860a8508730a8b782b6a2b587658073a672a0528052605286a065a082a0ba60a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0a052b051))).map Grid.toRows)
private def box30328_30_gram850_run0 : Option (Grid 12) := box30328_30_gram850_run0Rows.map Grid.ofRows
private theorem box30328_30_gram850_run0_eq : (box30328_30_gram846_right.bind (run row30328Orientation.signs 32 0x72b6b286728682767685728586758765658282a0a86087308520a8b782b6a2b5867587658073a0528052605265a082a0ba60a860a8508730a8b782b6a2b587658073a672a0528052605286a065a082a0ba60a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0a052b051)) = box30328_30_gram850_run0 := by decide +kernel

private def box30328_30_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram850_run0.bind (run row30328Orientation.signs 26 0x72b6b286728682767685728586758765658282a0a86087308520a8b782b6a2b5867587658073a0528052605265a082a0ba60a860))).map Grid.toRows)
private def box30328_30_gram850_run32 : Option (Grid 12) := box30328_30_gram850_run32Rows.map Grid.ofRows
private theorem box30328_30_gram850_run32_eq : (box30328_30_gram850_run0.bind (run row30328Orientation.signs 26 0x72b6b286728682767685728586758765658282a0a86087308520a8b782b6a2b5867587658073a0528052605265a082a0ba60a860)) = box30328_30_gram850_run32 := by decide +kernel

private theorem box30328_30_gram850_run : box30328_30_gram846_right.bind (run row30328Orientation.signs 58 0x72b6b286728682767685728586758765658282a0a86087308520a8b782b6a2b5867587658073a0528052605265a082a0ba60a860a8508730a8b782b6a2b587658073a672a0528052605286a065a082a0ba60a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0a052b051) = box30328_30_gram850_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x72b6b286728682767685728586758765658282a0a86087308520a8b782b6a2b5867587658073a0528052605265a082a0ba60a860a8508730a8b782b6a2b587658073a672a0528052605286a065a082a0ba60a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0a052b051 box30328_30_gram850_run0_eq (box30328_30_gram850_run32_eq)

def box30328_30_gram850 : Tree 12 := .close 58 0x72b6b286728682767685728586758765658282a0a86087308520a8b782b6a2b5867587658073a0528052605265a082a0ba60a860a8508730a8b782b6a2b587658073a672a0528052605286a065a082a0ba60a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0a052b051
private theorem box30328_30_gram850_checked : box30328_30_gram850.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram846_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram850_run (by decide +kernel)

def box30328_30_gram846 : Tree 12 := .split 13 0x8073a2b5876563726052a8b765b7b3a782b6b2a6ba7586758765 0 5 (187059418728175) box30328_30_gram847 box30328_30_gram850
private theorem box30328_30_gram846_checked : box30328_30_gram846.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram845_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram846_run box30328_30_gram846_left_eq box30328_30_gram846_right_eq box30328_30_gram847_checked box30328_30_gram850_checked

private def box30328_30_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram845_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_30_gram851_run0 : Option (Grid 12) := box30328_30_gram851_run0Rows.map Grid.ofRows
private theorem box30328_30_gram851_run0_eq : (box30328_30_gram845_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_30_gram851_run0 := by decide +kernel

private theorem box30328_30_gram851_run : box30328_30_gram845_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_30_gram851_run0 :=
  box30328_30_gram851_run0_eq

def box30328_30_gram851 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_30_gram851_checked : box30328_30_gram851.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram845_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram851_run (by decide +kernel)

def box30328_30_gram845 : Tree 12 := .split 1 0x3270 5 7 (-93275503996543) box30328_30_gram846 box30328_30_gram851
private theorem box30328_30_gram845_checked : box30328_30_gram845.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram844_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram845_run box30328_30_gram845_left_eq box30328_30_gram845_right_eq box30328_30_gram846_checked box30328_30_gram851_checked

private def box30328_30_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram844_right.bind (run row30328Orientation.signs 7 0xa32032a7a276a073a37232707230))).map Grid.toRows)
private def box30328_30_gram852_run0 : Option (Grid 12) := box30328_30_gram852_run0Rows.map Grid.ofRows
private theorem box30328_30_gram852_run0_eq : (box30328_30_gram844_right.bind (run row30328Orientation.signs 7 0xa32032a7a276a073a37232707230)) = box30328_30_gram852_run0 := by decide +kernel

private theorem box30328_30_gram852_run : box30328_30_gram844_right.bind (run row30328Orientation.signs 7 0xa32032a7a276a073a37232707230) = box30328_30_gram852_run0 :=
  box30328_30_gram852_run0_eq

def box30328_30_gram852 : Tree 12 := .close 7 0xa32032a7a276a073a37232707230
private theorem box30328_30_gram852_checked : box30328_30_gram852.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram844_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram852_run (by decide +kernel)

def box30328_30_gram844 : Tree 12 := .split 4 0x70a3a3723270a052 0 7 (158896576740971) box30328_30_gram845 box30328_30_gram852
private theorem box30328_30_gram844_checked : box30328_30_gram844.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram832_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram844_run box30328_30_gram844_left_eq box30328_30_gram844_right_eq box30328_30_gram845_checked box30328_30_gram852_checked

def box30328_30_gram832 : Tree 12 := .split 1 0x65a7 0 5 (164604697760379) box30328_30_gram833 box30328_30_gram844
theorem box30328_30_gram832_checked : box30328_30_gram832.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram770_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram832_run box30328_30_gram832_left_eq box30328_30_gram832_right_eq box30328_30_gram833_checked box30328_30_gram844_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
