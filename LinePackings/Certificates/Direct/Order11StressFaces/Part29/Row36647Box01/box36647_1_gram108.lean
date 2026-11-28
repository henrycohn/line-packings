module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_1_gram108_run : box36647_1_gram82_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram82_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram82_right

private def box36647_1_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram82_right 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram108_left : Option (Grid 11) := box36647_1_gram108_leftRows.map Grid.ofRows
private theorem box36647_1_gram108_left_eq : splitChild? row36647Orientation.signs box36647_1_gram82_right 0 0 4 6 (-169159435637610) false = box36647_1_gram108_left := by decide +kernel

private def box36647_1_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram82_right 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram108_right : Option (Grid 11) := box36647_1_gram108_rightRows.map Grid.ofRows
private theorem box36647_1_gram108_right_eq : splitChild? row36647Orientation.signs box36647_1_gram82_right 0 0 4 6 (-169159435637610) true = box36647_1_gram108_right := by decide +kernel

private def box36647_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram108_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694))).map Grid.toRows)
private def box36647_1_gram109_run0 : Option (Grid 11) := box36647_1_gram109_run0Rows.map Grid.ofRows
private theorem box36647_1_gram109_run0_eq : (box36647_1_gram108_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694)) = box36647_1_gram109_run0 := by decide +kernel

private theorem box36647_1_gram109_run : box36647_1_gram108_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694) = box36647_1_gram109_run0 :=
  box36647_1_gram109_run0_eq

private def box36647_1_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram109_run0 0 0 5 6 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram109_left : Option (Grid 11) := box36647_1_gram109_leftRows.map Grid.ofRows
private theorem box36647_1_gram109_left_eq : splitChild? row36647Orientation.signs box36647_1_gram109_run0 0 0 5 6 (169159435637610) false = box36647_1_gram109_left := by decide +kernel

private def box36647_1_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram109_run0 0 0 5 6 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram109_right : Option (Grid 11) := box36647_1_gram109_rightRows.map Grid.ofRows
private theorem box36647_1_gram109_right_eq : splitChild? row36647Orientation.signs box36647_1_gram109_run0 0 0 5 6 (169159435637610) true = box36647_1_gram109_right := by decide +kernel

private def box36647_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram109_left.bind (run row36647Orientation.signs 5 0x5062615282a621a5a265))).map Grid.toRows)
private def box36647_1_gram110_run0 : Option (Grid 11) := box36647_1_gram110_run0Rows.map Grid.ofRows
private theorem box36647_1_gram110_run0_eq : (box36647_1_gram109_left.bind (run row36647Orientation.signs 5 0x5062615282a621a5a265)) = box36647_1_gram110_run0 := by decide +kernel

private theorem box36647_1_gram110_run : box36647_1_gram109_left.bind (run row36647Orientation.signs 5 0x5062615282a621a5a265) = box36647_1_gram110_run0 :=
  box36647_1_gram110_run0_eq

private def box36647_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram110_run0 0 0 4 5 (26610279301584) false).map Grid.toRows)
private def box36647_1_gram110_left : Option (Grid 11) := box36647_1_gram110_leftRows.map Grid.ofRows
private theorem box36647_1_gram110_left_eq : splitChild? row36647Orientation.signs box36647_1_gram110_run0 0 0 4 5 (26610279301584) false = box36647_1_gram110_left := by decide +kernel

private def box36647_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram110_run0 0 0 4 5 (26610279301584) true).map Grid.toRows)
private def box36647_1_gram110_right : Option (Grid 11) := box36647_1_gram110_rightRows.map Grid.ofRows
private theorem box36647_1_gram110_right_eq : splitChild? row36647Orientation.signs box36647_1_gram110_run0 0 0 4 5 (26610279301584) true = box36647_1_gram110_right := by decide +kernel

private def box36647_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram110_left.bind (run row36647Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36647_1_gram111_run0 : Option (Grid 11) := box36647_1_gram111_run0Rows.map Grid.ofRows
private theorem box36647_1_gram111_run0_eq : (box36647_1_gram110_left.bind (run row36647Orientation.signs 1 0x4051)) = box36647_1_gram111_run0 := by decide +kernel

private theorem box36647_1_gram111_run : box36647_1_gram110_left.bind (run row36647Orientation.signs 1 0x4051) = box36647_1_gram111_run0 :=
  box36647_1_gram111_run0_eq

private def box36647_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram111_run0 0 0 4 6 (-182118449849976) false).map Grid.toRows)
private def box36647_1_gram111_left : Option (Grid 11) := box36647_1_gram111_leftRows.map Grid.ofRows
private theorem box36647_1_gram111_left_eq : splitChild? row36647Orientation.signs box36647_1_gram111_run0 0 0 4 6 (-182118449849976) false = box36647_1_gram111_left := by decide +kernel

private def box36647_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram111_run0 0 0 4 6 (-182118449849976) true).map Grid.toRows)
private def box36647_1_gram111_right : Option (Grid 11) := box36647_1_gram111_rightRows.map Grid.ofRows
private theorem box36647_1_gram111_right_eq : splitChild? row36647Orientation.signs box36647_1_gram111_run0 0 0 4 6 (-182118449849976) true = box36647_1_gram111_right := by decide +kernel

private def box36647_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram111_left.bind (run row36647Orientation.signs 8 0x21a642966194915485a692a68694a9649564))).map Grid.toRows)
private def box36647_1_gram112_run0 : Option (Grid 11) := box36647_1_gram112_run0Rows.map Grid.ofRows
private theorem box36647_1_gram112_run0_eq : (box36647_1_gram111_left.bind (run row36647Orientation.signs 8 0x21a642966194915485a692a68694a9649564)) = box36647_1_gram112_run0 := by decide +kernel

private def box36647_1_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram112_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_1_gram112_run8 : Option (Grid 11) := box36647_1_gram112_run8Rows.map Grid.ofRows
private theorem box36647_1_gram112_run8_eq : (box36647_1_gram112_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_1_gram112_run8 := by decide +kernel

private theorem box36647_1_gram112_run : box36647_1_gram111_left.bind (run row36647Orientation.signs 9 0x21a642966194915485a692a68694a9649564) = box36647_1_gram112_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a642966194915485a692a68694a9649564 box36647_1_gram112_run0_eq (box36647_1_gram112_run8_eq)

private def box36647_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram112_run8 0 0 5 6 (156200421425244) false).map Grid.toRows)
private def box36647_1_gram112_left : Option (Grid 11) := box36647_1_gram112_leftRows.map Grid.ofRows
private theorem box36647_1_gram112_left_eq : splitChild? row36647Orientation.signs box36647_1_gram112_run8 0 0 5 6 (156200421425244) false = box36647_1_gram112_left := by decide +kernel

private def box36647_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram112_run8 0 0 5 6 (156200421425244) true).map Grid.toRows)
private def box36647_1_gram112_right : Option (Grid 11) := box36647_1_gram112_rightRows.map Grid.ofRows
private theorem box36647_1_gram112_right_eq : splitChild? row36647Orientation.signs box36647_1_gram112_run8 0 0 5 6 (156200421425244) true = box36647_1_gram112_right := by decide +kernel

private def box36647_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram112_left.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084865480546052506140518041502185a681a686a461949154215461524251a4654265216595646152))).map Grid.toRows)
private def box36647_1_gram113_run0 : Option (Grid 11) := box36647_1_gram113_run0Rows.map Grid.ofRows
private theorem box36647_1_gram113_run0_eq : (box36647_1_gram112_left.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084865480546052506140518041502185a681a686a461949154215461524251a4654265216595646152)) = box36647_1_gram113_run0 := by decide +kernel

private def box36647_1_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram113_run0.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084865480546052506140518041502185a681a686a461949154))).map Grid.toRows)
private def box36647_1_gram113_run8 : Option (Grid 11) := box36647_1_gram113_run8Rows.map Grid.ofRows
private theorem box36647_1_gram113_run8_eq : (box36647_1_gram113_run0.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084865480546052506140518041502185a681a686a461949154)) = box36647_1_gram113_run8 := by decide +kernel

private def box36647_1_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram113_run8.bind (run row36647Orientation.signs 8 0x40a84085a0658065a08450848654805460525061))).map Grid.toRows)
private def box36647_1_gram113_run16 : Option (Grid 11) := box36647_1_gram113_run16Rows.map Grid.ofRows
private theorem box36647_1_gram113_run16_eq : (box36647_1_gram113_run8.bind (run row36647Orientation.signs 8 0x40a84085a0658065a08450848654805460525061)) = box36647_1_gram113_run16 := by decide +kernel

private def box36647_1_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram113_run16.bind (run row36647Orientation.signs 2 0x40a84085))).map Grid.toRows)
private def box36647_1_gram113_run24 : Option (Grid 11) := box36647_1_gram113_run24Rows.map Grid.ofRows
private theorem box36647_1_gram113_run24_eq : (box36647_1_gram113_run16.bind (run row36647Orientation.signs 2 0x40a84085)) = box36647_1_gram113_run24 := by decide +kernel

private theorem box36647_1_gram113_run : box36647_1_gram112_left.bind (run row36647Orientation.signs 26 0x40a84085a0658065a0845084865480546052506140518041502185a681a686a461949154215461524251a4654265216595646152) = box36647_1_gram113_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40a84085a0658065a0845084865480546052506140518041502185a681a686a461949154215461524251a4654265216595646152 box36647_1_gram113_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40a84085a0658065a0845084865480546052506140518041502185a681a686a461949154 box36647_1_gram113_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40a84085a0658065a08450848654805460525061 box36647_1_gram113_run16_eq (box36647_1_gram113_run24_eq)))

def box36647_1_gram113 : Tree 11 := .close 26 0x40a84085a0658065a0845084865480546052506140518041502185a681a686a461949154215461524251a4654265216595646152
private theorem box36647_1_gram113_checked : box36647_1_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram112_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram113_run (by decide +kernel)

private def box36647_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram112_right.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a6429686a521656194a9649854925491546152425185a621a686a5a465a26542659564))).map Grid.toRows)
private def box36647_1_gram114_run0 : Option (Grid 11) := box36647_1_gram114_run0Rows.map Grid.ofRows
private theorem box36647_1_gram114_run0_eq : (box36647_1_gram112_right.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a6429686a521656194a9649854925491546152425185a621a686a5a465a26542659564)) = box36647_1_gram114_run0 := by decide +kernel

private def box36647_1_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram114_run0.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a6429686a521656194a9649854925491546152))).map Grid.toRows)
private def box36647_1_gram114_run8 : Option (Grid 11) := box36647_1_gram114_run8Rows.map Grid.ofRows
private theorem box36647_1_gram114_run8_eq : (box36647_1_gram114_run0.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a6429686a521656194a9649854925491546152)) = box36647_1_gram114_run8 := by decide +kernel

private def box36647_1_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram114_run8.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a64296))).map Grid.toRows)
private def box36647_1_gram114_run16 : Option (Grid 11) := box36647_1_gram114_run16Rows.map Grid.ofRows
private theorem box36647_1_gram114_run16_eq : (box36647_1_gram114_run8.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a64296)) = box36647_1_gram114_run16 := by decide +kernel

private def box36647_1_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram114_run16.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821082a981a985a69854865421548054))).map Grid.toRows)
private def box36647_1_gram114_run24 : Option (Grid 11) := box36647_1_gram114_run24Rows.map Grid.ofRows
private theorem box36647_1_gram114_run24_eq : (box36647_1_gram114_run16.bind (run row36647Orientation.signs 8 0x5084805450424081405150218120821082a981a985a69854865421548054)) = box36647_1_gram114_run24 := by decide +kernel

private def box36647_1_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram114_run24.bind (run row36647Orientation.signs 7 0x5084805450424081405150218120))).map Grid.toRows)
private def box36647_1_gram114_run32 : Option (Grid 11) := box36647_1_gram114_run32Rows.map Grid.ofRows
private theorem box36647_1_gram114_run32_eq : (box36647_1_gram114_run24.bind (run row36647Orientation.signs 7 0x5084805450424081405150218120)) = box36647_1_gram114_run32 := by decide +kernel

private theorem box36647_1_gram114_run : box36647_1_gram112_right.bind (run row36647Orientation.signs 39 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a6429686a521656194a9649854925491546152425185a621a686a5a465a26542659564) = box36647_1_gram114_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a6429686a521656194a9649854925491546152425185a621a686a5a465a26542659564 box36647_1_gram114_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a6429686a521656194a9649854925491546152 box36647_1_gram114_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a64296 box36647_1_gram114_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x5084805450424081405150218120821082a981a985a69854865421548054 box36647_1_gram114_run24_eq (box36647_1_gram114_run32_eq))))

def box36647_1_gram114 : Tree 11 := .close 39 0x5084805450424081405150218120821082a981a985a6985486542154805450626052a9615061804181a985a6429686a521656194a9649854925491546152425185a621a686a5a465a26542659564
private theorem box36647_1_gram114_checked : box36647_1_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram112_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram114_run (by decide +kernel)

def box36647_1_gram112 : Tree 11 := .split 9 0x21a642966194915485a692a68694a9649564 5 6 (156200421425244) box36647_1_gram113 box36647_1_gram114
private theorem box36647_1_gram112_checked : box36647_1_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram111_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram112_run box36647_1_gram112_left_eq box36647_1_gram112_right_eq box36647_1_gram113_checked box36647_1_gram114_checked

private def box36647_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram111_right.bind (run row36647Orientation.signs 8 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165869486546154645261526542425185a621a6426586a46194915442a6a4659564))).map Grid.toRows)
private def box36647_1_gram115_run0 : Option (Grid 11) := box36647_1_gram115_run0Rows.map Grid.ofRows
private theorem box36647_1_gram115_run0_eq : (box36647_1_gram111_right.bind (run row36647Orientation.signs 8 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165869486546154645261526542425185a621a6426586a46194915442a6a4659564)) = box36647_1_gram115_run0 := by decide +kernel

private def box36647_1_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram115_run0.bind (run row36647Orientation.signs 8 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165869486546154645261526542425185a6))).map Grid.toRows)
private def box36647_1_gram115_run8 : Option (Grid 11) := box36647_1_gram115_run8Rows.map Grid.ofRows
private theorem box36647_1_gram115_run8_eq : (box36647_1_gram115_run0.bind (run row36647Orientation.signs 8 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165869486546154645261526542425185a6)) = box36647_1_gram115_run8 := by decide +kernel

private def box36647_1_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram115_run8.bind (run row36647Orientation.signs 8 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165))).map Grid.toRows)
private def box36647_1_gram115_run16 : Option (Grid 11) := box36647_1_gram115_run16Rows.map Grid.ofRows
private theorem box36647_1_gram115_run16_eq : (box36647_1_gram115_run8.bind (run row36647Orientation.signs 8 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165)) = box36647_1_gram115_run16 := by decide +kernel

private def box36647_1_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram115_run16.bind (run row36647Orientation.signs 8 0x508450424081405150218120821082a985a6a2654265985486542154))).map Grid.toRows)
private def box36647_1_gram115_run24 : Option (Grid 11) := box36647_1_gram115_run24Rows.map Grid.ofRows
private theorem box36647_1_gram115_run24_eq : (box36647_1_gram115_run16.bind (run row36647Orientation.signs 8 0x508450424081405150218120821082a985a6a2654265985486542154)) = box36647_1_gram115_run24 := by decide +kernel

private def box36647_1_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram115_run24.bind (run row36647Orientation.signs 6 0x508450424081405150218120))).map Grid.toRows)
private def box36647_1_gram115_run32 : Option (Grid 11) := box36647_1_gram115_run32Rows.map Grid.ofRows
private theorem box36647_1_gram115_run32_eq : (box36647_1_gram115_run24.bind (run row36647Orientation.signs 6 0x508450424081405150218120)) = box36647_1_gram115_run32 := by decide +kernel

private theorem box36647_1_gram115_run : box36647_1_gram111_right.bind (run row36647Orientation.signs 38 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165869486546154645261526542425185a621a6426586a46194915442a6a4659564) = box36647_1_gram115_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165869486546154645261526542425185a621a6426586a46194915442a6a4659564 box36647_1_gram115_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165869486546154645261526542425185a6 box36647_1_gram115_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165 box36647_1_gram115_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x508450424081405150218120821082a985a6a2654265985486542154 box36647_1_gram115_run24_eq (box36647_1_gram115_run32_eq))))

def box36647_1_gram115 : Tree 11 := .close 38 0x508450424081405150218120821082a985a6a26542659854865421548054a96140518041502185a681a62165869486546154645261526542425185a621a6426586a46194915442a6a4659564
private theorem box36647_1_gram115_checked : box36647_1_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram111_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram115_run (by decide +kernel)

def box36647_1_gram111 : Tree 11 := .split 1 0x4051 4 6 (-182118449849976) box36647_1_gram112 box36647_1_gram115
private theorem box36647_1_gram111_checked : box36647_1_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram110_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram111_run box36647_1_gram111_left_eq box36647_1_gram111_right_eq box36647_1_gram112_checked box36647_1_gram115_checked

private def box36647_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram110_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692a1915495644251))).map Grid.toRows)
private def box36647_1_gram116_run0 : Option (Grid 11) := box36647_1_gram116_run0Rows.map Grid.ofRows
private theorem box36647_1_gram116_run0_eq : (box36647_1_gram110_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692a1915495644251)) = box36647_1_gram116_run0 := by decide +kernel

private def box36647_1_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram116_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_1_gram116_run8 : Option (Grid 11) := box36647_1_gram116_run8Rows.map Grid.ofRows
private theorem box36647_1_gram116_run8_eq : (box36647_1_gram116_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_1_gram116_run8 := by decide +kernel

private theorem box36647_1_gram116_run : box36647_1_gram110_right.bind (run row36647Orientation.signs 9 0x4296925442969254429692a1915495644251) = box36647_1_gram116_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4296925442969254429692a1915495644251 box36647_1_gram116_run0_eq (box36647_1_gram116_run8_eq)

private def box36647_1_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram116_run8 0 0 4 6 (-182118449849976) false).map Grid.toRows)
private def box36647_1_gram116_left : Option (Grid 11) := box36647_1_gram116_leftRows.map Grid.ofRows
private theorem box36647_1_gram116_left_eq : splitChild? row36647Orientation.signs box36647_1_gram116_run8 0 0 4 6 (-182118449849976) false = box36647_1_gram116_left := by decide +kernel

private def box36647_1_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram116_run8 0 0 4 6 (-182118449849976) true).map Grid.toRows)
private def box36647_1_gram116_right : Option (Grid 11) := box36647_1_gram116_rightRows.map Grid.ofRows
private theorem box36647_1_gram116_right_eq : splitChild? row36647Orientation.signs box36647_1_gram116_run8 0 0 4 6 (-182118449849976) true = box36647_1_gram116_right := by decide +kernel

private def box36647_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram116_left.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a9614251854181a921a985a6429686a56194a96498549254915485a6a4964296869495649254))).map Grid.toRows)
private def box36647_1_gram117_run0 : Option (Grid 11) := box36647_1_gram117_run0Rows.map Grid.ofRows
private theorem box36647_1_gram117_run0_eq : (box36647_1_gram116_left.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a9614251854181a921a985a6429686a56194a96498549254915485a6a4964296869495649254)) = box36647_1_gram117_run0 := by decide +kernel

private def box36647_1_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram117_run0.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a9614251854181a921a985a6429686a56194a9649854))).map Grid.toRows)
private def box36647_1_gram117_run8 : Option (Grid 11) := box36647_1_gram117_run8Rows.map Grid.ofRows
private theorem box36647_1_gram117_run8_eq : (box36647_1_gram117_run0.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a9614251854181a921a985a6429686a56194a9649854)) = box36647_1_gram117_run8 := by decide +kernel

private def box36647_1_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram117_run8.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a96142518541))).map Grid.toRows)
private def box36647_1_gram117_run16 : Option (Grid 11) := box36647_1_gram117_run16Rows.map Grid.ofRows
private theorem box36647_1_gram117_run16_eq : (box36647_1_gram117_run8.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a96142518541)) = box36647_1_gram117_run16 := by decide +kernel

private def box36647_1_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram117_run16.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a56194))).map Grid.toRows)
private def box36647_1_gram117_run24 : Option (Grid 11) := box36647_1_gram117_run24Rows.map Grid.ofRows
private theorem box36647_1_gram117_run24_eq : (box36647_1_gram117_run16.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a56194)) = box36647_1_gram117_run24 := by decide +kernel

private def box36647_1_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram117_run24.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a9614251))).map Grid.toRows)
private def box36647_1_gram117_run32 : Option (Grid 11) := box36647_1_gram117_run32Rows.map Grid.ofRows
private theorem box36647_1_gram117_run32_eq : (box36647_1_gram117_run24.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a9614251)) = box36647_1_gram117_run32 := by decide +kernel

private def box36647_1_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram117_run32.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a96140518041502131203210))).map Grid.toRows)
private def box36647_1_gram117_run40 : Option (Grid 11) := box36647_1_gram117_run40Rows.map Grid.ofRows
private theorem box36647_1_gram117_run40_eq : (box36647_1_gram117_run32.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a96140518041502131203210)) = box36647_1_gram117_run40 := by decide +kernel

private def box36647_1_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram117_run40.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a4989854815480549562))).map Grid.toRows)
private def box36647_1_gram117_run48 : Option (Grid 11) := box36647_1_gram117_run48Rows.map Grid.ofRows
private theorem box36647_1_gram117_run48_eq : (box36647_1_gram117_run40.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a321328081208210321082a9a4989854815480549562)) = box36647_1_gram117_run48 := by decide +kernel

private def box36647_1_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram117_run48.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a32132808120))).map Grid.toRows)
private def box36647_1_gram117_run56 : Option (Grid 11) := box36647_1_gram117_run56Rows.map Grid.ofRows
private theorem box36647_1_gram117_run56_eq : (box36647_1_gram117_run48.bind (run row36647Orientation.signs 8 0xa054a083a482a052a34250424081a32132808120)) = box36647_1_gram117_run56 := by decide +kernel

private def box36647_1_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram117_run56.bind (run row36647Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36647_1_gram117_run64 : Option (Grid 11) := box36647_1_gram117_run64Rows.map Grid.ofRows
private theorem box36647_1_gram117_run64_eq : (box36647_1_gram117_run56.bind (run row36647Orientation.signs 2 0xa054a083)) = box36647_1_gram117_run64 := by decide +kernel

private theorem box36647_1_gram117_run : box36647_1_gram116_left.bind (run row36647Orientation.signs 66 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a9614251854181a921a985a6429686a56194a96498549254915485a6a4964296869495649254) = box36647_1_gram117_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a9614251854181a921a985a6429686a56194a96498549254915485a6a4964296869495649254 box36647_1_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 50 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a9614251854181a921a985a6429686a56194a9649854 box36647_1_gram117_run8_eq (run_from_eq row36647Orientation.signs 8 42 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a96142518541 box36647_1_gram117_run16_eq (run_from_eq row36647Orientation.signs 8 34 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a56194 box36647_1_gram117_run24_eq (run_from_eq row36647Orientation.signs 8 26 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a9614251 box36647_1_gram117_run32_eq (run_from_eq row36647Orientation.signs 8 18 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a96140518041502131203210 box36647_1_gram117_run40_eq (run_from_eq row36647Orientation.signs 8 10 0xa054a083a482a052a34250424081a321328081208210321082a9a4989854815480549562 box36647_1_gram117_run48_eq (run_from_eq row36647Orientation.signs 8 2 0xa054a083a482a052a34250424081a32132808120 box36647_1_gram117_run56_eq (box36647_1_gram117_run64_eq))))))))

def box36647_1_gram117 : Tree 11 := .close 66 0xa054a083a482a052a34250424081a321328081208210321082a9a498985481548054956295424081a9614051804150213120321085a942969254815421546152a961425140513120321081a985a6429686a5619492549154215461529542a9614251854181a921a985a6429686a56194a96498549254915485a6a4964296869495649254
private theorem box36647_1_gram117_checked : box36647_1_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram116_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram117_run (by decide +kernel)

private def box36647_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram116_right.bind (run row36647Orientation.signs 8 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154a462a062a4526452615265424251904121a64296619492549154a46542659564))).map Grid.toRows)
private def box36647_1_gram118_run0 : Option (Grid 11) := box36647_1_gram118_run0Rows.map Grid.ofRows
private theorem box36647_1_gram118_run0_eq : (box36647_1_gram116_right.bind (run row36647Orientation.signs 8 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154a462a062a4526452615265424251904121a64296619492549154a46542659564)) = box36647_1_gram118_run0 := by decide +kernel

private def box36647_1_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram118_run0.bind (run row36647Orientation.signs 8 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154a462a062a45264526152654242519041))).map Grid.toRows)
private def box36647_1_gram118_run8 : Option (Grid 11) := box36647_1_gram118_run8Rows.map Grid.ofRows
private theorem box36647_1_gram118_run8_eq : (box36647_1_gram118_run0.bind (run row36647Orientation.signs 8 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154a462a062a45264526152654242519041)) = box36647_1_gram118_run8 := by decide +kernel

private def box36647_1_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram118_run8.bind (run row36647Orientation.signs 8 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154))).map Grid.toRows)
private def box36647_1_gram118_run16 : Option (Grid 11) := box36647_1_gram118_run16Rows.map Grid.ofRows
private theorem box36647_1_gram118_run16_eq : (box36647_1_gram118_run8.bind (run row36647Orientation.signs 8 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154)) = box36647_1_gram118_run16 := by decide +kernel

private def box36647_1_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram118_run16.bind (run row36647Orientation.signs 8 0x40a8809540959085a465985490549562a462a0614051a021))).map Grid.toRows)
private def box36647_1_gram118_run24 : Option (Grid 11) := box36647_1_gram118_run24Rows.map Grid.ofRows
private theorem box36647_1_gram118_run24_eq : (box36647_1_gram118_run16.bind (run row36647Orientation.signs 8 0x40a8809540959085a465985490549562a462a0614051a021)) = box36647_1_gram118_run24 := by decide +kernel

private def box36647_1_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram118_run24.bind (run row36647Orientation.signs 4 0x40a8809540959085))).map Grid.toRows)
private def box36647_1_gram118_run32 : Option (Grid 11) := box36647_1_gram118_run32Rows.map Grid.ofRows
private theorem box36647_1_gram118_run32_eq : (box36647_1_gram118_run24.bind (run row36647Orientation.signs 4 0x40a8809540959085)) = box36647_1_gram118_run32 := by decide +kernel

private theorem box36647_1_gram118_run : box36647_1_gram116_right.bind (run row36647Orientation.signs 36 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154a462a062a4526452615265424251904121a64296619492549154a46542659564) = box36647_1_gram118_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154a462a062a4526452615265424251904121a64296619492549154a46542659564 box36647_1_gram118_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154a462a062a45264526152654242519041 box36647_1_gram118_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154 box36647_1_gram118_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8809540959085a465985490549562a462a0614051a021 box36647_1_gram118_run24_eq (box36647_1_gram118_run32_eq))))

def box36647_1_gram118 : Tree 11 := .close 36 0x40a8809540959085a465985490549562a462a0614051a021502185a985a64296a964956492642154a462a062a4526452615265424251904121a64296619492549154a46542659564
private theorem box36647_1_gram118_checked : box36647_1_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram116_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram118_run (by decide +kernel)

def box36647_1_gram116 : Tree 11 := .split 9 0x4296925442969254429692a1915495644251 4 6 (-182118449849976) box36647_1_gram117 box36647_1_gram118
private theorem box36647_1_gram116_checked : box36647_1_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram110_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram116_run box36647_1_gram116_left_eq box36647_1_gram116_right_eq box36647_1_gram117_checked box36647_1_gram118_checked

def box36647_1_gram110 : Tree 11 := .split 5 0x5062615282a621a5a265 4 5 (26610279301584) box36647_1_gram111 box36647_1_gram116
private theorem box36647_1_gram110_checked : box36647_1_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram109_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram110_run box36647_1_gram110_left_eq box36647_1_gram110_right_eq box36647_1_gram111_checked box36647_1_gram116_checked

private def box36647_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram109_right.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296925442764296927676a5a752425185a692a682a6749621a57465a26595647652))).map Grid.toRows)
private def box36647_1_gram119_run0 : Option (Grid 11) := box36647_1_gram119_run0Rows.map Grid.ofRows
private theorem box36647_1_gram119_run0_eq : (box36647_1_gram109_right.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296925442764296927676a5a752425185a692a682a6749621a57465a26595647652)) = box36647_1_gram119_run0 := by decide +kernel

private def box36647_1_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram119_run0.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296925442764296927676a5a752425185a6))).map Grid.toRows)
private def box36647_1_gram119_run8 : Option (Grid 11) := box36647_1_gram119_run8Rows.map Grid.ofRows
private theorem box36647_1_gram119_run8_eq : (box36647_1_gram119_run0.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296925442764296927676a5a752425185a6)) = box36647_1_gram119_run8 := by decide +kernel

private def box36647_1_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram119_run8.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296))).map Grid.toRows)
private def box36647_1_gram119_run16 : Option (Grid 11) := box36647_1_gram119_run16Rows.map Grid.ofRows
private theorem box36647_1_gram119_run16_eq : (box36647_1_gram119_run8.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296)) = box36647_1_gram119_run16 := by decide +kernel

private def box36647_1_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram119_run16.bind (run row36647Orientation.signs 8 0x4296925495624296925495624296925495624296925495624296))).map Grid.toRows)
private def box36647_1_gram119_run24 : Option (Grid 11) := box36647_1_gram119_run24Rows.map Grid.ofRows
private theorem box36647_1_gram119_run24_eq : (box36647_1_gram119_run16.bind (run row36647Orientation.signs 8 0x4296925495624296925495624296925495624296925495624296)) = box36647_1_gram119_run24 := by decide +kernel

private def box36647_1_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram119_run24.bind (run row36647Orientation.signs 5 0x42969254956242969254))).map Grid.toRows)
private def box36647_1_gram119_run32 : Option (Grid 11) := box36647_1_gram119_run32Rows.map Grid.ofRows
private theorem box36647_1_gram119_run32_eq : (box36647_1_gram119_run24.bind (run row36647Orientation.signs 5 0x42969254956242969254)) = box36647_1_gram119_run32 := by decide +kernel

private theorem box36647_1_gram119_run : box36647_1_gram109_right.bind (run row36647Orientation.signs 37 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296925442764296927676a5a752425185a692a682a6749621a57465a26595647652) = box36647_1_gram119_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296925442764296927676a5a752425185a692a682a6749621a57465a26595647652 box36647_1_gram119_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296925442764296927676a5a752425185a6 box36647_1_gram119_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296 box36647_1_gram119_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x4296925495624296925495624296925495624296925495624296 box36647_1_gram119_run24_eq (box36647_1_gram119_run32_eq))))

private def box36647_1_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram119_run32 0 0 4 5 (26610279301584) false).map Grid.toRows)
private def box36647_1_gram119_left : Option (Grid 11) := box36647_1_gram119_leftRows.map Grid.ofRows
private theorem box36647_1_gram119_left_eq : splitChild? row36647Orientation.signs box36647_1_gram119_run32 0 0 4 5 (26610279301584) false = box36647_1_gram119_left := by decide +kernel

private def box36647_1_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram119_run32 0 0 4 5 (26610279301584) true).map Grid.toRows)
private def box36647_1_gram119_right : Option (Grid 11) := box36647_1_gram119_rightRows.map Grid.ofRows
private theorem box36647_1_gram119_right_eq : splitChild? row36647Orientation.signs box36647_1_gram119_run32 0 0 4 5 (26610279301584) true = box36647_1_gram119_right := by decide +kernel

private def box36647_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram119_left.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a96142966194219498549254915495626152429621949254915495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242514051))).map Grid.toRows)
private def box36647_1_gram120_run0 : Option (Grid 11) := box36647_1_gram120_run0Rows.map Grid.ofRows
private theorem box36647_1_gram120_run0_eq : (box36647_1_gram119_left.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a96142966194219498549254915495626152429621949254915495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242514051)) = box36647_1_gram120_run0 := by decide +kernel

private def box36647_1_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram120_run0.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a961429661942194985492549154956261524296219492549154956242969254956242514296219492549562425142962194925491549562425142962194))).map Grid.toRows)
private def box36647_1_gram120_run8 : Option (Grid 11) := box36647_1_gram120_run8Rows.map Grid.ofRows
private theorem box36647_1_gram120_run8_eq : (box36647_1_gram120_run0.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a961429661942194985492549154956261524296219492549154956242969254956242514296219492549562425142962194925491549562425142962194)) = box36647_1_gram120_run8 := by decide +kernel

private def box36647_1_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram120_run8.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a9614296619421949854925491549562615242962194925491549562429692549562425142962194925495624251))).map Grid.toRows)
private def box36647_1_gram120_run16 : Option (Grid 11) := box36647_1_gram120_run16Rows.map Grid.ofRows
private theorem box36647_1_gram120_run16_eq : (box36647_1_gram120_run8.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a9614296619421949854925491549562615242962194925491549562429692549562425142962194925495624251)) = box36647_1_gram120_run16 := by decide +kernel

private def box36647_1_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram120_run16.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a96142966194219498549254915495626152429621949254915495624296))).map Grid.toRows)
private def box36647_1_gram120_run24 : Option (Grid 11) := box36647_1_gram120_run24Rows.map Grid.ofRows
private theorem box36647_1_gram120_run24_eq : (box36647_1_gram120_run16.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a96142966194219498549254915495626152429621949254915495624296)) = box36647_1_gram120_run24 := by decide +kernel

private def box36647_1_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram120_run24.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a961429661942194985492549154))).map Grid.toRows)
private def box36647_1_gram120_run32 : Option (Grid 11) := box36647_1_gram120_run32Rows.map Grid.ofRows
private theorem box36647_1_gram120_run32_eq : (box36647_1_gram120_run24.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a99154215495626152a961429661942194985492549154)) = box36647_1_gram120_run32 := by decide +kernel

private def box36647_1_gram120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram120_run32.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a9915421549562))).map Grid.toRows)
private def box36647_1_gram120_run40 : Option (Grid 11) := box36647_1_gram120_run40Rows.map Grid.ofRows
private theorem box36647_1_gram120_run40_eq : (box36647_1_gram120_run32.bind (run row36647Orientation.signs 8 0x80418120821082a998548054a96140518041502185a981a9915421549562)) = box36647_1_gram120_run40 := by decide +kernel

private def box36647_1_gram120_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram120_run40.bind (run row36647Orientation.signs 7 0x80418120821082a998548054a961))).map Grid.toRows)
private def box36647_1_gram120_run48 : Option (Grid 11) := box36647_1_gram120_run48Rows.map Grid.ofRows
private theorem box36647_1_gram120_run48_eq : (box36647_1_gram120_run40.bind (run row36647Orientation.signs 7 0x80418120821082a998548054a961)) = box36647_1_gram120_run48 := by decide +kernel

private theorem box36647_1_gram120_run : box36647_1_gram119_left.bind (run row36647Orientation.signs 55 0x80418120821082a998548054a96140518041502185a981a99154215495626152a96142966194219498549254915495626152429621949254915495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242514051) = box36647_1_gram120_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x80418120821082a998548054a96140518041502185a981a99154215495626152a96142966194219498549254915495626152429621949254915495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242514051 box36647_1_gram120_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x80418120821082a998548054a96140518041502185a981a99154215495626152a961429661942194985492549154956261524296219492549154956242969254956242514296219492549562425142962194925491549562425142962194 box36647_1_gram120_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x80418120821082a998548054a96140518041502185a981a99154215495626152a9614296619421949854925491549562615242962194925491549562429692549562425142962194925495624251 box36647_1_gram120_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x80418120821082a998548054a96140518041502185a981a99154215495626152a96142966194219498549254915495626152429621949254915495624296 box36647_1_gram120_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x80418120821082a998548054a96140518041502185a981a99154215495626152a961429661942194985492549154 box36647_1_gram120_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x80418120821082a998548054a96140518041502185a981a9915421549562 box36647_1_gram120_run40_eq (box36647_1_gram120_run48_eq))))))

def box36647_1_gram120 : Tree 11 := .close 55 0x80418120821082a998548054a96140518041502185a981a99154215495626152a96142966194219498549254915495626152429621949254915495624296925495624251429621949254956242514296219492549154956242514296219492549154956242969254956242514051
private theorem box36647_1_gram120_checked : box36647_1_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram119_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram120_run (by decide +kernel)

private def box36647_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram119_right.bind (run row36647Orientation.signs 8 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a96142514296619421949854925491549562a4529542904142969254956242514051))).map Grid.toRows)
private def box36647_1_gram121_run0 : Option (Grid 11) := box36647_1_gram121_run0Rows.map Grid.ofRows
private theorem box36647_1_gram121_run0_eq : (box36647_1_gram119_right.bind (run row36647Orientation.signs 8 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a96142514296619421949854925491549562a4529542904142969254956242514051)) = box36647_1_gram121_run0 := by decide +kernel

private def box36647_1_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram121_run0.bind (run row36647Orientation.signs 8 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a96142514296619421949854925491549562))).map Grid.toRows)
private def box36647_1_gram121_run8 : Option (Grid 11) := box36647_1_gram121_run8Rows.map Grid.ofRows
private theorem box36647_1_gram121_run8_eq : (box36647_1_gram121_run0.bind (run row36647Orientation.signs 8 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a96142514296619421949854925491549562)) = box36647_1_gram121_run8 := by decide +kernel

private def box36647_1_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram121_run8.bind (run row36647Orientation.signs 8 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a961))).map Grid.toRows)
private def box36647_1_gram121_run16 : Option (Grid 11) := box36647_1_gram121_run16Rows.map Grid.ofRows
private theorem box36647_1_gram121_run16_eq : (box36647_1_gram121_run8.bind (run row36647Orientation.signs 8 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a961)) = box36647_1_gram121_run16 := by decide +kernel

private def box36647_1_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram121_run16.bind (run row36647Orientation.signs 8 0x40a8a495a095908540855084985490548054956240518041a0215021))).map Grid.toRows)
private def box36647_1_gram121_run24 : Option (Grid 11) := box36647_1_gram121_run24Rows.map Grid.ofRows
private theorem box36647_1_gram121_run24_eq : (box36647_1_gram121_run16.bind (run row36647Orientation.signs 8 0x40a8a495a095908540855084985490548054956240518041a0215021)) = box36647_1_gram121_run24 := by decide +kernel

private def box36647_1_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram121_run24.bind (run row36647Orientation.signs 6 0x40a8a495a095908540855084))).map Grid.toRows)
private def box36647_1_gram121_run32 : Option (Grid 11) := box36647_1_gram121_run32Rows.map Grid.ofRows
private theorem box36647_1_gram121_run32_eq : (box36647_1_gram121_run24.bind (run row36647Orientation.signs 6 0x40a8a495a095908540855084)) = box36647_1_gram121_run32 := by decide +kernel

private theorem box36647_1_gram121_run : box36647_1_gram119_right.bind (run row36647Orientation.signs 38 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a96142514296619421949854925491549562a4529542904142969254956242514051) = box36647_1_gram121_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a96142514296619421949854925491549562a4529542904142969254956242514051 box36647_1_gram121_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a96142514296619421949854925491549562 box36647_1_gram121_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a961 box36647_1_gram121_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a495a095908540855084985490548054956240518041a0215021 box36647_1_gram121_run24_eq (box36647_1_gram121_run32_eq))))

def box36647_1_gram121 : Tree 11 := .close 38 0x40a8a495a095908540855084985490548054956240518041a021502185a981a9925421549562a062a942a96142514296619421949854925491549562a4529542904142969254956242514051
private theorem box36647_1_gram121_checked : box36647_1_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram119_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram121_run (by decide +kernel)

def box36647_1_gram119 : Tree 11 := .split 37 0x429692549562429692549562429692549562429692549562429692549562925495629254429692544296925442764296927676a5a752425185a692a682a6749621a57465a26595647652 4 5 (26610279301584) box36647_1_gram120 box36647_1_gram121
private theorem box36647_1_gram119_checked : box36647_1_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram109_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram119_run box36647_1_gram119_left_eq box36647_1_gram119_right_eq box36647_1_gram120_checked box36647_1_gram121_checked

def box36647_1_gram109 : Tree 11 := .split 4 0xa9649864a4968694 5 6 (169159435637610) box36647_1_gram110 box36647_1_gram119
private theorem box36647_1_gram109_checked : box36647_1_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram108_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram109_run box36647_1_gram109_left_eq box36647_1_gram109_right_eq box36647_1_gram110_checked box36647_1_gram119_checked

private def box36647_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram108_right.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_1_gram122_run0 : Option (Grid 11) := box36647_1_gram122_run0Rows.map Grid.ofRows
private theorem box36647_1_gram122_run0_eq : (box36647_1_gram108_right.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_1_gram122_run0 := by decide +kernel

private theorem box36647_1_gram122_run : box36647_1_gram108_right.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_1_gram122_run0 :=
  box36647_1_gram122_run0_eq

private def box36647_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram122_run0 0 0 5 6 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram122_left : Option (Grid 11) := box36647_1_gram122_leftRows.map Grid.ofRows
private theorem box36647_1_gram122_left_eq : splitChild? row36647Orientation.signs box36647_1_gram122_run0 0 0 5 6 (169159435637610) false = box36647_1_gram122_left := by decide +kernel

private def box36647_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram122_run0 0 0 5 6 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram122_right : Option (Grid 11) := box36647_1_gram122_rightRows.map Grid.ofRows
private theorem box36647_1_gram122_right_eq : splitChild? row36647Orientation.signs box36647_1_gram122_run0 0 0 5 6 (169159435637610) true = box36647_1_gram122_right := by decide +kernel

private def box36647_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram122_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_1_gram123_run0 : Option (Grid 11) := box36647_1_gram123_run0Rows.map Grid.ofRows
private theorem box36647_1_gram123_run0_eq : (box36647_1_gram122_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_1_gram123_run0 := by decide +kernel

private theorem box36647_1_gram123_run : box36647_1_gram122_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_1_gram123_run0 :=
  box36647_1_gram123_run0_eq

private def box36647_1_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram123_run0 0 0 4 5 (26610279301584) false).map Grid.toRows)
private def box36647_1_gram123_left : Option (Grid 11) := box36647_1_gram123_leftRows.map Grid.ofRows
private theorem box36647_1_gram123_left_eq : splitChild? row36647Orientation.signs box36647_1_gram123_run0 0 0 4 5 (26610279301584) false = box36647_1_gram123_left := by decide +kernel

private def box36647_1_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram123_run0 0 0 4 5 (26610279301584) true).map Grid.toRows)
private def box36647_1_gram123_right : Option (Grid 11) := box36647_1_gram123_rightRows.map Grid.ofRows
private theorem box36647_1_gram123_right_eq : splitChild? row36647Orientation.signs box36647_1_gram123_run0 0 0 4 5 (26610279301584) true = box36647_1_gram123_right := by decide +kernel

private def box36647_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram123_left.bind (run row36647Orientation.signs 8 0x62546542425142a621a6a46561949154))).map Grid.toRows)
private def box36647_1_gram124_run0 : Option (Grid 11) := box36647_1_gram124_run0Rows.map Grid.ofRows
private theorem box36647_1_gram124_run0_eq : (box36647_1_gram123_left.bind (run row36647Orientation.signs 8 0x62546542425142a621a6a46561949154)) = box36647_1_gram124_run0 := by decide +kernel

private theorem box36647_1_gram124_run : box36647_1_gram123_left.bind (run row36647Orientation.signs 8 0x62546542425142a621a6a46561949154) = box36647_1_gram124_run0 :=
  box36647_1_gram124_run0_eq

def box36647_1_gram124 : Tree 11 := .close 8 0x62546542425142a621a6a46561949154
private theorem box36647_1_gram124_checked : box36647_1_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram123_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram124_run (by decide +kernel)

private def box36647_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram123_right.bind (run row36647Orientation.signs 8 0x6154546265424296615292a1a9614251216561949154615221a6619495649154))).map Grid.toRows)
private def box36647_1_gram125_run0 : Option (Grid 11) := box36647_1_gram125_run0Rows.map Grid.ofRows
private theorem box36647_1_gram125_run0_eq : (box36647_1_gram123_right.bind (run row36647Orientation.signs 8 0x6154546265424296615292a1a9614251216561949154615221a6619495649154)) = box36647_1_gram125_run0 := by decide +kernel

private def box36647_1_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram125_run0.bind (run row36647Orientation.signs 8 0x6154546265424296615292a1a9614251))).map Grid.toRows)
private def box36647_1_gram125_run8 : Option (Grid 11) := box36647_1_gram125_run8Rows.map Grid.ofRows
private theorem box36647_1_gram125_run8_eq : (box36647_1_gram125_run0.bind (run row36647Orientation.signs 8 0x6154546265424296615292a1a9614251)) = box36647_1_gram125_run8 := by decide +kernel

private theorem box36647_1_gram125_run : box36647_1_gram123_right.bind (run row36647Orientation.signs 16 0x6154546265424296615292a1a9614251216561949154615221a6619495649154) = box36647_1_gram125_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6154546265424296615292a1a9614251216561949154615221a6619495649154 box36647_1_gram125_run0_eq (box36647_1_gram125_run8_eq)

def box36647_1_gram125 : Tree 11 := .close 16 0x6154546265424296615292a1a9614251216561949154615221a6619495649154
private theorem box36647_1_gram125_checked : box36647_1_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram123_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram125_run (by decide +kernel)

def box36647_1_gram123 : Tree 11 := .split 3 0x615221a5a265 4 5 (26610279301584) box36647_1_gram124 box36647_1_gram125
private theorem box36647_1_gram123_checked : box36647_1_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram122_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram123_run box36647_1_gram123_left_eq box36647_1_gram123_right_eq box36647_1_gram124_checked box36647_1_gram125_checked

private def box36647_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram122_right.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254429692544276429692a1749676a59154a75261524251927621a5a26595647652))).map Grid.toRows)
private def box36647_1_gram126_run0 : Option (Grid 11) := box36647_1_gram126_run0Rows.map Grid.ofRows
private theorem box36647_1_gram126_run0_eq : (box36647_1_gram122_right.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254429692544276429692a1749676a59154a75261524251927621a5a26595647652)) = box36647_1_gram126_run0 := by decide +kernel

private def box36647_1_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram126_run0.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254429692544276429692a1749676a59154))).map Grid.toRows)
private def box36647_1_gram126_run8 : Option (Grid 11) := box36647_1_gram126_run8Rows.map Grid.ofRows
private theorem box36647_1_gram126_run8_eq : (box36647_1_gram126_run0.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254429692544276429692a1749676a59154)) = box36647_1_gram126_run8 := by decide +kernel

private def box36647_1_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram126_run8.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254))).map Grid.toRows)
private def box36647_1_gram126_run16 : Option (Grid 11) := box36647_1_gram126_run16Rows.map Grid.ofRows
private theorem box36647_1_gram126_run16_eq : (box36647_1_gram126_run8.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254)) = box36647_1_gram126_run16 := by decide +kernel

private def box36647_1_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram126_run16.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a6429686946194926491549562645250424296926492549562))).map Grid.toRows)
private def box36647_1_gram126_run24 : Option (Grid 11) := box36647_1_gram126_run24Rows.map Grid.ofRows
private theorem box36647_1_gram126_run24_eq : (box36647_1_gram126_run16.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a6429686946194926491549562645250424296926492549562)) = box36647_1_gram126_run24 := by decide +kernel

private def box36647_1_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram126_run24.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a64296869461949264))).map Grid.toRows)
private def box36647_1_gram126_run32 : Option (Grid 11) := box36647_1_gram126_run32Rows.map Grid.ofRows
private theorem box36647_1_gram126_run32_eq : (box36647_1_gram126_run24.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a64296869461949264)) = box36647_1_gram126_run32 := by decide +kernel

private def box36647_1_gram126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram126_run32.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a9614251))).map Grid.toRows)
private def box36647_1_gram126_run40 : Option (Grid 11) := box36647_1_gram126_run40Rows.map Grid.ofRows
private theorem box36647_1_gram126_run40_eq : (box36647_1_gram126_run32.bind (run row36647Orientation.signs 8 0x825421548054804185a981a92194986491549562645265425042a9614251)) = box36647_1_gram126_run40 := by decide +kernel

private def box36647_1_gram126_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram126_run40.bind (run row36647Orientation.signs 7 0x825421548054804185a981a92194))).map Grid.toRows)
private def box36647_1_gram126_run48 : Option (Grid 11) := box36647_1_gram126_run48Rows.map Grid.ofRows
private theorem box36647_1_gram126_run48_eq : (box36647_1_gram126_run40.bind (run row36647Orientation.signs 7 0x825421548054804185a981a92194)) = box36647_1_gram126_run48 := by decide +kernel

private theorem box36647_1_gram126_run : box36647_1_gram122_right.bind (run row36647Orientation.signs 55 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254429692544276429692a1749676a59154a75261524251927621a5a26595647652) = box36647_1_gram126_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254429692544276429692a1749676a59154a75261524251927621a5a26595647652 box36647_1_gram126_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254429692544276429692a1749676a59154 box36647_1_gram126_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254 box36647_1_gram126_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a6429686946194926491549562645250424296926492549562 box36647_1_gram126_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a64296869461949264 box36647_1_gram126_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x825421548054804185a981a92194986491549562645265425042a9614251 box36647_1_gram126_run40_eq (box36647_1_gram126_run48_eq))))))

private def box36647_1_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram126_run48 0 0 4 5 (26610279301584) false).map Grid.toRows)
private def box36647_1_gram126_left : Option (Grid 11) := box36647_1_gram126_leftRows.map Grid.ofRows
private theorem box36647_1_gram126_left_eq : splitChild? row36647Orientation.signs box36647_1_gram126_run48 0 0 4 5 (26610279301584) false = box36647_1_gram126_left := by decide +kernel

private def box36647_1_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram126_run48 0 0 4 5 (26610279301584) true).map Grid.toRows)
private def box36647_1_gram126_right : Option (Grid 11) := box36647_1_gram126_rightRows.map Grid.ofRows
private theorem box36647_1_gram126_right_eq : splitChild? row36647Orientation.signs box36647_1_gram126_run48 0 0 4 5 (26610279301584) true = box36647_1_gram126_right := by decide +kernel

private def box36647_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram126_left.bind (run row36647Orientation.signs 4 0x8041402181208210))).map Grid.toRows)
private def box36647_1_gram127_run0 : Option (Grid 11) := box36647_1_gram127_run0Rows.map Grid.ofRows
private theorem box36647_1_gram127_run0_eq : (box36647_1_gram126_left.bind (run row36647Orientation.signs 4 0x8041402181208210)) = box36647_1_gram127_run0 := by decide +kernel

private theorem box36647_1_gram127_run : box36647_1_gram126_left.bind (run row36647Orientation.signs 4 0x8041402181208210) = box36647_1_gram127_run0 :=
  box36647_1_gram127_run0_eq

def box36647_1_gram127 : Tree 11 := .close 4 0x8041402181208210
private theorem box36647_1_gram127_checked : box36647_1_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram126_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram127_run (by decide +kernel)

private def box36647_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram126_right.bind (run row36647Orientation.signs 4 0x8041402181208210))).map Grid.toRows)
private def box36647_1_gram128_run0 : Option (Grid 11) := box36647_1_gram128_run0Rows.map Grid.ofRows
private theorem box36647_1_gram128_run0_eq : (box36647_1_gram126_right.bind (run row36647Orientation.signs 4 0x8041402181208210)) = box36647_1_gram128_run0 := by decide +kernel

private theorem box36647_1_gram128_run : box36647_1_gram126_right.bind (run row36647Orientation.signs 4 0x8041402181208210) = box36647_1_gram128_run0 :=
  box36647_1_gram128_run0_eq

def box36647_1_gram128 : Tree 11 := .close 4 0x8041402181208210
private theorem box36647_1_gram128_checked : box36647_1_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram126_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram128_run (by decide +kernel)

def box36647_1_gram126 : Tree 11 := .split 55 0x825421548054804185a981a92194986491549562645265425042a96142514051215085a682a642968694619492649154956264525042429692649254956242969254956242969254956242969254429692544276429692a1749676a59154a75261524251927621a5a26595647652 4 5 (26610279301584) box36647_1_gram127 box36647_1_gram128
private theorem box36647_1_gram126_checked : box36647_1_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram122_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram126_run box36647_1_gram126_left_eq box36647_1_gram126_right_eq box36647_1_gram127_checked box36647_1_gram128_checked

def box36647_1_gram122 : Tree 11 := .split 2 0xa9649564 5 6 (169159435637610) box36647_1_gram123 box36647_1_gram126
private theorem box36647_1_gram122_checked : box36647_1_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram108_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram122_run box36647_1_gram122_left_eq box36647_1_gram122_right_eq box36647_1_gram123_checked box36647_1_gram126_checked

def box36647_1_gram108 : Tree 11 := .split 0 0x0 4 6 (-169159435637610) box36647_1_gram109 box36647_1_gram122
theorem box36647_1_gram108_checked : box36647_1_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram82_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram108_run box36647_1_gram108_left_eq box36647_1_gram108_right_eq box36647_1_gram109_checked box36647_1_gram122_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
