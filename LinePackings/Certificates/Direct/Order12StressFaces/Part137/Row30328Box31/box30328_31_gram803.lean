module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_31_gram803_run : box30328_31_gram802_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram802_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram802_left

private def box30328_31_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram802_left 0 0 5 7 (-112572254711389) false).map Grid.toRows)
private def box30328_31_gram803_left : Option (Grid 12) := box30328_31_gram803_leftRows.map Grid.ofRows
private theorem box30328_31_gram803_left_eq : splitChild? row30328Orientation.signs box30328_31_gram802_left 0 0 5 7 (-112572254711389) false = box30328_31_gram803_left := by decide +kernel

private def box30328_31_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram802_left 0 0 5 7 (-112572254711389) true).map Grid.toRows)
private def box30328_31_gram803_right : Option (Grid 12) := box30328_31_gram803_rightRows.map Grid.ofRows
private theorem box30328_31_gram803_right_eq : splitChild? row30328Orientation.signs box30328_31_gram802_left 0 0 5 7 (-112572254711389) true = box30328_31_gram803_right := by decide +kernel

private def box30328_31_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram803_left.bind (run row30328Orientation.signs 13 0xa2b5876563a26372a052327065b7b3a7b2a672a6a2b572b5ba75))).map Grid.toRows)
private def box30328_31_gram804_run0 : Option (Grid 12) := box30328_31_gram804_run0Rows.map Grid.ofRows
private theorem box30328_31_gram804_run0_eq : (box30328_31_gram803_left.bind (run row30328Orientation.signs 13 0xa2b5876563a26372a052327065b7b3a7b2a672a6a2b572b5ba75)) = box30328_31_gram804_run0 := by decide +kernel

private theorem box30328_31_gram804_run : box30328_31_gram803_left.bind (run row30328Orientation.signs 13 0xa2b5876563a26372a052327065b7b3a7b2a672a6a2b572b5ba75) = box30328_31_gram804_run0 :=
  box30328_31_gram804_run0_eq

private def box30328_31_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram804_run0 0 0 0 5 (198494310554348) false).map Grid.toRows)
private def box30328_31_gram804_left : Option (Grid 12) := box30328_31_gram804_leftRows.map Grid.ofRows
private theorem box30328_31_gram804_left_eq : splitChild? row30328Orientation.signs box30328_31_gram804_run0 0 0 0 5 (198494310554348) false = box30328_31_gram804_left := by decide +kernel

private def box30328_31_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram804_run0 0 0 0 5 (198494310554348) true).map Grid.toRows)
private def box30328_31_gram804_right : Option (Grid 12) := box30328_31_gram804_rightRows.map Grid.ofRows
private theorem box30328_31_gram804_right_eq : splitChild? row30328Orientation.signs box30328_31_gram804_run0 0 0 0 5 (198494310554348) true = box30328_31_gram804_right := by decide +kernel

private def box30328_31_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram804_left.bind (run row30328Orientation.signs 6 0x6372721071a5a152b0522150))).map Grid.toRows)
private def box30328_31_gram805_run0 : Option (Grid 12) := box30328_31_gram805_run0Rows.map Grid.ofRows
private theorem box30328_31_gram805_run0_eq : (box30328_31_gram804_left.bind (run row30328Orientation.signs 6 0x6372721071a5a152b0522150)) = box30328_31_gram805_run0 := by decide +kernel

private theorem box30328_31_gram805_run : box30328_31_gram804_left.bind (run row30328Orientation.signs 6 0x6372721071a5a152b0522150) = box30328_31_gram805_run0 :=
  box30328_31_gram805_run0_eq

private def box30328_31_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram805_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram805_left : Option (Grid 12) := box30328_31_gram805_leftRows.map Grid.ofRows
private theorem box30328_31_gram805_left_eq : splitChild? row30328Orientation.signs box30328_31_gram805_run0 0 0 0 7 (86448839603442) false = box30328_31_gram805_left := by decide +kernel

private def box30328_31_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram805_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram805_right : Option (Grid 12) := box30328_31_gram805_rightRows.map Grid.ofRows
private theorem box30328_31_gram805_right_eq : splitChild? row30328Orientation.signs box30328_31_gram805_run0 0 0 0 7 (86448839603442) true = box30328_31_gram805_right := by decide +kernel

private def box30328_31_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram805_left.bind (run row30328Orientation.signs 14 0xb376867363b8867363b8b37663b8b376867387656370652060727210))).map Grid.toRows)
private def box30328_31_gram806_run0 : Option (Grid 12) := box30328_31_gram806_run0Rows.map Grid.ofRows
private theorem box30328_31_gram806_run0_eq : (box30328_31_gram805_left.bind (run row30328Orientation.signs 14 0xb376867363b8867363b8b37663b8b376867387656370652060727210)) = box30328_31_gram806_run0 := by decide +kernel

private theorem box30328_31_gram806_run : box30328_31_gram805_left.bind (run row30328Orientation.signs 14 0xb376867363b8867363b8b37663b8b376867387656370652060727210) = box30328_31_gram806_run0 :=
  box30328_31_gram806_run0_eq

private def box30328_31_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram806_run0 0 0 5 7 (-121754424641364) false).map Grid.toRows)
private def box30328_31_gram806_left : Option (Grid 12) := box30328_31_gram806_leftRows.map Grid.ofRows
private theorem box30328_31_gram806_left_eq : splitChild? row30328Orientation.signs box30328_31_gram806_run0 0 0 5 7 (-121754424641364) false = box30328_31_gram806_left := by decide +kernel

private def box30328_31_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram806_run0 0 0 5 7 (-121754424641364) true).map Grid.toRows)
private def box30328_31_gram806_right : Option (Grid 12) := box30328_31_gram806_rightRows.map Grid.ofRows
private theorem box30328_31_gram806_right_eq : splitChild? row30328Orientation.signs box30328_31_gram806_run0 0 0 5 7 (-121754424641364) true = box30328_31_gram806_right := by decide +kernel

private def box30328_31_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram806_left.bind (run row30328Orientation.signs 32 0x8752873285323270726076307230532063a832a8a8b7a3b782b6a2b58675b27587656073726387326532a6b082a08730b3105310321063b882b68673807380a2a072b052b071a05163703170b31063b8a8b782b6b376a2b5b1a5b275a17587658673657231726072b052b07132707120721063b865b7b3a772b5b1a571a5ba75b2758765))).map Grid.toRows)
private def box30328_31_gram807_run0 : Option (Grid 12) := box30328_31_gram807_run0Rows.map Grid.ofRows
private theorem box30328_31_gram807_run0_eq : (box30328_31_gram806_left.bind (run row30328Orientation.signs 32 0x8752873285323270726076307230532063a832a8a8b7a3b782b6a2b58675b27587656073726387326532a6b082a08730b3105310321063b882b68673807380a2a072b052b071a05163703170b31063b8a8b782b6b376a2b5b1a5b275a17587658673657231726072b052b07132707120721063b865b7b3a772b5b1a571a5ba75b2758765)) = box30328_31_gram807_run0 := by decide +kernel

private def box30328_31_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram807_run0.bind (run row30328Orientation.signs 32 0x8752873285323270726076307230532063a832a8a8b7a3b782b6a2b58675b27587656073726387326532a6b082a08730b3105310321063b882b68673807380a2a072b052))).map Grid.toRows)
private def box30328_31_gram807_run32 : Option (Grid 12) := box30328_31_gram807_run32Rows.map Grid.ofRows
private theorem box30328_31_gram807_run32_eq : (box30328_31_gram807_run0.bind (run row30328Orientation.signs 32 0x8752873285323270726076307230532063a832a8a8b7a3b782b6a2b58675b27587656073726387326532a6b082a08730b3105310321063b882b68673807380a2a072b052)) = box30328_31_gram807_run32 := by decide +kernel

private def box30328_31_gram807_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram807_run32.bind (run row30328Orientation.signs 2 0x87528732))).map Grid.toRows)
private def box30328_31_gram807_run64 : Option (Grid 12) := box30328_31_gram807_run64Rows.map Grid.ofRows
private theorem box30328_31_gram807_run64_eq : (box30328_31_gram807_run32.bind (run row30328Orientation.signs 2 0x87528732)) = box30328_31_gram807_run64 := by decide +kernel

private theorem box30328_31_gram807_run : box30328_31_gram806_left.bind (run row30328Orientation.signs 66 0x8752873285323270726076307230532063a832a8a8b7a3b782b6a2b58675b27587656073726387326532a6b082a08730b3105310321063b882b68673807380a2a072b052b071a05163703170b31063b8a8b782b6b376a2b5b1a5b275a17587658673657231726072b052b07132707120721063b865b7b3a772b5b1a571a5ba75b2758765) = box30328_31_gram807_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x8752873285323270726076307230532063a832a8a8b7a3b782b6a2b58675b27587656073726387326532a6b082a08730b3105310321063b882b68673807380a2a072b052b071a05163703170b31063b8a8b782b6b376a2b5b1a5b275a17587658673657231726072b052b07132707120721063b865b7b3a772b5b1a571a5ba75b2758765 box30328_31_gram807_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x8752873285323270726076307230532063a832a8a8b7a3b782b6a2b58675b27587656073726387326532a6b082a08730b3105310321063b882b68673807380a2a072b052 box30328_31_gram807_run32_eq (box30328_31_gram807_run64_eq))

def box30328_31_gram807 : Tree 12 := .close 66 0x8752873285323270726076307230532063a832a8a8b7a3b782b6a2b58675b27587656073726387326532a6b082a08730b3105310321063b882b68673807380a2a072b052b071a05163703170b31063b8a8b782b6b376a2b5b1a5b275a17587658673657231726072b052b07132707120721063b865b7b3a772b5b1a571a5ba75b2758765
private theorem box30328_31_gram807_checked : box30328_31_gram807.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram806_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram807_run (by decide +kernel)

private def box30328_31_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram806_right.bind (run row30328Orientation.signs 32 0x7630632032a8a8b7a3b782b68765867360736052a832637087306520b31063b882b6b376876586738073607380a26572a37231726072b052b07132707120721063b8a8b765b7b3a782b6b2a6a2b572b5b1a571a5ba7587656572))).map Grid.toRows)
private def box30328_31_gram808_run0 : Option (Grid 12) := box30328_31_gram808_run0Rows.map Grid.ofRows
private theorem box30328_31_gram808_run0_eq : (box30328_31_gram806_right.bind (run row30328Orientation.signs 32 0x7630632032a8a8b7a3b782b68765867360736052a832637087306520b31063b882b6b376876586738073607380a26572a37231726072b052b07132707120721063b8a8b765b7b3a782b6b2a6a2b572b5b1a571a5ba7587656572)) = box30328_31_gram808_run0 := by decide +kernel

private def box30328_31_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram808_run0.bind (run row30328Orientation.signs 13 0x7630632032a8a8b7a3b782b68765867360736052a83263708730))).map Grid.toRows)
private def box30328_31_gram808_run32 : Option (Grid 12) := box30328_31_gram808_run32Rows.map Grid.ofRows
private theorem box30328_31_gram808_run32_eq : (box30328_31_gram808_run0.bind (run row30328Orientation.signs 13 0x7630632032a8a8b7a3b782b68765867360736052a83263708730)) = box30328_31_gram808_run32 := by decide +kernel

private theorem box30328_31_gram808_run : box30328_31_gram806_right.bind (run row30328Orientation.signs 45 0x7630632032a8a8b7a3b782b68765867360736052a832637087306520b31063b882b6b376876586738073607380a26572a37231726072b052b07132707120721063b8a8b765b7b3a782b6b2a6a2b572b5b1a571a5ba7587656572) = box30328_31_gram808_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x7630632032a8a8b7a3b782b68765867360736052a832637087306520b31063b882b6b376876586738073607380a26572a37231726072b052b07132707120721063b8a8b765b7b3a782b6b2a6a2b572b5b1a571a5ba7587656572 box30328_31_gram808_run0_eq (box30328_31_gram808_run32_eq)

def box30328_31_gram808 : Tree 12 := .close 45 0x7630632032a8a8b7a3b782b68765867360736052a832637087306520b31063b882b6b376876586738073607380a26572a37231726072b052b07132707120721063b8a8b765b7b3a782b6b2a6a2b572b5b1a571a5ba7587656572
private theorem box30328_31_gram808_checked : box30328_31_gram808.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram806_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram808_run (by decide +kernel)

def box30328_31_gram806 : Tree 12 := .split 14 0xb376867363b8867363b8b37663b8b376867387656370652060727210 5 7 (-121754424641364) box30328_31_gram807 box30328_31_gram808
private theorem box30328_31_gram806_checked : box30328_31_gram806.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram805_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram806_run box30328_31_gram806_left_eq box30328_31_gram806_right_eq box30328_31_gram807_checked box30328_31_gram808_checked

private def box30328_31_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram805_right.bind (run row30328Orientation.signs 18 0x82b6b37663b8b376867363b8b376867363b8b37663b8b37686736370607272a0a0738073))).map Grid.toRows)
private def box30328_31_gram809_run0 : Option (Grid 12) := box30328_31_gram809_run0Rows.map Grid.ofRows
private theorem box30328_31_gram809_run0_eq : (box30328_31_gram805_right.bind (run row30328Orientation.signs 18 0x82b6b37663b8b376867363b8b376867363b8b37663b8b37686736370607272a0a0738073)) = box30328_31_gram809_run0 := by decide +kernel

private theorem box30328_31_gram809_run : box30328_31_gram805_right.bind (run row30328Orientation.signs 18 0x82b6b37663b8b376867363b8b376867363b8b37663b8b37686736370607272a0a0738073) = box30328_31_gram809_run0 :=
  box30328_31_gram809_run0_eq

private def box30328_31_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram809_run0 0 0 5 7 (-121754424641364) false).map Grid.toRows)
private def box30328_31_gram809_left : Option (Grid 12) := box30328_31_gram809_leftRows.map Grid.ofRows
private theorem box30328_31_gram809_left_eq : splitChild? row30328Orientation.signs box30328_31_gram809_run0 0 0 5 7 (-121754424641364) false = box30328_31_gram809_left := by decide +kernel

private def box30328_31_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram809_run0 0 0 5 7 (-121754424641364) true).map Grid.toRows)
private def box30328_31_gram809_right : Option (Grid 12) := box30328_31_gram809_rightRows.map Grid.ofRows
private theorem box30328_31_gram809_right_eq : splitChild? row30328Orientation.signs box30328_31_gram809_run0 0 0 5 7 (-121754424641364) true = box30328_31_gram809_right := by decide +kernel

private def box30328_31_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram809_left.bind (run row30328Orientation.signs 32 0x852082b68673807380a282a06370873063b8a8b782b6b376a2b5a0b58675876580736073b0526052b25187b063708730652063b8b376b1a5b0a586738073607380a26072a15282a072a063b8a8b765b7b3a7a2b572b5a0b5b0a5ba75b27587658673))).map Grid.toRows)
private def box30328_31_gram810_run0 : Option (Grid 12) := box30328_31_gram810_run0Rows.map Grid.ofRows
private theorem box30328_31_gram810_run0_eq : (box30328_31_gram809_left.bind (run row30328Orientation.signs 32 0x852082b68673807380a282a06370873063b8a8b782b6b376a2b5a0b58675876580736073b0526052b25187b063708730652063b8b376b1a5b0a586738073607380a26072a15282a072a063b8a8b765b7b3a7a2b572b5a0b5b0a5ba75b27587658673)) = box30328_31_gram810_run0 := by decide +kernel

private def box30328_31_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram810_run0.bind (run row30328Orientation.signs 17 0x852082b68673807380a282a06370873063b8a8b782b6b376a2b5a0b5867587658073))).map Grid.toRows)
private def box30328_31_gram810_run32 : Option (Grid 12) := box30328_31_gram810_run32Rows.map Grid.ofRows
private theorem box30328_31_gram810_run32_eq : (box30328_31_gram810_run0.bind (run row30328Orientation.signs 17 0x852082b68673807380a282a06370873063b8a8b782b6b376a2b5a0b5867587658073)) = box30328_31_gram810_run32 := by decide +kernel

private theorem box30328_31_gram810_run : box30328_31_gram809_left.bind (run row30328Orientation.signs 49 0x852082b68673807380a282a06370873063b8a8b782b6b376a2b5a0b58675876580736073b0526052b25187b063708730652063b8b376b1a5b0a586738073607380a26072a15282a072a063b8a8b765b7b3a7a2b572b5a0b5b0a5ba75b27587658673) = box30328_31_gram810_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x852082b68673807380a282a06370873063b8a8b782b6b376a2b5a0b58675876580736073b0526052b25187b063708730652063b8b376b1a5b0a586738073607380a26072a15282a072a063b8a8b765b7b3a7a2b572b5a0b5b0a5ba75b27587658673 box30328_31_gram810_run0_eq (box30328_31_gram810_run32_eq)

def box30328_31_gram810 : Tree 12 := .close 49 0x852082b68673807380a282a06370873063b8a8b782b6b376a2b5a0b58675876580736073b0526052b25187b063708730652063b8b376b1a5b0a586738073607380a26072a15282a072a063b8a8b765b7b3a7a2b572b5a0b5b0a5ba75b27587658673
private theorem box30328_31_gram810_checked : box30328_31_gram810.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram809_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram810_run (by decide +kernel)

private def box30328_31_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram809_right.bind (run row30328Orientation.signs 19 0x87638752873263703270726087307620607380a2605282a063b8a8b765b765a7b3a772b5ba75))).map Grid.toRows)
private def box30328_31_gram811_run0 : Option (Grid 12) := box30328_31_gram811_run0Rows.map Grid.ofRows
private theorem box30328_31_gram811_run0_eq : (box30328_31_gram809_right.bind (run row30328Orientation.signs 19 0x87638752873263703270726087307620607380a2605282a063b8a8b765b765a7b3a772b5ba75)) = box30328_31_gram811_run0 := by decide +kernel

private theorem box30328_31_gram811_run : box30328_31_gram809_right.bind (run row30328Orientation.signs 19 0x87638752873263703270726087307620607380a2605282a063b8a8b765b765a7b3a772b5ba75) = box30328_31_gram811_run0 :=
  box30328_31_gram811_run0_eq

def box30328_31_gram811 : Tree 12 := .close 19 0x87638752873263703270726087307620607380a2605282a063b8a8b765b765a7b3a772b5ba75
private theorem box30328_31_gram811_checked : box30328_31_gram811.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram809_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram811_run (by decide +kernel)

def box30328_31_gram809 : Tree 12 := .split 18 0x82b6b37663b8b376867363b8b376867363b8b37663b8b37686736370607272a0a0738073 5 7 (-121754424641364) box30328_31_gram810 box30328_31_gram811
private theorem box30328_31_gram809_checked : box30328_31_gram809.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram805_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram809_run box30328_31_gram809_left_eq box30328_31_gram809_right_eq box30328_31_gram810_checked box30328_31_gram811_checked

def box30328_31_gram805 : Tree 12 := .split 6 0x6372721071a5a152b0522150 0 7 (86448839603442) box30328_31_gram806 box30328_31_gram809
private theorem box30328_31_gram805_checked : box30328_31_gram805.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram804_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram805_run box30328_31_gram805_left_eq box30328_31_gram805_right_eq box30328_31_gram806_checked box30328_31_gram809_checked

private def box30328_31_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram804_right.bind (run row30328Orientation.signs 7 0x867587656520a152a05260522150))).map Grid.toRows)
private def box30328_31_gram812_run0 : Option (Grid 12) := box30328_31_gram812_run0Rows.map Grid.ofRows
private theorem box30328_31_gram812_run0_eq : (box30328_31_gram804_right.bind (run row30328Orientation.signs 7 0x867587656520a152a05260522150)) = box30328_31_gram812_run0 := by decide +kernel

private theorem box30328_31_gram812_run : box30328_31_gram804_right.bind (run row30328Orientation.signs 7 0x867587656520a152a05260522150) = box30328_31_gram812_run0 :=
  box30328_31_gram812_run0_eq

private def box30328_31_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram812_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram812_left : Option (Grid 12) := box30328_31_gram812_leftRows.map Grid.ofRows
private theorem box30328_31_gram812_left_eq : splitChild? row30328Orientation.signs box30328_31_gram812_run0 0 0 0 7 (86448839603442) false = box30328_31_gram812_left := by decide +kernel

private def box30328_31_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram812_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram812_right : Option (Grid 12) := box30328_31_gram812_rightRows.map Grid.ofRows
private theorem box30328_31_gram812_right_eq : splitChild? row30328Orientation.signs box30328_31_gram812_run0 0 0 0 7 (86448839603442) true = box30328_31_gram812_right := by decide +kernel

private def box30328_31_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram812_left.bind (run row30328Orientation.signs 13 0x63b8b376867363b8b37663b8b3768765637065206372607272a0))).map Grid.toRows)
private def box30328_31_gram813_run0 : Option (Grid 12) := box30328_31_gram813_run0Rows.map Grid.ofRows
private theorem box30328_31_gram813_run0_eq : (box30328_31_gram812_left.bind (run row30328Orientation.signs 13 0x63b8b376867363b8b37663b8b3768765637065206372607272a0)) = box30328_31_gram813_run0 := by decide +kernel

private theorem box30328_31_gram813_run : box30328_31_gram812_left.bind (run row30328Orientation.signs 13 0x63b8b376867363b8b37663b8b3768765637065206372607272a0) = box30328_31_gram813_run0 :=
  box30328_31_gram813_run0_eq

private def box30328_31_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram813_run0 0 0 5 7 (-121754424641364) false).map Grid.toRows)
private def box30328_31_gram813_left : Option (Grid 12) := box30328_31_gram813_leftRows.map Grid.ofRows
private theorem box30328_31_gram813_left_eq : splitChild? row30328Orientation.signs box30328_31_gram813_run0 0 0 5 7 (-121754424641364) false = box30328_31_gram813_left := by decide +kernel

private def box30328_31_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram813_run0 0 0 5 7 (-121754424641364) true).map Grid.toRows)
private def box30328_31_gram813_right : Option (Grid 12) := box30328_31_gram813_rightRows.map Grid.ofRows
private theorem box30328_31_gram813_right_eq : splitChild? row30328Orientation.signs box30328_31_gram813_run0 0 0 5 7 (-121754424641364) true = box30328_31_gram813_right := by decide +kernel

private def box30328_31_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram813_left.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a06370652063b8a8b782b6b376a2b572b5b1a5876586736072a152b2516370652063b8b9a692a6b376a2b572b5b1a58765867380736072a152b251721095ba63b8a6b765b7b3a7b376a2b572b5b1a571a5ba75))).map Grid.toRows)
private def box30328_31_gram814_run0 : Option (Grid 12) := box30328_31_gram814_run0Rows.map Grid.ofRows
private theorem box30328_31_gram814_run0_eq : (box30328_31_gram813_left.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a06370652063b8a8b782b6b376a2b572b5b1a5876586736072a152b2516370652063b8b9a692a6b376a2b572b5b1a58765867380736072a152b251721095ba63b8a6b765b7b3a7b376a2b572b5b1a571a5ba75)) = box30328_31_gram814_run0 := by decide +kernel

private def box30328_31_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram814_run0.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a06370652063b8a8b782b6b376a2b572b5b1a5))).map Grid.toRows)
private def box30328_31_gram814_run32 : Option (Grid 12) := box30328_31_gram814_run32Rows.map Grid.ofRows
private theorem box30328_31_gram814_run32_eq : (box30328_31_gram814_run0.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a06370652063b8a8b782b6b376a2b572b5b1a5)) = box30328_31_gram814_run32 := by decide +kernel

private def box30328_31_gram814_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram814_run32.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072))).map Grid.toRows)
private def box30328_31_gram814_run64 : Option (Grid 12) := box30328_31_gram814_run64Rows.map Grid.ofRows
private theorem box30328_31_gram814_run64_eq : (box30328_31_gram814_run32.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072)) = box30328_31_gram814_run64 := by decide +kernel

private def box30328_31_gram814_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram814_run64.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a06370))).map Grid.toRows)
private def box30328_31_gram814_run96 : Option (Grid 12) := box30328_31_gram814_run96Rows.map Grid.ofRows
private theorem box30328_31_gram814_run96_eq : (box30328_31_gram814_run64.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a06370)) = box30328_31_gram814_run96 := by decide +kernel

private def box30328_31_gram814_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram814_run96.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b051))).map Grid.toRows)
private def box30328_31_gram814_run128 : Option (Grid 12) := box30328_31_gram814_run128Rows.map Grid.ofRows
private theorem box30328_31_gram814_run128_eq : (box30328_31_gram814_run96.bind (run row30328Orientation.signs 32 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b051)) = box30328_31_gram814_run128 := by decide +kernel

private def box30328_31_gram814_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram814_run128.bind (run row30328Orientation.signs 1 0x98ba))).map Grid.toRows)
private def box30328_31_gram814_run160 : Option (Grid 12) := box30328_31_gram814_run160Rows.map Grid.ofRows
private theorem box30328_31_gram814_run160_eq : (box30328_31_gram814_run128.bind (run row30328Orientation.signs 1 0x98ba)) = box30328_31_gram814_run160 := by decide +kernel

private theorem box30328_31_gram814_run : box30328_31_gram813_left.bind (run row30328Orientation.signs 161 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a06370652063b8a8b782b6b376a2b572b5b1a5876586736072a152b2516370652063b8b9a692a6b376a2b572b5b1a58765867380736072a152b251721095ba63b8a6b765b7b3a7b376a2b572b5b1a571a5ba75) = box30328_31_gram814_run160 :=
  run_from_eq row30328Orientation.signs 32 129 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a06370652063b8a8b782b6b376a2b572b5b1a5876586736072a152b2516370652063b8b9a692a6b376a2b572b5b1a58765867380736072a152b251721095ba63b8a6b765b7b3a7b376a2b572b5b1a571a5ba75 box30328_31_gram814_run0_eq (run_from_eq row30328Orientation.signs 32 97 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a06370652063b8a8b782b6b376a2b572b5b1a5 box30328_31_gram814_run32_eq (run_from_eq row30328Orientation.signs 32 65 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072 box30328_31_gram814_run64_eq (run_from_eq row30328Orientation.signs 32 33 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a06370 box30328_31_gram814_run96_eq (run_from_eq row30328Orientation.signs 32 1 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b051 box30328_31_gram814_run128_eq (box30328_31_gram814_run160_eq)))))

private def box30328_31_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram814_run160 0 0 0 5 (204096584101893) false).map Grid.toRows)
private def box30328_31_gram814_left : Option (Grid 12) := box30328_31_gram814_leftRows.map Grid.ofRows
private theorem box30328_31_gram814_left_eq : splitChild? row30328Orientation.signs box30328_31_gram814_run160 0 0 0 5 (204096584101893) false = box30328_31_gram814_left := by decide +kernel

private def box30328_31_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram814_run160 0 0 0 5 (204096584101893) true).map Grid.toRows)
private def box30328_31_gram814_right : Option (Grid 12) := box30328_31_gram814_rightRows.map Grid.ofRows
private theorem box30328_31_gram814_right_eq : splitChild? row30328Orientation.signs box30328_31_gram814_run160 0 0 0 5 (204096584101893) true = box30328_31_gram814_right := by decide +kernel

private def box30328_31_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram814_left.bind (run row30328Orientation.signs 32 0xb921b960b2a792a67285918491a291728172a15292b190b19051a6b087307120721098baa8b782b6a2b572858675876581949184807390a280a291728172b052b251a05187b02150873065207120))).map Grid.toRows)
private def box30328_31_gram815_run0 : Option (Grid 12) := box30328_31_gram815_run0Rows.map Grid.ofRows
private theorem box30328_31_gram815_run0_eq : (box30328_31_gram814_left.bind (run row30328Orientation.signs 32 0xb921b960b2a792a67285918491a291728172a15292b190b19051a6b087307120721098baa8b782b6a2b572858675876581949184807390a280a291728172b052b251a05187b02150873065207120)) = box30328_31_gram815_run0 := by decide +kernel

private def box30328_31_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram815_run0.bind (run row30328Orientation.signs 7 0xb921b960b2a792a67285918491a2))).map Grid.toRows)
private def box30328_31_gram815_run32 : Option (Grid 12) := box30328_31_gram815_run32Rows.map Grid.ofRows
private theorem box30328_31_gram815_run32_eq : (box30328_31_gram815_run0.bind (run row30328Orientation.signs 7 0xb921b960b2a792a67285918491a2)) = box30328_31_gram815_run32 := by decide +kernel

private theorem box30328_31_gram815_run : box30328_31_gram814_left.bind (run row30328Orientation.signs 39 0xb921b960b2a792a67285918491a291728172a15292b190b19051a6b087307120721098baa8b782b6a2b572858675876581949184807390a280a291728172b052b251a05187b02150873065207120) = box30328_31_gram815_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xb921b960b2a792a67285918491a291728172a15292b190b19051a6b087307120721098baa8b782b6a2b572858675876581949184807390a280a291728172b052b251a05187b02150873065207120 box30328_31_gram815_run0_eq (box30328_31_gram815_run32_eq)

def box30328_31_gram815 : Tree 12 := .close 39 0xb921b960b2a792a67285918491a291728172a15292b190b19051a6b087307120721098baa8b782b6a2b572858675876581949184807390a280a291728172b052b251a05187b02150873065207120
private theorem box30328_31_gram815_checked : box30328_31_gram815.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram814_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram815_run (by decide +kernel)

private def box30328_31_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram814_right.bind (run row30328Orientation.signs 29 0x918498a29172817292b1b25182a08730712098baa8b782b6a2b572b5b1a57285867587658194918480a291728172a152b2512150873065207120))).map Grid.toRows)
private def box30328_31_gram816_run0 : Option (Grid 12) := box30328_31_gram816_run0Rows.map Grid.ofRows
private theorem box30328_31_gram816_run0_eq : (box30328_31_gram814_right.bind (run row30328Orientation.signs 29 0x918498a29172817292b1b25182a08730712098baa8b782b6a2b572b5b1a57285867587658194918480a291728172a152b2512150873065207120)) = box30328_31_gram816_run0 := by decide +kernel

private theorem box30328_31_gram816_run : box30328_31_gram814_right.bind (run row30328Orientation.signs 29 0x918498a29172817292b1b25182a08730712098baa8b782b6a2b572b5b1a57285867587658194918480a291728172a152b2512150873065207120) = box30328_31_gram816_run0 :=
  box30328_31_gram816_run0_eq

def box30328_31_gram816 : Tree 12 := .close 29 0x918498a29172817292b1b25182a08730712098baa8b782b6a2b572b5b1a57285867587658194918480a291728172a152b2512150873065207120
private theorem box30328_31_gram816_checked : box30328_31_gram816.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram814_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram816_run (by decide +kernel)

def box30328_31_gram814 : Tree 12 := .split 161 0x98baa8b7658782b672858673807397a280a2607287b082a063708730a8b782b672858673807380a2607287b082a0873063b8a8b782b6b37672858673807380a2b05187b082a0873063b8a8b782b6b376b1a58673807380a287b082a06370873063b8a8b780a26072a152b05182a08730a8b782b6b37687658673807380a282a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a063708730652063b8a8b782b6b376a2b572b5b1a587658673807380a26072a152a052b25182a06370652063b8a8b782b6b376a2b572b5b1a5876586736072a152b2516370652063b8b9a692a6b376a2b572b5b1a58765867380736072a152b251721095ba63b8a6b765b7b3a7b376a2b572b5b1a571a5ba75 0 5 (204096584101893) box30328_31_gram815 box30328_31_gram816
private theorem box30328_31_gram814_checked : box30328_31_gram814.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram813_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram814_run box30328_31_gram814_left_eq box30328_31_gram814_right_eq box30328_31_gram815_checked box30328_31_gram816_checked

private def box30328_31_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram813_right.bind (run row30328Orientation.signs 32 0x63a8a8b7a6b7a3b787b6b37676b57685867587656370873065208073607380a2605282a06370652063b8a8b782b6b376876586738073607360526370652063b8a8b6b3768765867360a2a05263b8a6b765b765a7b3a7b376a2b5ba758765))).map Grid.toRows)
private def box30328_31_gram817_run0 : Option (Grid 12) := box30328_31_gram817_run0Rows.map Grid.ofRows
private theorem box30328_31_gram817_run0_eq : (box30328_31_gram813_right.bind (run row30328Orientation.signs 32 0x63a8a8b7a6b7a3b787b6b37676b57685867587656370873065208073607380a2605282a06370652063b8a8b782b6b376876586738073607360526370652063b8a8b6b3768765867360a2a05263b8a6b765b765a7b3a7b376a2b5ba758765)) = box30328_31_gram817_run0 := by decide +kernel

private def box30328_31_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram817_run0.bind (run row30328Orientation.signs 15 0x63a8a8b7a6b7a3b787b6b37676b576858675876563708730652080736073))).map Grid.toRows)
private def box30328_31_gram817_run32 : Option (Grid 12) := box30328_31_gram817_run32Rows.map Grid.ofRows
private theorem box30328_31_gram817_run32_eq : (box30328_31_gram817_run0.bind (run row30328Orientation.signs 15 0x63a8a8b7a6b7a3b787b6b37676b576858675876563708730652080736073)) = box30328_31_gram817_run32 := by decide +kernel

private theorem box30328_31_gram817_run : box30328_31_gram813_right.bind (run row30328Orientation.signs 47 0x63a8a8b7a6b7a3b787b6b37676b57685867587656370873065208073607380a2605282a06370652063b8a8b782b6b376876586738073607360526370652063b8a8b6b3768765867360a2a05263b8a6b765b765a7b3a7b376a2b5ba758765) = box30328_31_gram817_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x63a8a8b7a6b7a3b787b6b37676b57685867587656370873065208073607380a2605282a06370652063b8a8b782b6b376876586738073607360526370652063b8a8b6b3768765867360a2a05263b8a6b765b765a7b3a7b376a2b5ba758765 box30328_31_gram817_run0_eq (box30328_31_gram817_run32_eq)

def box30328_31_gram817 : Tree 12 := .close 47 0x63a8a8b7a6b7a3b787b6b37676b57685867587656370873065208073607380a2605282a06370652063b8a8b782b6b376876586738073607360526370652063b8a8b6b3768765867360a2a05263b8a6b765b765a7b3a7b376a2b5ba758765
private theorem box30328_31_gram817_checked : box30328_31_gram817.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram813_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram817_run (by decide +kernel)

def box30328_31_gram813 : Tree 12 := .split 13 0x63b8b376867363b8b37663b8b3768765637065206372607272a0 5 7 (-121754424641364) box30328_31_gram814 box30328_31_gram817
private theorem box30328_31_gram813_checked : box30328_31_gram813.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram812_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram813_run box30328_31_gram813_left_eq box30328_31_gram813_right_eq box30328_31_gram814_checked box30328_31_gram817_checked

private def box30328_31_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram812_right.bind (run row30328Orientation.signs 32 0x728082708730872082b672858673807380a2a87282a06370873063b8a8b782b6b376876586738073607380a2605282a06370652063b8a8b782b6b37687658673607363708730652063b8b3768673607380a282a063b882b6b3768673807363b8a8b7b37687658673a85363706520531063b8b3768673607272a0a370312063b8b376a073637053703270))).map Grid.toRows)
private def box30328_31_gram818_run0 : Option (Grid 12) := box30328_31_gram818_run0Rows.map Grid.ofRows
private theorem box30328_31_gram818_run0_eq : (box30328_31_gram812_right.bind (run row30328Orientation.signs 32 0x728082708730872082b672858673807380a2a87282a06370873063b8a8b782b6b376876586738073607380a2605282a06370652063b8a8b782b6b37687658673607363708730652063b8b3768673607380a282a063b882b6b3768673807363b8a8b7b37687658673a85363706520531063b8b3768673607272a0a370312063b8b376a073637053703270)) = box30328_31_gram818_run0 := by decide +kernel

private def box30328_31_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram818_run0.bind (run row30328Orientation.signs 32 0x728082708730872082b672858673807380a2a87282a06370873063b8a8b782b6b376876586738073607380a2605282a06370652063b8a8b782b6b37687658673607363708730652063b8))).map Grid.toRows)
private def box30328_31_gram818_run32 : Option (Grid 12) := box30328_31_gram818_run32Rows.map Grid.ofRows
private theorem box30328_31_gram818_run32_eq : (box30328_31_gram818_run0.bind (run row30328Orientation.signs 32 0x728082708730872082b672858673807380a2a87282a06370873063b8a8b782b6b376876586738073607380a2605282a06370652063b8a8b782b6b37687658673607363708730652063b8)) = box30328_31_gram818_run32 := by decide +kernel

private def box30328_31_gram818_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram818_run32.bind (run row30328Orientation.signs 5 0x728082708730872082b6))).map Grid.toRows)
private def box30328_31_gram818_run64 : Option (Grid 12) := box30328_31_gram818_run64Rows.map Grid.ofRows
private theorem box30328_31_gram818_run64_eq : (box30328_31_gram818_run32.bind (run row30328Orientation.signs 5 0x728082708730872082b6)) = box30328_31_gram818_run64 := by decide +kernel

private theorem box30328_31_gram818_run : box30328_31_gram812_right.bind (run row30328Orientation.signs 69 0x728082708730872082b672858673807380a2a87282a06370873063b8a8b782b6b376876586738073607380a2605282a06370652063b8a8b782b6b37687658673607363708730652063b8b3768673607380a282a063b882b6b3768673807363b8a8b7b37687658673a85363706520531063b8b3768673607272a0a370312063b8b376a073637053703270) = box30328_31_gram818_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x728082708730872082b672858673807380a2a87282a06370873063b8a8b782b6b376876586738073607380a2605282a06370652063b8a8b782b6b37687658673607363708730652063b8b3768673607380a282a063b882b6b3768673807363b8a8b7b37687658673a85363706520531063b8b3768673607272a0a370312063b8b376a073637053703270 box30328_31_gram818_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x728082708730872082b672858673807380a2a87282a06370873063b8a8b782b6b376876586738073607380a2605282a06370652063b8a8b782b6b37687658673607363708730652063b8 box30328_31_gram818_run32_eq (box30328_31_gram818_run64_eq))

def box30328_31_gram818 : Tree 12 := .close 69 0x728082708730872082b672858673807380a2a87282a06370873063b8a8b782b6b376876586738073607380a2605282a06370652063b8a8b782b6b37687658673607363708730652063b8b3768673607380a282a063b882b6b3768673807363b8a8b7b37687658673a85363706520531063b8b3768673607272a0a370312063b8b376a073637053703270
private theorem box30328_31_gram818_checked : box30328_31_gram818.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram812_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram818_run (by decide +kernel)

def box30328_31_gram812 : Tree 12 := .split 7 0x867587656520a152a05260522150 0 7 (86448839603442) box30328_31_gram813 box30328_31_gram818
private theorem box30328_31_gram812_checked : box30328_31_gram812.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram804_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram812_run box30328_31_gram812_left_eq box30328_31_gram812_right_eq box30328_31_gram813_checked box30328_31_gram818_checked

def box30328_31_gram804 : Tree 12 := .split 13 0xa2b5876563a26372a052327065b7b3a7b2a672a6a2b572b5ba75 0 5 (198494310554348) box30328_31_gram805 box30328_31_gram812
private theorem box30328_31_gram804_checked : box30328_31_gram804.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram803_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram804_run box30328_31_gram804_left_eq box30328_31_gram804_right_eq box30328_31_gram805_checked box30328_31_gram812_checked

private def box30328_31_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram803_right.bind (run row30328Orientation.signs 32 0x80b6b086867380736073b06260526370876087307630652063b8b3a780b6b376867380736073876063b8a3b7b3768073637063b7b3a786758765a3726372b0526052327065b765a7b2a672a6a6b5a2b572b5ba75))).map Grid.toRows)
private def box30328_31_gram819_run0 : Option (Grid 12) := box30328_31_gram819_run0Rows.map Grid.ofRows
private theorem box30328_31_gram819_run0_eq : (box30328_31_gram803_right.bind (run row30328Orientation.signs 32 0x80b6b086867380736073b06260526370876087307630652063b8b3a780b6b376867380736073876063b8a3b7b3768073637063b7b3a786758765a3726372b0526052327065b765a7b2a672a6a6b5a2b572b5ba75)) = box30328_31_gram819_run0 := by decide +kernel

private def box30328_31_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram819_run0.bind (run row30328Orientation.signs 10 0x80b6b086867380736073b0626052637087608730))).map Grid.toRows)
private def box30328_31_gram819_run32 : Option (Grid 12) := box30328_31_gram819_run32Rows.map Grid.ofRows
private theorem box30328_31_gram819_run32_eq : (box30328_31_gram819_run0.bind (run row30328Orientation.signs 10 0x80b6b086867380736073b0626052637087608730)) = box30328_31_gram819_run32 := by decide +kernel

private theorem box30328_31_gram819_run : box30328_31_gram803_right.bind (run row30328Orientation.signs 42 0x80b6b086867380736073b06260526370876087307630652063b8b3a780b6b376867380736073876063b8a3b7b3768073637063b7b3a786758765a3726372b0526052327065b765a7b2a672a6a6b5a2b572b5ba75) = box30328_31_gram819_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x80b6b086867380736073b06260526370876087307630652063b8b3a780b6b376867380736073876063b8a3b7b3768073637063b7b3a786758765a3726372b0526052327065b765a7b2a672a6a6b5a2b572b5ba75 box30328_31_gram819_run0_eq (box30328_31_gram819_run32_eq)

def box30328_31_gram819 : Tree 12 := .close 42 0x80b6b086867380736073b06260526370876087307630652063b8b3a780b6b376867380736073876063b8a3b7b3768073637063b7b3a786758765a3726372b0526052327065b765a7b2a672a6a6b5a2b572b5ba75
private theorem box30328_31_gram819_checked : box30328_31_gram819.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram803_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram819_run (by decide +kernel)

def box30328_31_gram803 : Tree 12 := .split 0 0x0 5 7 (-112572254711389) box30328_31_gram804 box30328_31_gram819
theorem box30328_31_gram803_checked : box30328_31_gram803.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram802_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram803_run box30328_31_gram803_left_eq box30328_31_gram803_right_eq box30328_31_gram804_checked box30328_31_gram819_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
