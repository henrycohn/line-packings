module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram558_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_13_gram592_run0 : Option (Grid 11) := box36647_13_gram592_run0Rows.map Grid.ofRows
private theorem box36647_13_gram592_run0_eq : (box36647_13_gram558_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_13_gram592_run0 := by decide +kernel

private theorem box36647_13_gram592_run : box36647_13_gram558_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_13_gram592_run0 :=
  box36647_13_gram592_run0_eq

private def box36647_13_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram592_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram592_left : Option (Grid 11) := box36647_13_gram592_leftRows.map Grid.ofRows
private theorem box36647_13_gram592_left_eq : splitChild? row36647Orientation.signs box36647_13_gram592_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram592_left := by decide +kernel

private def box36647_13_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram592_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram592_right : Option (Grid 11) := box36647_13_gram592_rightRows.map Grid.ofRows
private theorem box36647_13_gram592_right_eq : splitChild? row36647Orientation.signs box36647_13_gram592_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram592_right := by decide +kernel

private def box36647_13_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram592_left.bind (run row36647Orientation.signs 3 0x82a686949864))).map Grid.toRows)
private def box36647_13_gram593_run0 : Option (Grid 11) := box36647_13_gram593_run0Rows.map Grid.ofRows
private theorem box36647_13_gram593_run0_eq : (box36647_13_gram592_left.bind (run row36647Orientation.signs 3 0x82a686949864)) = box36647_13_gram593_run0 := by decide +kernel

private theorem box36647_13_gram593_run : box36647_13_gram592_left.bind (run row36647Orientation.signs 3 0x82a686949864) = box36647_13_gram593_run0 :=
  box36647_13_gram593_run0_eq

private def box36647_13_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram593_run0 0 0 5 6 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram593_left : Option (Grid 11) := box36647_13_gram593_leftRows.map Grid.ofRows
private theorem box36647_13_gram593_left_eq : splitChild? row36647Orientation.signs box36647_13_gram593_run0 0 0 5 6 (163102426405524) false = box36647_13_gram593_left := by decide +kernel

private def box36647_13_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram593_run0 0 0 5 6 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram593_right : Option (Grid 11) := box36647_13_gram593_rightRows.map Grid.ofRows
private theorem box36647_13_gram593_right_eq : splitChild? row36647Orientation.signs box36647_13_gram593_run0 0 0 5 6 (163102426405524) true = box36647_13_gram593_right := by decide +kernel

private def box36647_13_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram593_left.bind (run row36647Orientation.signs 6 0x21a686a46194a465a2654265))).map Grid.toRows)
private def box36647_13_gram594_run0 : Option (Grid 11) := box36647_13_gram594_run0Rows.map Grid.ofRows
private theorem box36647_13_gram594_run0_eq : (box36647_13_gram593_left.bind (run row36647Orientation.signs 6 0x21a686a46194a465a2654265)) = box36647_13_gram594_run0 := by decide +kernel

private theorem box36647_13_gram594_run : box36647_13_gram593_left.bind (run row36647Orientation.signs 6 0x21a686a46194a465a2654265) = box36647_13_gram594_run0 :=
  box36647_13_gram594_run0_eq

private def box36647_13_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram594_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram594_left : Option (Grid 11) := box36647_13_gram594_leftRows.map Grid.ofRows
private theorem box36647_13_gram594_left_eq : splitChild? row36647Orientation.signs box36647_13_gram594_run0 0 0 4 5 (14568752610477) false = box36647_13_gram594_left := by decide +kernel

private def box36647_13_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram594_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram594_right : Option (Grid 11) := box36647_13_gram594_rightRows.map Grid.ofRows
private theorem box36647_13_gram594_right_eq : splitChild? row36647Orientation.signs box36647_13_gram594_run0 0 0 4 5 (14568752610477) true = box36647_13_gram594_right := by decide +kernel

private def box36647_13_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram594_left.bind (run row36647Orientation.signs 8 0x904185a6806586a4a96485a6a465426595642154605240515041))).map Grid.toRows)
private def box36647_13_gram595_run0 : Option (Grid 11) := box36647_13_gram595_run0Rows.map Grid.ofRows
private theorem box36647_13_gram595_run0_eq : (box36647_13_gram594_left.bind (run row36647Orientation.signs 8 0x904185a6806586a4a96485a6a465426595642154605240515041)) = box36647_13_gram595_run0 := by decide +kernel

private def box36647_13_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram595_run0.bind (run row36647Orientation.signs 5 0x904185a6806586a4a964))).map Grid.toRows)
private def box36647_13_gram595_run8 : Option (Grid 11) := box36647_13_gram595_run8Rows.map Grid.ofRows
private theorem box36647_13_gram595_run8_eq : (box36647_13_gram595_run0.bind (run row36647Orientation.signs 5 0x904185a6806586a4a964)) = box36647_13_gram595_run8 := by decide +kernel

private theorem box36647_13_gram595_run : box36647_13_gram594_left.bind (run row36647Orientation.signs 13 0x904185a6806586a4a96485a6a465426595642154605240515041) = box36647_13_gram595_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x904185a6806586a4a96485a6a465426595642154605240515041 box36647_13_gram595_run0_eq (box36647_13_gram595_run8_eq)

private def box36647_13_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram595_run8 0 0 4 5 (8379849535683) false).map Grid.toRows)
private def box36647_13_gram595_left : Option (Grid 11) := box36647_13_gram595_leftRows.map Grid.ofRows
private theorem box36647_13_gram595_left_eq : splitChild? row36647Orientation.signs box36647_13_gram595_run8 0 0 4 5 (8379849535683) false = box36647_13_gram595_left := by decide +kernel

private def box36647_13_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram595_run8 0 0 4 5 (8379849535683) true).map Grid.toRows)
private def box36647_13_gram595_right : Option (Grid 11) := box36647_13_gram595_rightRows.map Grid.ofRows
private theorem box36647_13_gram595_right_eq : splitChild? row36647Orientation.signs box36647_13_gram595_run8 0 0 4 5 (8379849535683) true = box36647_13_gram595_right := by decide +kernel

private def box36647_13_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram595_left.bind (run row36647Orientation.signs 8 0x425121a0a0984265a084985490548054a0625062605240525041))).map Grid.toRows)
private def box36647_13_gram596_run0 : Option (Grid 11) := box36647_13_gram596_run0Rows.map Grid.ofRows
private theorem box36647_13_gram596_run0_eq : (box36647_13_gram595_left.bind (run row36647Orientation.signs 8 0x425121a0a0984265a084985490548054a0625062605240525041)) = box36647_13_gram596_run0 := by decide +kernel

private def box36647_13_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram596_run0.bind (run row36647Orientation.signs 5 0x425121a0a0984265a084))).map Grid.toRows)
private def box36647_13_gram596_run8 : Option (Grid 11) := box36647_13_gram596_run8Rows.map Grid.ofRows
private theorem box36647_13_gram596_run8_eq : (box36647_13_gram596_run0.bind (run row36647Orientation.signs 5 0x425121a0a0984265a084)) = box36647_13_gram596_run8 := by decide +kernel

private theorem box36647_13_gram596_run : box36647_13_gram595_left.bind (run row36647Orientation.signs 13 0x425121a0a0984265a084985490548054a0625062605240525041) = box36647_13_gram596_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x425121a0a0984265a084985490548054a0625062605240525041 box36647_13_gram596_run0_eq (box36647_13_gram596_run8_eq)

def box36647_13_gram596 : Tree 11 := .close 13 0x425121a0a0984265a084985490548054a0625062605240525041
private theorem box36647_13_gram596_checked : box36647_13_gram596.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram595_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram596_run (by decide +kernel)

private def box36647_13_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram595_right.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a9649854925491548054615240525061a46542652165619495649154605242515041))).map Grid.toRows)
private def box36647_13_gram597_run0 : Option (Grid 11) := box36647_13_gram597_run0Rows.map Grid.ofRows
private theorem box36647_13_gram597_run0_eq : (box36647_13_gram595_right.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a9649854925491548054615240525061a46542652165619495649154605242515041)) = box36647_13_gram597_run0 := by decide +kernel

private def box36647_13_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram597_run0.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a9649854925491548054615240525061a465))).map Grid.toRows)
private def box36647_13_gram597_run8 : Option (Grid 11) := box36647_13_gram597_run8Rows.map Grid.ofRows
private theorem box36647_13_gram597_run8_eq : (box36647_13_gram597_run0.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a9649854925491548054615240525061a465)) = box36647_13_gram597_run8 := by decide +kernel

private def box36647_13_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram597_run8.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a964))).map Grid.toRows)
private def box36647_13_gram597_run16 : Option (Grid 11) := box36647_13_gram597_run16Rows.map Grid.ofRows
private theorem box36647_13_gram597_run16_eq : (box36647_13_gram597_run8.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a964)) = box36647_13_gram597_run16 := by decide +kernel

private def box36647_13_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram597_run16.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a9))).map Grid.toRows)
private def box36647_13_gram597_run24 : Option (Grid 11) := box36647_13_gram597_run24Rows.map Grid.ofRows
private theorem box36647_13_gram597_run24_eq : (box36647_13_gram597_run16.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a9)) = box36647_13_gram597_run24 := by decide +kernel

private def box36647_13_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram597_run24.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a16598548154))).map Grid.toRows)
private def box36647_13_gram597_run32 : Option (Grid 11) := box36647_13_gram597_run32Rows.map Grid.ofRows
private theorem box36647_13_gram597_run32_eq : (box36647_13_gram597_run24.bind (run row36647Orientation.signs 8 0xa98498a2a482821082a981a6a16598548154)) = box36647_13_gram597_run32 := by decide +kernel

private def box36647_13_gram597_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram597_run32.bind (run row36647Orientation.signs 1 0xa984))).map Grid.toRows)
private def box36647_13_gram597_run40 : Option (Grid 11) := box36647_13_gram597_run40Rows.map Grid.ofRows
private theorem box36647_13_gram597_run40_eq : (box36647_13_gram597_run32.bind (run row36647Orientation.signs 1 0xa984)) = box36647_13_gram597_run40 := by decide +kernel

private theorem box36647_13_gram597_run : box36647_13_gram595_right.bind (run row36647Orientation.signs 41 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a9649854925491548054615240525061a46542652165619495649154605242515041) = box36647_13_gram597_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a9649854925491548054615240525061a46542652165619495649154605242515041 box36647_13_gram597_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a9649854925491548054615240525061a465 box36647_13_gram597_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a964 box36647_13_gram597_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a9 box36647_13_gram597_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa98498a2a482821082a981a6a16598548154 box36647_13_gram597_run32_eq (box36647_13_gram597_run40_eq)))))

def box36647_13_gram597 : Tree 11 := .close 41 0xa98498a2a482821082a981a6a1659854815461548054615285425061821082a981a985a6a165216586a481946194a984a9649854925491548054615240525061a46542652165619495649154605242515041
private theorem box36647_13_gram597_checked : box36647_13_gram597.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram595_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram597_run (by decide +kernel)

def box36647_13_gram595 : Tree 11 := .split 13 0x904185a6806586a4a96485a6a465426595642154605240515041 4 5 (8379849535683) box36647_13_gram596 box36647_13_gram597
private theorem box36647_13_gram595_checked : box36647_13_gram595.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram594_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram595_run box36647_13_gram595_left_eq box36647_13_gram595_right_eq box36647_13_gram596_checked box36647_13_gram597_checked

private def box36647_13_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram594_right.bind (run row36647Orientation.signs 8 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a16580656152605250615021985461542154615285a6216586a46194a96491544251a46542659564a062))).map Grid.toRows)
private def box36647_13_gram598_run0 : Option (Grid 11) := box36647_13_gram598_run0Rows.map Grid.ofRows
private theorem box36647_13_gram598_run0_eq : (box36647_13_gram594_right.bind (run row36647Orientation.signs 8 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a16580656152605250615021985461542154615285a6216586a46194a96491544251a46542659564a062)) = box36647_13_gram598_run0 := by decide +kernel

private def box36647_13_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram598_run0.bind (run row36647Orientation.signs 8 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a16580656152605250615021985461542154615285a6216586a4))).map Grid.toRows)
private def box36647_13_gram598_run8 : Option (Grid 11) := box36647_13_gram598_run8Rows.map Grid.ofRows
private theorem box36647_13_gram598_run8_eq : (box36647_13_gram598_run0.bind (run row36647Orientation.signs 8 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a16580656152605250615021985461542154615285a6216586a4)) = box36647_13_gram598_run8 := by decide +kernel

private def box36647_13_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram598_run8.bind (run row36647Orientation.signs 8 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a1658065615260525061))).map Grid.toRows)
private def box36647_13_gram598_run16 : Option (Grid 11) := box36647_13_gram598_run16Rows.map Grid.ofRows
private theorem box36647_13_gram598_run16_eq : (box36647_13_gram598_run8.bind (run row36647Orientation.signs 8 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a1658065615260525061)) = box36647_13_gram598_run16 := by decide +kernel

private def box36647_13_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram598_run16.bind (run row36647Orientation.signs 8 0xa210a098a08490548054504140a8805440a88054a0614051))).map Grid.toRows)
private def box36647_13_gram598_run24 : Option (Grid 11) := box36647_13_gram598_run24Rows.map Grid.ofRows
private theorem box36647_13_gram598_run24_eq : (box36647_13_gram598_run16.bind (run row36647Orientation.signs 8 0xa210a098a08490548054504140a8805440a88054a0614051)) = box36647_13_gram598_run24 := by decide +kernel

private def box36647_13_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram598_run24.bind (run row36647Orientation.signs 4 0xa210a098a0849054))).map Grid.toRows)
private def box36647_13_gram598_run32 : Option (Grid 11) := box36647_13_gram598_run32Rows.map Grid.ofRows
private theorem box36647_13_gram598_run32_eq : (box36647_13_gram598_run24.bind (run row36647Orientation.signs 4 0xa210a098a0849054)) = box36647_13_gram598_run32 := by decide +kernel

private theorem box36647_13_gram598_run : box36647_13_gram594_right.bind (run row36647Orientation.signs 36 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a16580656152605250615021985461542154615285a6216586a46194a96491544251a46542659564a062) = box36647_13_gram598_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a16580656152605250615021985461542154615285a6216586a46194a96491544251a46542659564a062 box36647_13_gram598_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a16580656152605250615021985461542154615285a6216586a4 box36647_13_gram598_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a1658065615260525061 box36647_13_gram598_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa210a098a08490548054504140a8805440a88054a0614051 box36647_13_gram598_run24_eq (box36647_13_gram598_run32_eq))))

def box36647_13_gram598 : Tree 11 := .close 36 0xa210a098a08490548054504140a8805440a88054a0614051506160525061a16580656152605250615021985461542154615285a6216586a46194a96491544251a46542659564a062
private theorem box36647_13_gram598_checked : box36647_13_gram598.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram594_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram598_run (by decide +kernel)

def box36647_13_gram594 : Tree 11 := .split 6 0x21a686a46194a465a2654265 4 5 (14568752610477) box36647_13_gram595 box36647_13_gram598
private theorem box36647_13_gram594_checked : box36647_13_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram593_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram594_run box36647_13_gram594_left_eq box36647_13_gram594_right_eq box36647_13_gram595_checked box36647_13_gram598_checked

private def box36647_13_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram593_right.bind (run row36647Orientation.signs 6 0x85a686a443a821a5a465a265))).map Grid.toRows)
private def box36647_13_gram599_run0 : Option (Grid 11) := box36647_13_gram599_run0Rows.map Grid.ofRows
private theorem box36647_13_gram599_run0_eq : (box36647_13_gram593_right.bind (run row36647Orientation.signs 6 0x85a686a443a821a5a465a265)) = box36647_13_gram599_run0 := by decide +kernel

private theorem box36647_13_gram599_run : box36647_13_gram593_right.bind (run row36647Orientation.signs 6 0x85a686a443a821a5a465a265) = box36647_13_gram599_run0 :=
  box36647_13_gram599_run0_eq

private def box36647_13_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram599_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram599_left : Option (Grid 11) := box36647_13_gram599_leftRows.map Grid.ofRows
private theorem box36647_13_gram599_left_eq : splitChild? row36647Orientation.signs box36647_13_gram599_run0 0 0 4 5 (14568752610477) false = box36647_13_gram599_left := by decide +kernel

private def box36647_13_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram599_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram599_right : Option (Grid 11) := box36647_13_gram599_rightRows.map Grid.ofRows
private theorem box36647_13_gram599_right_eq : splitChild? row36647Orientation.signs box36647_13_gram599_run0 0 0 4 5 (14568752610477) true = box36647_13_gram599_right := by decide +kernel

private def box36647_13_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram599_left.bind (run row36647Orientation.signs 8 0x806585a686a4619491545062a465956460525041))).map Grid.toRows)
private def box36647_13_gram600_run0 : Option (Grid 11) := box36647_13_gram600_run0Rows.map Grid.ofRows
private theorem box36647_13_gram600_run0_eq : (box36647_13_gram599_left.bind (run row36647Orientation.signs 8 0x806585a686a4619491545062a465956460525041)) = box36647_13_gram600_run0 := by decide +kernel

private def box36647_13_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram600_run0.bind (run row36647Orientation.signs 2 0x806585a6))).map Grid.toRows)
private def box36647_13_gram600_run8 : Option (Grid 11) := box36647_13_gram600_run8Rows.map Grid.ofRows
private theorem box36647_13_gram600_run8_eq : (box36647_13_gram600_run0.bind (run row36647Orientation.signs 2 0x806585a6)) = box36647_13_gram600_run8 := by decide +kernel

private theorem box36647_13_gram600_run : box36647_13_gram599_left.bind (run row36647Orientation.signs 10 0x806585a686a4619491545062a465956460525041) = box36647_13_gram600_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x806585a686a4619491545062a465956460525041 box36647_13_gram600_run0_eq (box36647_13_gram600_run8_eq)

private def box36647_13_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram600_run8 0 0 5 6 (169291329480318) false).map Grid.toRows)
private def box36647_13_gram600_left : Option (Grid 11) := box36647_13_gram600_leftRows.map Grid.ofRows
private theorem box36647_13_gram600_left_eq : splitChild? row36647Orientation.signs box36647_13_gram600_run8 0 0 5 6 (169291329480318) false = box36647_13_gram600_left := by decide +kernel

private def box36647_13_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram600_run8 0 0 5 6 (169291329480318) true).map Grid.toRows)
private def box36647_13_gram600_right : Option (Grid 11) := box36647_13_gram600_rightRows.map Grid.ofRows
private theorem box36647_13_gram600_right_eq : splitChild? row36647Orientation.signs box36647_13_gram600_run8 0 0 5 6 (169291329480318) true = box36647_13_gram600_right := by decide +kernel

private def box36647_13_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram600_left.bind (run row36647Orientation.signs 8 0x84a2a4828230806532a1316082a9317663849854637276a5716586a4a964a7526052a465a2654265))).map Grid.toRows)
private def box36647_13_gram601_run0 : Option (Grid 11) := box36647_13_gram601_run0Rows.map Grid.ofRows
private theorem box36647_13_gram601_run0_eq : (box36647_13_gram600_left.bind (run row36647Orientation.signs 8 0x84a2a4828230806532a1316082a9317663849854637276a5716586a4a964a7526052a465a2654265)) = box36647_13_gram601_run0 := by decide +kernel

private def box36647_13_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram601_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230806532a1316082a9317663849854637276a5))).map Grid.toRows)
private def box36647_13_gram601_run8 : Option (Grid 11) := box36647_13_gram601_run8Rows.map Grid.ofRows
private theorem box36647_13_gram601_run8_eq : (box36647_13_gram601_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230806532a1316082a9317663849854637276a5)) = box36647_13_gram601_run8 := by decide +kernel

private def box36647_13_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram601_run8.bind (run row36647Orientation.signs 4 0x84a2a48282308065))).map Grid.toRows)
private def box36647_13_gram601_run16 : Option (Grid 11) := box36647_13_gram601_run16Rows.map Grid.ofRows
private theorem box36647_13_gram601_run16_eq : (box36647_13_gram601_run8.bind (run row36647Orientation.signs 4 0x84a2a48282308065)) = box36647_13_gram601_run16 := by decide +kernel

private theorem box36647_13_gram601_run : box36647_13_gram600_left.bind (run row36647Orientation.signs 20 0x84a2a4828230806532a1316082a9317663849854637276a5716586a4a964a7526052a465a2654265) = box36647_13_gram601_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x84a2a4828230806532a1316082a9317663849854637276a5716586a4a964a7526052a465a2654265 box36647_13_gram601_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x84a2a4828230806532a1316082a9317663849854637276a5 box36647_13_gram601_run8_eq (box36647_13_gram601_run16_eq))

def box36647_13_gram601 : Tree 11 := .close 20 0x84a2a4828230806532a1316082a9317663849854637276a5716586a4a964a7526052a465a2654265
private theorem box36647_13_gram601_checked : box36647_13_gram601.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram600_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram601_run (by decide +kernel)

private def box36647_13_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram600_right.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a69276317676a5216586a46194a984a96491542154a75260524052a465a265426571659564))).map Grid.toRows)
private def box36647_13_gram602_run0 : Option (Grid 11) := box36647_13_gram602_run0Rows.map Grid.ofRows
private theorem box36647_13_gram602_run0_eq : (box36647_13_gram600_right.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a69276317676a5216586a46194a984a96491542154a75260524052a465a265426571659564)) = box36647_13_gram602_run0 := by decide +kernel

private def box36647_13_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram602_run0.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a69276317676a5216586a46194a984a96491542154))).map Grid.toRows)
private def box36647_13_gram602_run8 : Option (Grid 11) := box36647_13_gram602_run8Rows.map Grid.ofRows
private theorem box36647_13_gram602_run8_eq : (box36647_13_gram602_run0.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a69276317676a5216586a46194a984a96491542154)) = box36647_13_gram602_run8 := by decide +kernel

private def box36647_13_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram602_run8.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a692763176))).map Grid.toRows)
private def box36647_13_gram602_run16 : Option (Grid 11) := box36647_13_gram602_run16Rows.map Grid.ofRows
private theorem box36647_13_gram602_run16_eq : (box36647_13_gram602_run8.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a692763176)) = box36647_13_gram602_run16 := by decide +kernel

private def box36647_13_gram602_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram602_run16.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9))).map Grid.toRows)
private def box36647_13_gram602_run24 : Option (Grid 11) := box36647_13_gram602_run24Rows.map Grid.ofRows
private theorem box36647_13_gram602_run24_eq : (box36647_13_gram602_run16.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9)) = box36647_13_gram602_run24 := by decide +kernel

private def box36647_13_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram602_run24.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384))).map Grid.toRows)
private def box36647_13_gram602_run32 : Option (Grid 11) := box36647_13_gram602_run32Rows.map Grid.ofRows
private theorem box36647_13_gram602_run32_eq : (box36647_13_gram602_run24.bind (run row36647Orientation.signs 8 0xa8528542823082a992a885a686a5854232a13270316082106384)) = box36647_13_gram602_run32 := by decide +kernel

private def box36647_13_gram602_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram602_run32.bind (run row36647Orientation.signs 5 0xa8528542823082a992a8))).map Grid.toRows)
private def box36647_13_gram602_run40 : Option (Grid 11) := box36647_13_gram602_run40Rows.map Grid.ofRows
private theorem box36647_13_gram602_run40_eq : (box36647_13_gram602_run32.bind (run row36647Orientation.signs 5 0xa8528542823082a992a8)) = box36647_13_gram602_run40 := by decide +kernel

private theorem box36647_13_gram602_run : box36647_13_gram600_right.bind (run row36647Orientation.signs 45 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a69276317676a5216586a46194a984a96491542154a75260524052a465a265426571659564) = box36647_13_gram602_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a69276317676a5216586a46194a984a96491542154a75260524052a465a265426571659564 box36647_13_gram602_run0_eq (run_from_eq row36647Orientation.signs 8 29 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a69276317676a5216586a46194a984a96491542154 box36647_13_gram602_run8_eq (run_from_eq row36647Orientation.signs 8 21 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a692763176 box36647_13_gram602_run16_eq (run_from_eq row36647Orientation.signs 8 13 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9 box36647_13_gram602_run24_eq (run_from_eq row36647Orientation.signs 8 5 0xa8528542823082a992a885a686a5854232a13270316082106384 box36647_13_gram602_run32_eq (box36647_13_gram602_run40_eq)))))

def box36647_13_gram602 : Tree 11 := .close 45 0xa8528542823082a992a885a686a5854232a13270316082106384815443826372605285427061821082a9985481548054506285a692a69276317676a5216586a46194a984a96491542154a75260524052a465a265426571659564
private theorem box36647_13_gram602_checked : box36647_13_gram602.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram600_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram602_run (by decide +kernel)

def box36647_13_gram600 : Tree 11 := .split 10 0x806585a686a4619491545062a465956460525041 5 6 (169291329480318) box36647_13_gram601 box36647_13_gram602
private theorem box36647_13_gram600_checked : box36647_13_gram600.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram599_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram600_run box36647_13_gram600_left_eq box36647_13_gram600_right_eq box36647_13_gram601_checked box36647_13_gram602_checked

private def box36647_13_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram599_right.bind (run row36647Orientation.signs 8 0x21656194a964985491549564a0624251))).map Grid.toRows)
private def box36647_13_gram603_run0 : Option (Grid 11) := box36647_13_gram603_run0Rows.map Grid.ofRows
private theorem box36647_13_gram603_run0_eq : (box36647_13_gram599_right.bind (run row36647Orientation.signs 8 0x21656194a964985491549564a0624251)) = box36647_13_gram603_run0 := by decide +kernel

private theorem box36647_13_gram603_run : box36647_13_gram599_right.bind (run row36647Orientation.signs 8 0x21656194a964985491549564a0624251) = box36647_13_gram603_run0 :=
  box36647_13_gram603_run0_eq

private def box36647_13_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram603_run0 0 0 5 6 (169291329480318) false).map Grid.toRows)
private def box36647_13_gram603_left : Option (Grid 11) := box36647_13_gram603_leftRows.map Grid.ofRows
private theorem box36647_13_gram603_left_eq : splitChild? row36647Orientation.signs box36647_13_gram603_run0 0 0 5 6 (169291329480318) false = box36647_13_gram603_left := by decide +kernel

private def box36647_13_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram603_run0 0 0 5 6 (169291329480318) true).map Grid.toRows)
private def box36647_13_gram603_right : Option (Grid 11) := box36647_13_gram603_rightRows.map Grid.ofRows
private theorem box36647_13_gram603_right_eq : splitChild? row36647Orientation.signs box36647_13_gram603_run0 0 0 5 6 (169291329480318) true = box36647_13_gram603_right := by decide +kernel

private def box36647_13_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram603_left.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a46194915421545062615260525061312085a9a465a2654265a165216595646152))).map Grid.toRows)
private def box36647_13_gram604_run0 : Option (Grid 11) := box36647_13_gram604_run0Rows.map Grid.ofRows
private theorem box36647_13_gram604_run0_eq : (box36647_13_gram603_left.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a46194915421545062615260525061312085a9a465a2654265a165216595646152)) = box36647_13_gram604_run0 := by decide +kernel

private def box36647_13_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram604_run0.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a461949154215450626152605250613120))).map Grid.toRows)
private def box36647_13_gram604_run8 : Option (Grid 11) := box36647_13_gram604_run8Rows.map Grid.ofRows
private theorem box36647_13_gram604_run8_eq : (box36647_13_gram604_run0.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a461949154215450626152605250613120)) = box36647_13_gram604_run8 := by decide +kernel

private def box36647_13_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram604_run8.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a4))).map Grid.toRows)
private def box36647_13_gram604_run16 : Option (Grid 11) := box36647_13_gram604_run16Rows.map Grid.ofRows
private theorem box36647_13_gram604_run16_eq : (box36647_13_gram604_run8.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a4)) = box36647_13_gram604_run16 := by decide +kernel

private def box36647_13_gram604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram604_run16.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052))).map Grid.toRows)
private def box36647_13_gram604_run24 : Option (Grid 11) := box36647_13_gram604_run24Rows.map Grid.ofRows
private theorem box36647_13_gram604_run24_eq : (box36647_13_gram604_run16.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052)) = box36647_13_gram604_run24 := by decide +kernel

private def box36647_13_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram604_run24.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961))).map Grid.toRows)
private def box36647_13_gram604_run32 : Option (Grid 11) := box36647_13_gram604_run32Rows.map Grid.ofRows
private theorem box36647_13_gram604_run32_eq : (box36647_13_gram604_run24.bind (run row36647Orientation.signs 8 0x914090a840a8985490548054a083a342a961)) = box36647_13_gram604_run32 := by decide +kernel

private def box36647_13_gram604_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram604_run32.bind (run row36647Orientation.signs 1 0x9140))).map Grid.toRows)
private def box36647_13_gram604_run40 : Option (Grid 11) := box36647_13_gram604_run40Rows.map Grid.ofRows
private theorem box36647_13_gram604_run40_eq : (box36647_13_gram604_run32.bind (run row36647Orientation.signs 1 0x9140)) = box36647_13_gram604_run40 := by decide +kernel

private theorem box36647_13_gram604_run : box36647_13_gram603_left.bind (run row36647Orientation.signs 41 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a46194915421545062615260525061312085a9a465a2654265a165216595646152) = box36647_13_gram604_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a46194915421545062615260525061312085a9a465a2654265a165216595646152 box36647_13_gram604_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a461949154215450626152605250613120 box36647_13_gram604_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a4 box36647_13_gram604_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052 box36647_13_gram604_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x914090a840a8985490548054a083a342a961 box36647_13_gram604_run32_eq (box36647_13_gram604_run40_eq)))))

def box36647_13_gram604 : Tree 11 := .close 41 0x914090a840a8985490548054a083a342a961a061506185a943a8a165615461526052a961506140519041a3215021806586a46194915421545062615260525061312085a9a465a2654265a165216595646152
private theorem box36647_13_gram604_checked : box36647_13_gram604.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram603_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram604_run (by decide +kernel)

private def box36647_13_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram603_right.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5a1757165216586a46194a9649154a7526152a765a465a2654265216595646354))).map Grid.toRows)
private def box36647_13_gram605_run0 : Option (Grid 11) := box36647_13_gram605_run0Rows.map Grid.ofRows
private theorem box36647_13_gram605_run0_eq : (box36647_13_gram603_right.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5a1757165216586a46194a9649154a7526152a765a465a2654265216595646354)) = box36647_13_gram605_run0 := by decide +kernel

private def box36647_13_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram605_run0.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5a1757165216586a46194a9649154a752))).map Grid.toRows)
private def box36647_13_gram605_run8 : Option (Grid 11) := box36647_13_gram605_run8Rows.map Grid.ofRows
private theorem box36647_13_gram605_run8_eq : (box36647_13_gram605_run0.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5a1757165216586a46194a9649154a752)) = box36647_13_gram605_run8 := by decide +kernel

private def box36647_13_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram605_run8.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5))).map Grid.toRows)
private def box36647_13_gram605_run16 : Option (Grid 11) := box36647_13_gram605_run16Rows.map Grid.ofRows
private theorem box36647_13_gram605_run16_eq : (box36647_13_gram605_run8.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5)) = box36647_13_gram605_run16 := by decide +kernel

private def box36647_13_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram605_run16.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a88065))).map Grid.toRows)
private def box36647_13_gram605_run24 : Option (Grid 11) := box36647_13_gram605_run24Rows.map Grid.ofRows
private theorem box36647_13_gram605_run24_eq : (box36647_13_gram605_run16.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a88065)) = box36647_13_gram605_run24 := by decide +kernel

private def box36647_13_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram605_run24.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083))).map Grid.toRows)
private def box36647_13_gram605_run32 : Option (Grid 11) := box36647_13_gram605_run32Rows.map Grid.ofRows
private theorem box36647_13_gram605_run32_eq : (box36647_13_gram605_run24.bind (run row36647Orientation.signs 8 0xa210a098985490548054a08340a88054a083)) = box36647_13_gram605_run32 := by decide +kernel

private def box36647_13_gram605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram605_run32.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_13_gram605_run40 : Option (Grid 11) := box36647_13_gram605_run40Rows.map Grid.ofRows
private theorem box36647_13_gram605_run40_eq : (box36647_13_gram605_run32.bind (run row36647Orientation.signs 1 0xa210)) = box36647_13_gram605_run40 := by decide +kernel

private theorem box36647_13_gram605_run : box36647_13_gram603_right.bind (run row36647Orientation.signs 41 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5a1757165216586a46194a9649154a7526152a765a465a2654265216595646354) = box36647_13_gram605_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5a1757165216586a46194a9649154a7526152a765a465a2654265216595646354 box36647_13_gram605_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5a1757165216586a46194a9649154a752 box36647_13_gram605_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5 box36647_13_gram605_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a88065 box36647_13_gram605_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a098985490548054a08340a88054a083 box36647_13_gram605_run32_eq (box36647_13_gram605_run40_eq)))))

def box36647_13_gram605 : Tree 11 := .close 41 0xa210a098985490548054a08340a88054a083a34240519041a321a021502143a880652154506260525061a32185a9317676a5a1757165216586a46194a9649154a7526152a765a465a2654265216595646354
private theorem box36647_13_gram605_checked : box36647_13_gram605.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram603_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram605_run (by decide +kernel)

def box36647_13_gram603 : Tree 11 := .split 8 0x21656194a964985491549564a0624251 5 6 (169291329480318) box36647_13_gram604 box36647_13_gram605
private theorem box36647_13_gram603_checked : box36647_13_gram603.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram599_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram603_run box36647_13_gram603_left_eq box36647_13_gram603_right_eq box36647_13_gram604_checked box36647_13_gram605_checked

def box36647_13_gram599 : Tree 11 := .split 6 0x85a686a443a821a5a465a265 4 5 (14568752610477) box36647_13_gram600 box36647_13_gram603
private theorem box36647_13_gram599_checked : box36647_13_gram599.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram593_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram599_run box36647_13_gram599_left_eq box36647_13_gram599_right_eq box36647_13_gram600_checked box36647_13_gram603_checked

def box36647_13_gram593 : Tree 11 := .split 3 0x82a686949864 5 6 (163102426405524) box36647_13_gram594 box36647_13_gram599
private theorem box36647_13_gram593_checked : box36647_13_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram592_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram593_run box36647_13_gram593_left_eq box36647_13_gram593_right_eq box36647_13_gram594_checked box36647_13_gram599_checked

private def box36647_13_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram592_right.bind (run row36647Orientation.signs 2 0x82a66194))).map Grid.toRows)
private def box36647_13_gram606_run0 : Option (Grid 11) := box36647_13_gram606_run0Rows.map Grid.ofRows
private theorem box36647_13_gram606_run0_eq : (box36647_13_gram592_right.bind (run row36647Orientation.signs 2 0x82a66194)) = box36647_13_gram606_run0 := by decide +kernel

private theorem box36647_13_gram606_run : box36647_13_gram592_right.bind (run row36647Orientation.signs 2 0x82a66194) = box36647_13_gram606_run0 :=
  box36647_13_gram606_run0_eq

private def box36647_13_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram606_run0 0 0 5 6 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram606_left : Option (Grid 11) := box36647_13_gram606_leftRows.map Grid.ofRows
private theorem box36647_13_gram606_left_eq : splitChild? row36647Orientation.signs box36647_13_gram606_run0 0 0 5 6 (163102426405524) false = box36647_13_gram606_left := by decide +kernel

private def box36647_13_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram606_run0 0 0 5 6 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram606_right : Option (Grid 11) := box36647_13_gram606_rightRows.map Grid.ofRows
private theorem box36647_13_gram606_right_eq : splitChild? row36647Orientation.signs box36647_13_gram606_run0 0 0 5 6 (163102426405524) true = box36647_13_gram606_right := by decide +kernel

private def box36647_13_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram606_left.bind (run row36647Orientation.signs 8 0x6152216561949154615221a6a26542659564))).map Grid.toRows)
private def box36647_13_gram607_run0 : Option (Grid 11) := box36647_13_gram607_run0Rows.map Grid.ofRows
private theorem box36647_13_gram607_run0_eq : (box36647_13_gram606_left.bind (run row36647Orientation.signs 8 0x6152216561949154615221a6a26542659564)) = box36647_13_gram607_run0 := by decide +kernel

private def box36647_13_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram607_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_13_gram607_run8 : Option (Grid 11) := box36647_13_gram607_run8Rows.map Grid.ofRows
private theorem box36647_13_gram607_run8_eq : (box36647_13_gram607_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_13_gram607_run8 := by decide +kernel

private theorem box36647_13_gram607_run : box36647_13_gram606_left.bind (run row36647Orientation.signs 9 0x6152216561949154615221a6a26542659564) = box36647_13_gram607_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6152216561949154615221a6a26542659564 box36647_13_gram607_run0_eq (box36647_13_gram607_run8_eq)

private def box36647_13_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram607_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram607_left : Option (Grid 11) := box36647_13_gram607_leftRows.map Grid.ofRows
private theorem box36647_13_gram607_left_eq : splitChild? row36647Orientation.signs box36647_13_gram607_run8 0 0 4 5 (14568752610477) false = box36647_13_gram607_left := by decide +kernel

private def box36647_13_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram607_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram607_right : Option (Grid 11) := box36647_13_gram607_rightRows.map Grid.ofRows
private theorem box36647_13_gram607_right_eq : splitChild? row36647Orientation.signs box36647_13_gram607_run8 0 0 4 5 (14568752610477) true = box36647_13_gram607_right := by decide +kernel

private def box36647_13_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram607_left.bind (run row36647Orientation.signs 8 0x904186a46152605240524210a46542652165619491548154506260524052425140515041))).map Grid.toRows)
private def box36647_13_gram608_run0 : Option (Grid 11) := box36647_13_gram608_run0Rows.map Grid.ofRows
private theorem box36647_13_gram608_run0_eq : (box36647_13_gram607_left.bind (run row36647Orientation.signs 8 0x904186a46152605240524210a46542652165619491548154506260524052425140515041)) = box36647_13_gram608_run0 := by decide +kernel

private def box36647_13_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram608_run0.bind (run row36647Orientation.signs 8 0x904186a46152605240524210a465426521656194))).map Grid.toRows)
private def box36647_13_gram608_run8 : Option (Grid 11) := box36647_13_gram608_run8Rows.map Grid.ofRows
private theorem box36647_13_gram608_run8_eq : (box36647_13_gram608_run0.bind (run row36647Orientation.signs 8 0x904186a46152605240524210a465426521656194)) = box36647_13_gram608_run8 := by decide +kernel

private def box36647_13_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram608_run8.bind (run row36647Orientation.signs 2 0x904186a4))).map Grid.toRows)
private def box36647_13_gram608_run16 : Option (Grid 11) := box36647_13_gram608_run16Rows.map Grid.ofRows
private theorem box36647_13_gram608_run16_eq : (box36647_13_gram608_run8.bind (run row36647Orientation.signs 2 0x904186a4)) = box36647_13_gram608_run16 := by decide +kernel

private theorem box36647_13_gram608_run : box36647_13_gram607_left.bind (run row36647Orientation.signs 18 0x904186a46152605240524210a46542652165619491548154506260524052425140515041) = box36647_13_gram608_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x904186a46152605240524210a46542652165619491548154506260524052425140515041 box36647_13_gram608_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x904186a46152605240524210a465426521656194 box36647_13_gram608_run8_eq (box36647_13_gram608_run16_eq))

private def box36647_13_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram608_run16 0 0 4 6 (-156913523330732) false).map Grid.toRows)
private def box36647_13_gram608_left : Option (Grid 11) := box36647_13_gram608_leftRows.map Grid.ofRows
private theorem box36647_13_gram608_left_eq : splitChild? row36647Orientation.signs box36647_13_gram608_run16 0 0 4 6 (-156913523330732) false = box36647_13_gram608_left := by decide +kernel

private def box36647_13_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram608_run16 0 0 4 6 (-156913523330732) true).map Grid.toRows)
private def box36647_13_gram608_right : Option (Grid 11) := box36647_13_gram608_rightRows.map Grid.ofRows
private theorem box36647_13_gram608_right_eq : splitChild? row36647Orientation.signs box36647_13_gram608_run16 0 0 4 6 (-156913523330732) true = box36647_13_gram608_right := by decide +kernel

private def box36647_13_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram608_left.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061821085a982a985a692a680967495a465426586a486946194a964986495648164))).map Grid.toRows)
private def box36647_13_gram609_run0 : Option (Grid 11) := box36647_13_gram609_run0Rows.map Grid.ofRows
private theorem box36647_13_gram609_run0_eq : (box36647_13_gram608_left.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061821085a982a985a692a680967495a465426586a486946194a964986495648164)) = box36647_13_gram609_run0 := by decide +kernel

private def box36647_13_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram609_run0.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061821085a982a985a692a680967495a465))).map Grid.toRows)
private def box36647_13_gram609_run8 : Option (Grid 11) := box36647_13_gram609_run8Rows.map Grid.ofRows
private theorem box36647_13_gram609_run8_eq : (box36647_13_gram609_run0.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061821085a982a985a692a680967495a465)) = box36647_13_gram609_run8 := by decide +kernel

private def box36647_13_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram609_run8.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061))).map Grid.toRows)
private def box36647_13_gram609_run16 : Option (Grid 11) := box36647_13_gram609_run16Rows.map Grid.ofRows
private theorem box36647_13_gram609_run16_eq : (box36647_13_gram609_run8.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061)) = box36647_13_gram609_run16 := by decide +kernel

private def box36647_13_gram609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram609_run16.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a9648564))).map Grid.toRows)
private def box36647_13_gram609_run24 : Option (Grid 11) := box36647_13_gram609_run24Rows.map Grid.ofRows
private theorem box36647_13_gram609_run24_eq : (box36647_13_gram609_run16.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a9648564)) = box36647_13_gram609_run24 := by decide +kernel

private def box36647_13_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram609_run24.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a9816498548054))).map Grid.toRows)
private def box36647_13_gram609_run32 : Option (Grid 11) := box36647_13_gram609_run32Rows.map Grid.ofRows
private theorem box36647_13_gram609_run32_eq : (box36647_13_gram609_run24.bind (run row36647Orientation.signs 8 0x92a898548273854232708720821082a9816498548054)) = box36647_13_gram609_run32 := by decide +kernel

private def box36647_13_gram609_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram609_run32.bind (run row36647Orientation.signs 3 0x92a898548273))).map Grid.toRows)
private def box36647_13_gram609_run40 : Option (Grid 11) := box36647_13_gram609_run40Rows.map Grid.ofRows
private theorem box36647_13_gram609_run40_eq : (box36647_13_gram609_run32.bind (run row36647Orientation.signs 3 0x92a898548273)) = box36647_13_gram609_run40 := by decide +kernel

private theorem box36647_13_gram609_run : box36647_13_gram608_left.bind (run row36647Orientation.signs 43 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061821085a982a985a692a680967495a465426586a486946194a964986495648164) = box36647_13_gram609_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061821085a982a985a692a680967495a465426586a486946194a964986495648164 box36647_13_gram609_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061821085a982a985a692a680967495a465 box36647_13_gram609_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061 box36647_13_gram609_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a9648564 box36647_13_gram609_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x92a898548273854232708720821082a9816498548054 box36647_13_gram609_run32_eq (box36647_13_gram609_run40_eq)))))

def box36647_13_gram609 : Tree 11 := .close 43 0x92a898548273854232708720821082a98164985480547083876085a986a481946194a964856476549254915480547083405287428061821085a982a985a692a680967495a465426586a486946194a964986495648164
private theorem box36647_13_gram609_checked : box36647_13_gram609.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram608_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram609_run (by decide +kernel)

private def box36647_13_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram608_right.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a964985491549054805440525042904185a98096a4654265a9649864956485649164))).map Grid.toRows)
private def box36647_13_gram610_run0 : Option (Grid 11) := box36647_13_gram610_run0Rows.map Grid.ofRows
private theorem box36647_13_gram610_run0_eq : (box36647_13_gram608_right.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a964985491549054805440525042904185a98096a4654265a9649864956485649164)) = box36647_13_gram610_run0 := by decide +kernel

private def box36647_13_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram610_run0.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a964985491549054805440525042904185a9))).map Grid.toRows)
private def box36647_13_gram610_run8 : Option (Grid 11) := box36647_13_gram610_run8Rows.map Grid.ofRows
private theorem box36647_13_gram610_run8_eq : (box36647_13_gram610_run0.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a964985491549054805440525042904185a9)) = box36647_13_gram610_run8 := by decide +kernel

private def box36647_13_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram610_run8.bind (run row36647Orientation.signs 7 0xa120a0982165a0656194a084a964))).map Grid.toRows)
private def box36647_13_gram610_run16 : Option (Grid 11) := box36647_13_gram610_run16Rows.map Grid.ofRows
private theorem box36647_13_gram610_run16_eq : (box36647_13_gram610_run8.bind (run row36647Orientation.signs 7 0xa120a0982165a0656194a084a964)) = box36647_13_gram610_run16 := by decide +kernel

private theorem box36647_13_gram610_run : box36647_13_gram608_right.bind (run row36647Orientation.signs 23 0xa120a0982165a0656194a084a964985491549054805440525042904185a98096a4654265a9649864956485649164) = box36647_13_gram610_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa120a0982165a0656194a084a964985491549054805440525042904185a98096a4654265a9649864956485649164 box36647_13_gram610_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a0982165a0656194a084a964985491549054805440525042904185a9 box36647_13_gram610_run8_eq (box36647_13_gram610_run16_eq))

def box36647_13_gram610 : Tree 11 := .close 23 0xa120a0982165a0656194a084a964985491549054805440525042904185a98096a4654265a9649864956485649164
private theorem box36647_13_gram610_checked : box36647_13_gram610.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram608_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram610_run (by decide +kernel)

def box36647_13_gram608 : Tree 11 := .split 18 0x904186a46152605240524210a46542652165619491548154506260524052425140515041 4 6 (-156913523330732) box36647_13_gram609 box36647_13_gram610
private theorem box36647_13_gram608_checked : box36647_13_gram608.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram607_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram608_run box36647_13_gram608_left_eq box36647_13_gram608_right_eq box36647_13_gram609_checked box36647_13_gram610_checked

private def box36647_13_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram607_right.bind (run row36647Orientation.signs 8 0xa0988096a0849854a961a06190418041402181a985a6a16586a486949164915461542154645261526052405250425061a465426521656194a96498649564916491546452a0524251))).map Grid.toRows)
private def box36647_13_gram611_run0 : Option (Grid 11) := box36647_13_gram611_run0Rows.map Grid.ofRows
private theorem box36647_13_gram611_run0_eq : (box36647_13_gram607_right.bind (run row36647Orientation.signs 8 0xa0988096a0849854a961a06190418041402181a985a6a16586a486949164915461542154645261526052405250425061a465426521656194a96498649564916491546452a0524251)) = box36647_13_gram611_run0 := by decide +kernel

private def box36647_13_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram611_run0.bind (run row36647Orientation.signs 8 0xa0988096a0849854a961a06190418041402181a985a6a16586a486949164915461542154645261526052405250425061a465426521656194))).map Grid.toRows)
private def box36647_13_gram611_run8 : Option (Grid 11) := box36647_13_gram611_run8Rows.map Grid.ofRows
private theorem box36647_13_gram611_run8_eq : (box36647_13_gram611_run0.bind (run row36647Orientation.signs 8 0xa0988096a0849854a961a06190418041402181a985a6a16586a486949164915461542154645261526052405250425061a465426521656194)) = box36647_13_gram611_run8 := by decide +kernel

private def box36647_13_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram611_run8.bind (run row36647Orientation.signs 8 0xa0988096a0849854a961a06190418041402181a985a6a16586a48694916491546154215464526152))).map Grid.toRows)
private def box36647_13_gram611_run16 : Option (Grid 11) := box36647_13_gram611_run16Rows.map Grid.ofRows
private theorem box36647_13_gram611_run16_eq : (box36647_13_gram611_run8.bind (run row36647Orientation.signs 8 0xa0988096a0849854a961a06190418041402181a985a6a16586a48694916491546154215464526152)) = box36647_13_gram611_run16 := by decide +kernel

private def box36647_13_gram611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram611_run16.bind (run row36647Orientation.signs 8 0xa0988096a0849854a961a06190418041402181a985a6a165))).map Grid.toRows)
private def box36647_13_gram611_run24 : Option (Grid 11) := box36647_13_gram611_run24Rows.map Grid.ofRows
private theorem box36647_13_gram611_run24_eq : (box36647_13_gram611_run16.bind (run row36647Orientation.signs 8 0xa0988096a0849854a961a06190418041402181a985a6a165)) = box36647_13_gram611_run24 := by decide +kernel

private def box36647_13_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram611_run24.bind (run row36647Orientation.signs 4 0xa0988096a0849854))).map Grid.toRows)
private def box36647_13_gram611_run32 : Option (Grid 11) := box36647_13_gram611_run32Rows.map Grid.ofRows
private theorem box36647_13_gram611_run32_eq : (box36647_13_gram611_run24.bind (run row36647Orientation.signs 4 0xa0988096a0849854)) = box36647_13_gram611_run32 := by decide +kernel

private theorem box36647_13_gram611_run : box36647_13_gram607_right.bind (run row36647Orientation.signs 36 0xa0988096a0849854a961a06190418041402181a985a6a16586a486949164915461542154645261526052405250425061a465426521656194a96498649564916491546452a0524251) = box36647_13_gram611_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa0988096a0849854a961a06190418041402181a985a6a16586a486949164915461542154645261526052405250425061a465426521656194a96498649564916491546452a0524251 box36647_13_gram611_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa0988096a0849854a961a06190418041402181a985a6a16586a486949164915461542154645261526052405250425061a465426521656194 box36647_13_gram611_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa0988096a0849854a961a06190418041402181a985a6a16586a48694916491546154215464526152 box36647_13_gram611_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa0988096a0849854a961a06190418041402181a985a6a165 box36647_13_gram611_run24_eq (box36647_13_gram611_run32_eq))))

def box36647_13_gram611 : Tree 11 := .close 36 0xa0988096a0849854a961a06190418041402181a985a6a16586a486949164915461542154645261526052405250425061a465426521656194a96498649564916491546452a0524251
private theorem box36647_13_gram611_checked : box36647_13_gram611.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram607_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram611_run (by decide +kernel)

def box36647_13_gram607 : Tree 11 := .split 9 0x6152216561949154615221a6a26542659564 4 5 (14568752610477) box36647_13_gram608 box36647_13_gram611
private theorem box36647_13_gram607_checked : box36647_13_gram607.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram606_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram607_run box36647_13_gram607_left_eq box36647_13_gram607_right_eq box36647_13_gram608_checked box36647_13_gram611_checked

private def box36647_13_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram606_right.bind (run row36647Orientation.signs 8 0x82a9986486a4a96443a821a5a465a265426595647652))).map Grid.toRows)
private def box36647_13_gram612_run0 : Option (Grid 11) := box36647_13_gram612_run0Rows.map Grid.ofRows
private theorem box36647_13_gram612_run0_eq : (box36647_13_gram606_right.bind (run row36647Orientation.signs 8 0x82a9986486a4a96443a821a5a465a265426595647652)) = box36647_13_gram612_run0 := by decide +kernel

private def box36647_13_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram612_run0.bind (run row36647Orientation.signs 3 0x82a9986486a4))).map Grid.toRows)
private def box36647_13_gram612_run8 : Option (Grid 11) := box36647_13_gram612_run8Rows.map Grid.ofRows
private theorem box36647_13_gram612_run8_eq : (box36647_13_gram612_run0.bind (run row36647Orientation.signs 3 0x82a9986486a4)) = box36647_13_gram612_run8 := by decide +kernel

private theorem box36647_13_gram612_run : box36647_13_gram606_right.bind (run row36647Orientation.signs 11 0x82a9986486a4a96443a821a5a465a265426595647652) = box36647_13_gram612_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x82a9986486a4a96443a821a5a465a265426595647652 box36647_13_gram612_run0_eq (box36647_13_gram612_run8_eq)

private def box36647_13_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram612_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram612_left : Option (Grid 11) := box36647_13_gram612_leftRows.map Grid.ofRows
private theorem box36647_13_gram612_left_eq : splitChild? row36647Orientation.signs box36647_13_gram612_run8 0 0 4 5 (14568752610477) false = box36647_13_gram612_left := by decide +kernel

private def box36647_13_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram612_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram612_right : Option (Grid 11) := box36647_13_gram612_rightRows.map Grid.ofRows
private theorem box36647_13_gram612_right_eq : splitChild? row36647Orientation.signs box36647_13_gram612_run8 0 0 4 5 (14568752610477) true = box36647_13_gram612_right := by decide +kernel

private def box36647_13_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram612_left.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a96492549154715490546372506261526052405290417495a4654265956421545062a052605240515041))).map Grid.toRows)
private def box36647_13_gram613_run0 : Option (Grid 11) := box36647_13_gram613_run0Rows.map Grid.ofRows
private theorem box36647_13_gram613_run0_eq : (box36647_13_gram612_left.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a96492549154715490546372506261526052405290417495a4654265956421545062a052605240515041)) = box36647_13_gram613_run0 := by decide +kernel

private def box36647_13_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run0.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a96492549154715490546372506261526052405290417495a465))).map Grid.toRows)
private def box36647_13_gram613_run8 : Option (Grid 11) := box36647_13_gram613_run8Rows.map Grid.ofRows
private theorem box36647_13_gram613_run8_eq : (box36647_13_gram613_run0.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a96492549154715490546372506261526052405290417495a465)) = box36647_13_gram613_run8 := by decide +kernel

private def box36647_13_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run8.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a9649254915471549054))).map Grid.toRows)
private def box36647_13_gram613_run16 : Option (Grid 11) := box36647_13_gram613_run16Rows.map Grid.ofRows
private theorem box36647_13_gram613_run16_eq : (box36647_13_gram613_run8.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a9649254915471549054)) = box36647_13_gram613_run16 := by decide +kernel

private def box36647_13_gram613_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run16.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096))).map Grid.toRows)
private def box36647_13_gram613_run24 : Option (Grid 11) := box36647_13_gram613_run24Rows.map Grid.ofRows
private theorem box36647_13_gram613_run24_eq : (box36647_13_gram613_run16.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096)) = box36647_13_gram613_run24 := by decide +kernel

private def box36647_13_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run24.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854))).map Grid.toRows)
private def box36647_13_gram613_run32 : Option (Grid 11) := box36647_13_gram613_run32Rows.map Grid.ofRows
private theorem box36647_13_gram613_run32_eq : (box36647_13_gram613_run24.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854)) = box36647_13_gram613_run32 := by decide +kernel

private def box36647_13_gram613_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run32.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1))).map Grid.toRows)
private def box36647_13_gram613_run40 : Option (Grid 11) := box36647_13_gram613_run40Rows.map Grid.ofRows
private theorem box36647_13_gram613_run40_eq : (box36647_13_gram613_run32.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1)) = box36647_13_gram613_run40 := by decide +kernel

private def box36647_13_gram613_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run40.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384))).map Grid.toRows)
private def box36647_13_gram613_run48 : Option (Grid 11) := box36647_13_gram613_run48Rows.map Grid.ofRows
private theorem box36647_13_gram613_run48_eq : (box36647_13_gram613_run40.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384)) = box36647_13_gram613_run48 := by decide +kernel

private def box36647_13_gram613_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run48.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542))).map Grid.toRows)
private def box36647_13_gram613_run56 : Option (Grid 11) := box36647_13_gram613_run56Rows.map Grid.ofRows
private theorem box36647_13_gram613_run56_eq : (box36647_13_gram613_run48.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542)) = box36647_13_gram613_run56 := by decide +kernel

private def box36647_13_gram613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run56.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a9649854))).map Grid.toRows)
private def box36647_13_gram613_run64 : Option (Grid 11) := box36647_13_gram613_run64Rows.map Grid.ofRows
private theorem box36647_13_gram613_run64_eq : (box36647_13_gram613_run56.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a9649854)) = box36647_13_gram613_run64 := by decide +kernel

private def box36647_13_gram613_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run64.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a8))).map Grid.toRows)
private def box36647_13_gram613_run72 : Option (Grid 11) := box36647_13_gram613_run72Rows.map Grid.ofRows
private theorem box36647_13_gram613_run72_eq : (box36647_13_gram613_run64.bind (run row36647Orientation.signs 8 0x32813241823132803270816031608230431082a943a8)) = box36647_13_gram613_run72 := by decide +kernel

private def box36647_13_gram613_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram613_run72.bind (run row36647Orientation.signs 3 0x328132418231))).map Grid.toRows)
private def box36647_13_gram613_run80 : Option (Grid 11) := box36647_13_gram613_run80Rows.map Grid.ofRows
private theorem box36647_13_gram613_run80_eq : (box36647_13_gram613_run72.bind (run row36647Orientation.signs 3 0x328132418231)) = box36647_13_gram613_run80 := by decide +kernel

private theorem box36647_13_gram613_run : box36647_13_gram612_left.bind (run row36647Orientation.signs 83 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a96492549154715490546372506261526052405290417495a4654265956421545062a052605240515041) = box36647_13_gram613_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a96492549154715490546372506261526052405290417495a4654265956421545062a052605240515041 box36647_13_gram613_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a96492549154715490546372506261526052405290417495a465 box36647_13_gram613_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a9649254915471549054 box36647_13_gram613_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096 box36647_13_gram613_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854 box36647_13_gram613_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1 box36647_13_gram613_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384 box36647_13_gram613_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542 box36647_13_gram613_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a9649854 box36647_13_gram613_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x32813241823132803270816031608230431082a943a8 box36647_13_gram613_run72_eq (box36647_13_gram613_run80_eq))))))))))

def box36647_13_gram613 : Tree 11 := .close 83 0x32813241823132803270816031608230431082a943a842a840a892a6809686a5a065a96498549254815490547063a482605240528542504232a1a321316085a982a942a86384a964a4828230421043a88054405232a1a32132703160421082a9317663849854605240527061421085a985a692a68096216586a46194a96492549154715490546372506261526052405290417495a4654265956421545062a052605240515041
private theorem box36647_13_gram613_checked : box36647_13_gram613.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram612_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram613_run (by decide +kernel)

private def box36647_13_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram612_right.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a9614051502161949254915421546152425142652165619495649154a05285424251))).map Grid.toRows)
private def box36647_13_gram614_run0 : Option (Grid 11) := box36647_13_gram614_run0Rows.map Grid.ofRows
private theorem box36647_13_gram614_run0_eq : (box36647_13_gram612_right.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a9614051502161949254915421546152425142652165619495649154a05285424251)) = box36647_13_gram614_run0 := by decide +kernel

private def box36647_13_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram614_run0.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a96140515021619492549154215461524251))).map Grid.toRows)
private def box36647_13_gram614_run8 : Option (Grid 11) := box36647_13_gram614_run8Rows.map Grid.ofRows
private theorem box36647_13_gram614_run8_eq : (box36647_13_gram614_run0.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a96140515021619492549154215461524251)) = box36647_13_gram614_run8 := by decide +kernel

private def box36647_13_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram614_run8.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a961))).map Grid.toRows)
private def box36647_13_gram614_run16 : Option (Grid 11) := box36647_13_gram614_run16Rows.map Grid.ofRows
private theorem box36647_13_gram614_run16_eq : (box36647_13_gram614_run8.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a961)) = box36647_13_gram614_run16 := by decide +kernel

private def box36647_13_gram614_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram614_run16.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a06190418041a0214021))).map Grid.toRows)
private def box36647_13_gram614_run24 : Option (Grid 11) := box36647_13_gram614_run24Rows.map Grid.ofRows
private theorem box36647_13_gram614_run24_eq : (box36647_13_gram614_run16.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a06190418041a0214021)) = box36647_13_gram614_run24 := by decide +kernel

private def box36647_13_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram614_run24.bind (run row36647Orientation.signs 5 0xa4828290821082a990a8))).map Grid.toRows)
private def box36647_13_gram614_run32 : Option (Grid 11) := box36647_13_gram614_run32Rows.map Grid.ofRows
private theorem box36647_13_gram614_run32_eq : (box36647_13_gram614_run24.bind (run row36647Orientation.signs 5 0xa4828290821082a990a8)) = box36647_13_gram614_run32 := by decide +kernel

private theorem box36647_13_gram614_run : box36647_13_gram612_right.bind (run row36647Orientation.signs 37 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a9614051502161949254915421546152425142652165619495649154a05285424251) = box36647_13_gram614_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a9614051502161949254915421546152425142652165619495649154a05285424251 box36647_13_gram614_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a96140515021619492549154215461524251 box36647_13_gram614_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a961 box36647_13_gram614_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa4828290821082a990a898548054a961a06190418041a0214021 box36647_13_gram614_run24_eq (box36647_13_gram614_run32_eq))))

def box36647_13_gram614 : Tree 11 := .close 37 0xa4828290821082a990a898548054a961a06190418041a021402185a981a9a1658194619491646152a9614051502161949254915421546152425142652165619495649154a05285424251
private theorem box36647_13_gram614_checked : box36647_13_gram614.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram612_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram614_run (by decide +kernel)

def box36647_13_gram612 : Tree 11 := .split 11 0x82a9986486a4a96443a821a5a465a265426595647652 4 5 (14568752610477) box36647_13_gram613 box36647_13_gram614
private theorem box36647_13_gram612_checked : box36647_13_gram612.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram606_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram612_run box36647_13_gram612_left_eq box36647_13_gram612_right_eq box36647_13_gram613_checked box36647_13_gram614_checked

def box36647_13_gram606 : Tree 11 := .split 2 0x82a66194 5 6 (163102426405524) box36647_13_gram607 box36647_13_gram612
private theorem box36647_13_gram606_checked : box36647_13_gram606.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram592_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram606_run box36647_13_gram606_left_eq box36647_13_gram606_right_eq box36647_13_gram607_checked box36647_13_gram612_checked

def box36647_13_gram592 : Tree 11 := .split 1 0x42a6 4 6 (-163102426405526) box36647_13_gram593 box36647_13_gram606
theorem box36647_13_gram592_checked : box36647_13_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram558_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram592_run box36647_13_gram592_left_eq box36647_13_gram592_right_eq box36647_13_gram593_checked box36647_13_gram606_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
