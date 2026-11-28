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
private theorem box17503_13_gram801_run : box17503_13_gram800_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram800_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram800_left

private def box17503_13_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram800_left 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram801_left : Option (Grid 11) := box17503_13_gram801_leftRows.map Grid.ofRows
private theorem box17503_13_gram801_left_eq : splitChild? row17503Orientation.signs box17503_13_gram800_left 0 0 8 10 (-125969007956764) false = box17503_13_gram801_left := by decide +kernel

private def box17503_13_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram800_left 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram801_right : Option (Grid 11) := box17503_13_gram801_rightRows.map Grid.ofRows
private theorem box17503_13_gram801_right_eq : splitChild? row17503Orientation.signs box17503_13_gram800_left 0 0 8 10 (-125969007956764) true = box17503_13_gram801_right := by decide +kernel

private def box17503_13_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram801_left.bind (run row17503Orientation.signs 6 0x9041408182a5a28591a484a1))).map Grid.toRows)
private def box17503_13_gram802_run0 : Option (Grid 11) := box17503_13_gram802_run0Rows.map Grid.ofRows
private theorem box17503_13_gram802_run0_eq : (box17503_13_gram801_left.bind (run row17503Orientation.signs 6 0x9041408182a5a28591a484a1)) = box17503_13_gram802_run0 := by decide +kernel

private theorem box17503_13_gram802_run : box17503_13_gram801_left.bind (run row17503Orientation.signs 6 0x9041408182a5a28591a484a1) = box17503_13_gram802_run0 :=
  box17503_13_gram802_run0_eq

private def box17503_13_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram802_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram802_left : Option (Grid 11) := box17503_13_gram802_leftRows.map Grid.ofRows
private theorem box17503_13_gram802_left_eq : splitChild? row17503Orientation.signs box17503_13_gram802_run0 0 0 1 8 (80014236450439) false = box17503_13_gram802_left := by decide +kernel

private def box17503_13_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram802_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram802_right : Option (Grid 11) := box17503_13_gram802_rightRows.map Grid.ofRows
private theorem box17503_13_gram802_right_eq : splitChild? row17503Orientation.signs box17503_13_gram802_run0 0 0 1 8 (80014236450439) true = box17503_13_gram802_right := by decide +kernel

private def box17503_13_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram802_left.bind (run row17503Orientation.signs 8 0xa980421090814081218091a4a9818031))).map Grid.toRows)
private def box17503_13_gram803_run0 : Option (Grid 11) := box17503_13_gram803_run0Rows.map Grid.ofRows
private theorem box17503_13_gram803_run0_eq : (box17503_13_gram802_left.bind (run row17503Orientation.signs 8 0xa980421090814081218091a4a9818031)) = box17503_13_gram803_run0 := by decide +kernel

private theorem box17503_13_gram803_run : box17503_13_gram802_left.bind (run row17503Orientation.signs 8 0xa980421090814081218091a4a9818031) = box17503_13_gram803_run0 :=
  box17503_13_gram803_run0_eq

private def box17503_13_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram803_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram803_left : Option (Grid 11) := box17503_13_gram803_leftRows.map Grid.ofRows
private theorem box17503_13_gram803_left_eq : splitChild? row17503Orientation.signs box17503_13_gram803_run0 0 0 1 10 (163102426405524) false = box17503_13_gram803_left := by decide +kernel

private def box17503_13_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram803_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram803_right : Option (Grid 11) := box17503_13_gram803_rightRows.map Grid.ofRows
private theorem box17503_13_gram803_right_eq : splitChild? row17503Orientation.signs box17503_13_gram803_run0 0 0 1 10 (163102426405524) true = box17503_13_gram803_right := by decide +kernel

private def box17503_13_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram803_left.bind (run row17503Orientation.signs 8 0x84104098809490a2a940a28590529281408184a082a02180a28582a0958050a892a1a081a041))).map Grid.toRows)
private def box17503_13_gram804_run0 : Option (Grid 11) := box17503_13_gram804_run0Rows.map Grid.ofRows
private theorem box17503_13_gram804_run0_eq : (box17503_13_gram803_left.bind (run row17503Orientation.signs 8 0x84104098809490a2a940a28590529281408184a082a02180a28582a0958050a892a1a081a041)) = box17503_13_gram804_run0 := by decide +kernel

private def box17503_13_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram804_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2a940a28590529281408184a082a0))).map Grid.toRows)
private def box17503_13_gram804_run8 : Option (Grid 11) := box17503_13_gram804_run8Rows.map Grid.ofRows
private theorem box17503_13_gram804_run8_eq : (box17503_13_gram804_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2a940a28590529281408184a082a0)) = box17503_13_gram804_run8 := by decide +kernel

private def box17503_13_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram804_run8.bind (run row17503Orientation.signs 3 0x841040988094))).map Grid.toRows)
private def box17503_13_gram804_run16 : Option (Grid 11) := box17503_13_gram804_run16Rows.map Grid.ofRows
private theorem box17503_13_gram804_run16_eq : (box17503_13_gram804_run8.bind (run row17503Orientation.signs 3 0x841040988094)) = box17503_13_gram804_run16 := by decide +kernel

private theorem box17503_13_gram804_run : box17503_13_gram803_left.bind (run row17503Orientation.signs 19 0x84104098809490a2a940a28590529281408184a082a02180a28582a0958050a892a1a081a041) = box17503_13_gram804_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x84104098809490a2a940a28590529281408184a082a02180a28582a0958050a892a1a081a041 box17503_13_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098809490a2a940a28590529281408184a082a0 box17503_13_gram804_run8_eq (box17503_13_gram804_run16_eq))

def box17503_13_gram804 : Tree 11 := .close 19 0x84104098809490a2a940a28590529281408184a082a02180a28582a0958050a892a1a081a041
private theorem box17503_13_gram804_checked : box17503_13_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram803_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram804_run (by decide +kernel)

private def box17503_13_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram803_right.bind (run row17503Orientation.signs 8 0x809180318190918091a490a2a092a941918090a2905292a195802180a28582a0a980a285908182a050a8a28591a48254a081a04142804281408184a142a1))).map Grid.toRows)
private def box17503_13_gram805_run0 : Option (Grid 11) := box17503_13_gram805_run0Rows.map Grid.ofRows
private theorem box17503_13_gram805_run0_eq : (box17503_13_gram803_right.bind (run row17503Orientation.signs 8 0x809180318190918091a490a2a092a941918090a2905292a195802180a28582a0a980a285908182a050a8a28591a48254a081a04142804281408184a142a1)) = box17503_13_gram805_run0 := by decide +kernel

private def box17503_13_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram805_run0.bind (run row17503Orientation.signs 8 0x809180318190918091a490a2a092a941918090a2905292a195802180a28582a0a980a285908182a050a8a28591a4))).map Grid.toRows)
private def box17503_13_gram805_run8 : Option (Grid 11) := box17503_13_gram805_run8Rows.map Grid.ofRows
private theorem box17503_13_gram805_run8_eq : (box17503_13_gram805_run0.bind (run row17503Orientation.signs 8 0x809180318190918091a490a2a092a941918090a2905292a195802180a28582a0a980a285908182a050a8a28591a4)) = box17503_13_gram805_run8 := by decide +kernel

private def box17503_13_gram805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram805_run8.bind (run row17503Orientation.signs 8 0x809180318190918091a490a2a092a941918090a2905292a195802180a285))).map Grid.toRows)
private def box17503_13_gram805_run16 : Option (Grid 11) := box17503_13_gram805_run16Rows.map Grid.ofRows
private theorem box17503_13_gram805_run16_eq : (box17503_13_gram805_run8.bind (run row17503Orientation.signs 8 0x809180318190918091a490a2a092a941918090a2905292a195802180a285)) = box17503_13_gram805_run16 := by decide +kernel

private def box17503_13_gram805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram805_run16.bind (run row17503Orientation.signs 7 0x809180318190918091a490a2a092))).map Grid.toRows)
private def box17503_13_gram805_run24 : Option (Grid 11) := box17503_13_gram805_run24Rows.map Grid.ofRows
private theorem box17503_13_gram805_run24_eq : (box17503_13_gram805_run16.bind (run row17503Orientation.signs 7 0x809180318190918091a490a2a092)) = box17503_13_gram805_run24 := by decide +kernel

private theorem box17503_13_gram805_run : box17503_13_gram803_right.bind (run row17503Orientation.signs 31 0x809180318190918091a490a2a092a941918090a2905292a195802180a28582a0a980a285908182a050a8a28591a48254a081a04142804281408184a142a1) = box17503_13_gram805_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809180318190918091a490a2a092a941918090a2905292a195802180a28582a0a980a285908182a050a8a28591a48254a081a04142804281408184a142a1 box17503_13_gram805_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809180318190918091a490a2a092a941918090a2905292a195802180a28582a0a980a285908182a050a8a28591a4 box17503_13_gram805_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809180318190918091a490a2a092a941918090a2905292a195802180a285 box17503_13_gram805_run16_eq (box17503_13_gram805_run24_eq)))

def box17503_13_gram805 : Tree 11 := .close 31 0x809180318190918091a490a2a092a941918090a2905292a195802180a28582a0a980a285908182a050a8a28591a48254a081a04142804281408184a142a1
private theorem box17503_13_gram805_checked : box17503_13_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram803_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram805_run (by decide +kernel)

def box17503_13_gram803 : Tree 11 := .split 8 0xa980421090814081218091a4a9818031 1 10 (163102426405524) box17503_13_gram804 box17503_13_gram805
private theorem box17503_13_gram803_checked : box17503_13_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram802_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram803_run box17503_13_gram803_left_eq box17503_13_gram803_right_eq box17503_13_gram804_checked box17503_13_gram805_checked

private def box17503_13_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram802_right.bind (run row17503Orientation.signs 8 0x9081849091a4a980908191a891a4a9818031))).map Grid.toRows)
private def box17503_13_gram806_run0 : Option (Grid 11) := box17503_13_gram806_run0Rows.map Grid.ofRows
private theorem box17503_13_gram806_run0_eq : (box17503_13_gram802_right.bind (run row17503Orientation.signs 8 0x9081849091a4a980908191a891a4a9818031)) = box17503_13_gram806_run0 := by decide +kernel

private def box17503_13_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram806_run0.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_13_gram806_run8 : Option (Grid 11) := box17503_13_gram806_run8Rows.map Grid.ofRows
private theorem box17503_13_gram806_run8_eq : (box17503_13_gram806_run0.bind (run row17503Orientation.signs 1 0x9081)) = box17503_13_gram806_run8 := by decide +kernel

private theorem box17503_13_gram806_run : box17503_13_gram802_right.bind (run row17503Orientation.signs 9 0x9081849091a4a980908191a891a4a9818031) = box17503_13_gram806_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9081849091a4a980908191a891a4a9818031 box17503_13_gram806_run0_eq (box17503_13_gram806_run8_eq)

private def box17503_13_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram806_run8 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram806_left : Option (Grid 11) := box17503_13_gram806_leftRows.map Grid.ofRows
private theorem box17503_13_gram806_left_eq : splitChild? row17503Orientation.signs box17503_13_gram806_run8 0 0 1 10 (163102426405524) false = box17503_13_gram806_left := by decide +kernel

private def box17503_13_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram806_run8 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram806_right : Option (Grid 11) := box17503_13_gram806_rightRows.map Grid.ofRows
private theorem box17503_13_gram806_right_eq : splitChild? row17503Orientation.signs box17503_13_gram806_run8 0 0 1 10 (163102426405524) true = box17503_13_gram806_right := by decide +kernel

private def box17503_13_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram806_left.bind (run row17503Orientation.signs 6 0x51a454a1a041408151a484a1))).map Grid.toRows)
private def box17503_13_gram807_run0 : Option (Grid 11) := box17503_13_gram807_run0Rows.map Grid.ofRows
private theorem box17503_13_gram807_run0_eq : (box17503_13_gram806_left.bind (run row17503Orientation.signs 6 0x51a454a1a041408151a484a1)) = box17503_13_gram807_run0 := by decide +kernel

private theorem box17503_13_gram807_run : box17503_13_gram806_left.bind (run row17503Orientation.signs 6 0x51a454a1a041408151a484a1) = box17503_13_gram807_run0 :=
  box17503_13_gram807_run0_eq

private def box17503_13_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram807_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram807_left : Option (Grid 11) := box17503_13_gram807_leftRows.map Grid.ofRows
private theorem box17503_13_gram807_left_eq : splitChild? row17503Orientation.signs box17503_13_gram807_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram807_left := by decide +kernel

private def box17503_13_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram807_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram807_right : Option (Grid 11) := box17503_13_gram807_rightRows.map Grid.ofRows
private theorem box17503_13_gram807_right_eq : splitChild? row17503Orientation.signs box17503_13_gram807_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram807_right := by decide +kernel

private def box17503_13_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram807_left.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a2539381428161204210321064a96052a980218095a853a891a850a882a5a28591a487a184a1a381a081a980))).map Grid.toRows)
private def box17503_13_gram808_run0 : Option (Grid 11) := box17503_13_gram808_run0Rows.map Grid.ofRows
private theorem box17503_13_gram808_run0_eq : (box17503_13_gram807_left.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a2539381428161204210321064a96052a980218095a853a891a850a882a5a28591a487a184a1a381a081a980)) = box17503_13_gram808_run0 := by decide +kernel

private def box17503_13_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram808_run0.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a2539381428161204210321064a96052a980218095a853a891a850a8))).map Grid.toRows)
private def box17503_13_gram808_run8 : Option (Grid 11) := box17503_13_gram808_run8Rows.map Grid.ofRows
private theorem box17503_13_gram808_run8_eq : (box17503_13_gram808_run0.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a2539381428161204210321064a96052a980218095a853a891a850a8)) = box17503_13_gram808_run8 := by decide +kernel

private def box17503_13_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram808_run8.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a25393814281612042103210))).map Grid.toRows)
private def box17503_13_gram808_run16 : Option (Grid 11) := box17503_13_gram808_run16Rows.map Grid.ofRows
private theorem box17503_13_gram808_run16_eq : (box17503_13_gram808_run8.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a25393814281612042103210)) = box17503_13_gram808_run16 := by decide +kernel

private def box17503_13_gram808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram808_run16.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4))).map Grid.toRows)
private def box17503_13_gram808_run24 : Option (Grid 11) := box17503_13_gram808_run24Rows.map Grid.ofRows
private theorem box17503_13_gram808_run24_eq : (box17503_13_gram808_run16.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4)) = box17503_13_gram808_run24 := by decide +kernel

private def box17503_13_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram808_run24.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253))).map Grid.toRows)
private def box17503_13_gram808_run32 : Option (Grid 11) := box17503_13_gram808_run32Rows.map Grid.ofRows
private theorem box17503_13_gram808_run32_eq : (box17503_13_gram808_run24.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253)) = box17503_13_gram808_run32 := by decide +kernel

private def box17503_13_gram808_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram808_run32.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a941918021808240))).map Grid.toRows)
private def box17503_13_gram808_run40 : Option (Grid 11) := box17503_13_gram808_run40Rows.map Grid.ofRows
private theorem box17503_13_gram808_run40_eq : (box17503_13_gram808_run32.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a941918021808240)) = box17503_13_gram808_run40 := by decide +kernel

private def box17503_13_gram808_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram808_run40.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a4))).map Grid.toRows)
private def box17503_13_gram808_run48 : Option (Grid 11) := box17503_13_gram808_run48Rows.map Grid.ofRows
private theorem box17503_13_gram808_run48_eq : (box17503_13_gram808_run40.bind (run row17503Orientation.signs 8 0x6092608292a160818621618021806120821021a9a28591a4)) = box17503_13_gram808_run48 := by decide +kernel

private def box17503_13_gram808_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram808_run48.bind (run row17503Orientation.signs 4 0x6092608292a16081))).map Grid.toRows)
private def box17503_13_gram808_run56 : Option (Grid 11) := box17503_13_gram808_run56Rows.map Grid.ofRows
private theorem box17503_13_gram808_run56_eq : (box17503_13_gram808_run48.bind (run row17503Orientation.signs 4 0x6092608292a16081)) = box17503_13_gram808_run56 := by decide +kernel

private theorem box17503_13_gram808_run : box17503_13_gram807_left.bind (run row17503Orientation.signs 60 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a2539381428161204210321064a96052a980218095a853a891a850a882a5a28591a487a184a1a381a081a980) = box17503_13_gram808_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a2539381428161204210321064a96052a980218095a853a891a850a882a5a28591a487a184a1a381a081a980 box17503_13_gram808_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a2539381428161204210321064a96052a980218095a853a891a850a8 box17503_13_gram808_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a25393814281612042103210 box17503_13_gram808_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4 box17503_13_gram808_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253 box17503_13_gram808_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a941918021808240 box17503_13_gram808_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x6092608292a160818621618021806120821021a9a28591a4 box17503_13_gram808_run48_eq (box17503_13_gram808_run56_eq)))))))

def box17503_13_gram808 : Tree 11 := .close 60 0x6092608292a160818621618021806120821021a9a28591a461946084869292a1a9419180218082404296905292a16480918021808254a253905292a140818671a3218490428091a4619495a3a2539381428161204210321064a96052a980218095a853a891a850a882a5a28591a487a184a1a381a081a980
private theorem box17503_13_gram808_checked : box17503_13_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram807_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram808_run (by decide +kernel)

private def box17503_13_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram807_right.bind (run row17503Orientation.signs 6 0x605254a151a850a884a1a081))).map Grid.toRows)
private def box17503_13_gram809_run0 : Option (Grid 11) := box17503_13_gram809_run0Rows.map Grid.ofRows
private theorem box17503_13_gram809_run0_eq : (box17503_13_gram807_right.bind (run row17503Orientation.signs 6 0x605254a151a850a884a1a081)) = box17503_13_gram809_run0 := by decide +kernel

private theorem box17503_13_gram809_run : box17503_13_gram807_right.bind (run row17503Orientation.signs 6 0x605254a151a850a884a1a081) = box17503_13_gram809_run0 :=
  box17503_13_gram809_run0_eq

private def box17503_13_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram809_run0 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram809_left : Option (Grid 11) := box17503_13_gram809_leftRows.map Grid.ofRows
private theorem box17503_13_gram809_left_eq : splitChild? row17503Orientation.signs box17503_13_gram809_run0 0 0 1 8 (92036397290824) false = box17503_13_gram809_left := by decide +kernel

private def box17503_13_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram809_run0 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram809_right : Option (Grid 11) := box17503_13_gram809_rightRows.map Grid.ofRows
private theorem box17503_13_gram809_right_eq : splitChild? row17503Orientation.signs box17503_13_gram809_run0 0 0 1 8 (92036397290824) true = box17503_13_gram809_right := by decide +kernel

private def box17503_13_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram809_left.bind (run row17503Orientation.signs 8 0xa940a920a28590529281408184a082a09580a285825484a192a14281a0819081425180312180))).map Grid.toRows)
private def box17503_13_gram810_run0 : Option (Grid 11) := box17503_13_gram810_run0Rows.map Grid.ofRows
private theorem box17503_13_gram810_run0_eq : (box17503_13_gram809_left.bind (run row17503Orientation.signs 8 0xa940a920a28590529281408184a082a09580a285825484a192a14281a0819081425180312180)) = box17503_13_gram810_run0 := by decide +kernel

private def box17503_13_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram810_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590529281408184a082a09580a2858254))).map Grid.toRows)
private def box17503_13_gram810_run8 : Option (Grid 11) := box17503_13_gram810_run8Rows.map Grid.ofRows
private theorem box17503_13_gram810_run8_eq : (box17503_13_gram810_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590529281408184a082a09580a2858254)) = box17503_13_gram810_run8 := by decide +kernel

private def box17503_13_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram810_run8.bind (run row17503Orientation.signs 3 0xa940a920a285))).map Grid.toRows)
private def box17503_13_gram810_run16 : Option (Grid 11) := box17503_13_gram810_run16Rows.map Grid.ofRows
private theorem box17503_13_gram810_run16_eq : (box17503_13_gram810_run8.bind (run row17503Orientation.signs 3 0xa940a920a285)) = box17503_13_gram810_run16 := by decide +kernel

private theorem box17503_13_gram810_run : box17503_13_gram809_left.bind (run row17503Orientation.signs 19 0xa940a920a28590529281408184a082a09580a285825484a192a14281a0819081425180312180) = box17503_13_gram810_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa940a920a28590529281408184a082a09580a285825484a192a14281a0819081425180312180 box17503_13_gram810_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a920a28590529281408184a082a09580a2858254 box17503_13_gram810_run8_eq (box17503_13_gram810_run16_eq))

def box17503_13_gram810 : Tree 11 := .close 19 0xa940a920a28590529281408184a082a09580a285825484a192a14281a0819081425180312180
private theorem box17503_13_gram810_checked : box17503_13_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram809_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram810_run (by decide +kernel)

private def box17503_13_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram809_right.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a14281a251425182a064802180215051a850a886a787a184a1a08140818031))).map Grid.toRows)
private def box17503_13_gram811_run0 : Option (Grid 11) := box17503_13_gram811_run0Rows.map Grid.ofRows
private theorem box17503_13_gram811_run0_eq : (box17503_13_gram809_right.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a14281a251425182a064802180215051a850a886a787a184a1a08140818031)) = box17503_13_gram811_run0 := by decide +kernel

private def box17503_13_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram811_run0.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a14281a251425182a0648021802150))).map Grid.toRows)
private def box17503_13_gram811_run8 : Option (Grid 11) := box17503_13_gram811_run8Rows.map Grid.ofRows
private theorem box17503_13_gram811_run8_eq : (box17503_13_gram811_run0.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a14281a251425182a0648021802150)) = box17503_13_gram811_run8 := by decide +kernel

private def box17503_13_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram811_run8.bind (run row17503Orientation.signs 6 0xa1422180824084204296a285))).map Grid.toRows)
private def box17503_13_gram811_run16 : Option (Grid 11) := box17503_13_gram811_run16Rows.map Grid.ofRows
private theorem box17503_13_gram811_run16_eq : (box17503_13_gram811_run8.bind (run row17503Orientation.signs 6 0xa1422180824084204296a285)) = box17503_13_gram811_run16 := by decide +kernel

private theorem box17503_13_gram811_run : box17503_13_gram809_right.bind (run row17503Orientation.signs 22 0xa1422180824084204296a28592a14281a251425182a064802180215051a850a886a787a184a1a08140818031) = box17503_13_gram811_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa1422180824084204296a28592a14281a251425182a064802180215051a850a886a787a184a1a08140818031 box17503_13_gram811_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa1422180824084204296a28592a14281a251425182a0648021802150 box17503_13_gram811_run8_eq (box17503_13_gram811_run16_eq))

def box17503_13_gram811 : Tree 11 := .close 22 0xa1422180824084204296a28592a14281a251425182a064802180215051a850a886a787a184a1a08140818031
private theorem box17503_13_gram811_checked : box17503_13_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram809_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram811_run (by decide +kernel)

def box17503_13_gram809 : Tree 11 := .split 6 0x605254a151a850a884a1a081 1 8 (92036397290824) box17503_13_gram810 box17503_13_gram811
private theorem box17503_13_gram809_checked : box17503_13_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram807_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram809_run box17503_13_gram809_left_eq box17503_13_gram809_right_eq box17503_13_gram810_checked box17503_13_gram811_checked

def box17503_13_gram807 : Tree 11 := .split 6 0x51a454a1a041408151a484a1 8 10 (-138346814106351) box17503_13_gram808 box17503_13_gram809
private theorem box17503_13_gram807_checked : box17503_13_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram806_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram807_run box17503_13_gram807_left_eq box17503_13_gram807_right_eq box17503_13_gram808_checked box17503_13_gram809_checked

private def box17503_13_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram806_right.bind (run row17503Orientation.signs 8 0x54a14381408153a891a451a4718387a184a1a381a081a031))).map Grid.toRows)
private def box17503_13_gram812_run0 : Option (Grid 11) := box17503_13_gram812_run0Rows.map Grid.ofRows
private theorem box17503_13_gram812_run0_eq : (box17503_13_gram806_right.bind (run row17503Orientation.signs 8 0x54a14381408153a891a451a4718387a184a1a381a081a031)) = box17503_13_gram812_run0 := by decide +kernel

private def box17503_13_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram812_run0.bind (run row17503Orientation.signs 4 0x54a14381408153a8))).map Grid.toRows)
private def box17503_13_gram812_run8 : Option (Grid 11) := box17503_13_gram812_run8Rows.map Grid.ofRows
private theorem box17503_13_gram812_run8_eq : (box17503_13_gram812_run0.bind (run row17503Orientation.signs 4 0x54a14381408153a8)) = box17503_13_gram812_run8 := by decide +kernel

private theorem box17503_13_gram812_run : box17503_13_gram806_right.bind (run row17503Orientation.signs 12 0x54a14381408153a891a451a4718387a184a1a381a081a031) = box17503_13_gram812_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a14381408153a891a451a4718387a184a1a381a081a031 box17503_13_gram812_run0_eq (box17503_13_gram812_run8_eq)

private def box17503_13_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram812_run8 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram812_left : Option (Grid 11) := box17503_13_gram812_leftRows.map Grid.ofRows
private theorem box17503_13_gram812_left_eq : splitChild? row17503Orientation.signs box17503_13_gram812_run8 0 0 8 10 (-138346814106351) false = box17503_13_gram812_left := by decide +kernel

private def box17503_13_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram812_run8 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram812_right : Option (Grid 11) := box17503_13_gram812_rightRows.map Grid.ofRows
private theorem box17503_13_gram812_right_eq : splitChild? row17503Orientation.signs box17503_13_gram812_run8 0 0 8 10 (-138346814106351) true = box17503_13_gram812_right := by decide +kernel

private def box17503_13_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram812_left.bind (run row17503Orientation.signs 8 0x8621618021808240842061204296619460949062605292a14281908142516480218091a851a850a8a09886a782a5a28591a4608454a3867387a184a1a981a381a081))).map Grid.toRows)
private def box17503_13_gram813_run0 : Option (Grid 11) := box17503_13_gram813_run0Rows.map Grid.ofRows
private theorem box17503_13_gram813_run0_eq : (box17503_13_gram812_left.bind (run row17503Orientation.signs 8 0x8621618021808240842061204296619460949062605292a14281908142516480218091a851a850a8a09886a782a5a28591a4608454a3867387a184a1a981a381a081)) = box17503_13_gram813_run0 := by decide +kernel

private def box17503_13_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram813_run0.bind (run row17503Orientation.signs 8 0x8621618021808240842061204296619460949062605292a14281908142516480218091a851a850a8a09886a782a5a28591a4))).map Grid.toRows)
private def box17503_13_gram813_run8 : Option (Grid 11) := box17503_13_gram813_run8Rows.map Grid.ofRows
private theorem box17503_13_gram813_run8_eq : (box17503_13_gram813_run0.bind (run row17503Orientation.signs 8 0x8621618021808240842061204296619460949062605292a14281908142516480218091a851a850a8a09886a782a5a28591a4)) = box17503_13_gram813_run8 := by decide +kernel

private def box17503_13_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram813_run8.bind (run row17503Orientation.signs 8 0x8621618021808240842061204296619460949062605292a142819081425164802180))).map Grid.toRows)
private def box17503_13_gram813_run16 : Option (Grid 11) := box17503_13_gram813_run16Rows.map Grid.ofRows
private theorem box17503_13_gram813_run16_eq : (box17503_13_gram813_run8.bind (run row17503Orientation.signs 8 0x8621618021808240842061204296619460949062605292a142819081425164802180)) = box17503_13_gram813_run16 := by decide +kernel

private def box17503_13_gram813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram813_run16.bind (run row17503Orientation.signs 8 0x862161802180824084206120429661946094))).map Grid.toRows)
private def box17503_13_gram813_run24 : Option (Grid 11) := box17503_13_gram813_run24Rows.map Grid.ofRows
private theorem box17503_13_gram813_run24_eq : (box17503_13_gram813_run16.bind (run row17503Orientation.signs 8 0x862161802180824084206120429661946094)) = box17503_13_gram813_run24 := by decide +kernel

private def box17503_13_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram813_run24.bind (run row17503Orientation.signs 1 0x8621))).map Grid.toRows)
private def box17503_13_gram813_run32 : Option (Grid 11) := box17503_13_gram813_run32Rows.map Grid.ofRows
private theorem box17503_13_gram813_run32_eq : (box17503_13_gram813_run24.bind (run row17503Orientation.signs 1 0x8621)) = box17503_13_gram813_run32 := by decide +kernel

private theorem box17503_13_gram813_run : box17503_13_gram812_left.bind (run row17503Orientation.signs 33 0x8621618021808240842061204296619460949062605292a14281908142516480218091a851a850a8a09886a782a5a28591a4608454a3867387a184a1a981a381a081) = box17503_13_gram813_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8621618021808240842061204296619460949062605292a14281908142516480218091a851a850a8a09886a782a5a28591a4608454a3867387a184a1a981a381a081 box17503_13_gram813_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8621618021808240842061204296619460949062605292a14281908142516480218091a851a850a8a09886a782a5a28591a4 box17503_13_gram813_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8621618021808240842061204296619460949062605292a142819081425164802180 box17503_13_gram813_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x862161802180824084206120429661946094 box17503_13_gram813_run24_eq (box17503_13_gram813_run32_eq))))

def box17503_13_gram813 : Tree 11 := .close 33 0x8621618021808240842061204296619460949062605292a14281908142516480218091a851a850a8a09886a782a5a28591a4608454a3867387a184a1a981a381a081
private theorem box17503_13_gram813_checked : box17503_13_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram812_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram813_run (by decide +kernel)

private def box17503_13_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram812_right.bind (run row17503Orientation.signs 8 0x608486716194648060529781938191a851a850a886a751a454a3a381))).map Grid.toRows)
private def box17503_13_gram814_run0 : Option (Grid 11) := box17503_13_gram814_run0Rows.map Grid.ofRows
private theorem box17503_13_gram814_run0_eq : (box17503_13_gram812_right.bind (run row17503Orientation.signs 8 0x608486716194648060529781938191a851a850a886a751a454a3a381)) = box17503_13_gram814_run0 := by decide +kernel

private def box17503_13_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram814_run0.bind (run row17503Orientation.signs 6 0x608486716194648060529781))).map Grid.toRows)
private def box17503_13_gram814_run8 : Option (Grid 11) := box17503_13_gram814_run8Rows.map Grid.ofRows
private theorem box17503_13_gram814_run8_eq : (box17503_13_gram814_run0.bind (run row17503Orientation.signs 6 0x608486716194648060529781)) = box17503_13_gram814_run8 := by decide +kernel

private theorem box17503_13_gram814_run : box17503_13_gram812_right.bind (run row17503Orientation.signs 14 0x608486716194648060529781938191a851a850a886a751a454a3a381) = box17503_13_gram814_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x608486716194648060529781938191a851a850a886a751a454a3a381 box17503_13_gram814_run0_eq (box17503_13_gram814_run8_eq)

private def box17503_13_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram814_run8 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram814_left : Option (Grid 11) := box17503_13_gram814_leftRows.map Grid.ofRows
private theorem box17503_13_gram814_left_eq : splitChild? row17503Orientation.signs box17503_13_gram814_run8 0 0 1 8 (92036397290824) false = box17503_13_gram814_left := by decide +kernel

private def box17503_13_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram814_run8 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram814_right : Option (Grid 11) := box17503_13_gram814_rightRows.map Grid.ofRows
private theorem box17503_13_gram814_right_eq : splitChild? row17503Orientation.signs box17503_13_gram814_run8 0 0 1 8 (92036397290824) true = box17503_13_gram814_right := by decide +kernel

private def box17503_13_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram814_left.bind (run row17503Orientation.signs 8 0x8291928191802180824084204296906284a142814081927142519231803164802180))).map Grid.toRows)
private def box17503_13_gram815_run0 : Option (Grid 11) := box17503_13_gram815_run0Rows.map Grid.ofRows
private theorem box17503_13_gram815_run0_eq : (box17503_13_gram814_left.bind (run row17503Orientation.signs 8 0x8291928191802180824084204296906284a142814081927142519231803164802180)) = box17503_13_gram815_run0 := by decide +kernel

private def box17503_13_gram815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram815_run0.bind (run row17503Orientation.signs 8 0x8291928191802180824084204296906284a1))).map Grid.toRows)
private def box17503_13_gram815_run8 : Option (Grid 11) := box17503_13_gram815_run8Rows.map Grid.ofRows
private theorem box17503_13_gram815_run8_eq : (box17503_13_gram815_run0.bind (run row17503Orientation.signs 8 0x8291928191802180824084204296906284a1)) = box17503_13_gram815_run8 := by decide +kernel

private def box17503_13_gram815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram815_run8.bind (run row17503Orientation.signs 1 0x8291))).map Grid.toRows)
private def box17503_13_gram815_run16 : Option (Grid 11) := box17503_13_gram815_run16Rows.map Grid.ofRows
private theorem box17503_13_gram815_run16_eq : (box17503_13_gram815_run8.bind (run row17503Orientation.signs 1 0x8291)) = box17503_13_gram815_run16 := by decide +kernel

private theorem box17503_13_gram815_run : box17503_13_gram814_left.bind (run row17503Orientation.signs 17 0x8291928191802180824084204296906284a142814081927142519231803164802180) = box17503_13_gram815_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8291928191802180824084204296906284a142814081927142519231803164802180 box17503_13_gram815_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8291928191802180824084204296906284a1 box17503_13_gram815_run8_eq (box17503_13_gram815_run16_eq))

def box17503_13_gram815 : Tree 11 := .close 17 0x8291928191802180824084204296906284a142814081927142519231803164802180
private theorem box17503_13_gram815_checked : box17503_13_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram814_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram815_run (by decide +kernel)

private def box17503_13_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram814_right.bind (run row17503Orientation.signs 8 0x209660949062605292a140818490a98064802180215091a851a850a85198a098608495a384a1a981a081908140818031))).map Grid.toRows)
private def box17503_13_gram816_run0 : Option (Grid 11) := box17503_13_gram816_run0Rows.map Grid.ofRows
private theorem box17503_13_gram816_run0_eq : (box17503_13_gram814_right.bind (run row17503Orientation.signs 8 0x209660949062605292a140818490a98064802180215091a851a850a85198a098608495a384a1a981a081908140818031)) = box17503_13_gram816_run0 := by decide +kernel

private def box17503_13_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram816_run0.bind (run row17503Orientation.signs 8 0x209660949062605292a140818490a98064802180215091a851a850a85198a098))).map Grid.toRows)
private def box17503_13_gram816_run8 : Option (Grid 11) := box17503_13_gram816_run8Rows.map Grid.ofRows
private theorem box17503_13_gram816_run8_eq : (box17503_13_gram816_run0.bind (run row17503Orientation.signs 8 0x209660949062605292a140818490a98064802180215091a851a850a85198a098)) = box17503_13_gram816_run8 := by decide +kernel

private def box17503_13_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram816_run8.bind (run row17503Orientation.signs 8 0x209660949062605292a140818490a980))).map Grid.toRows)
private def box17503_13_gram816_run16 : Option (Grid 11) := box17503_13_gram816_run16Rows.map Grid.ofRows
private theorem box17503_13_gram816_run16_eq : (box17503_13_gram816_run8.bind (run row17503Orientation.signs 8 0x209660949062605292a140818490a980)) = box17503_13_gram816_run16 := by decide +kernel

private theorem box17503_13_gram816_run : box17503_13_gram814_right.bind (run row17503Orientation.signs 24 0x209660949062605292a140818490a98064802180215091a851a850a85198a098608495a384a1a981a081908140818031) = box17503_13_gram816_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x209660949062605292a140818490a98064802180215091a851a850a85198a098608495a384a1a981a081908140818031 box17503_13_gram816_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x209660949062605292a140818490a98064802180215091a851a850a85198a098 box17503_13_gram816_run8_eq (box17503_13_gram816_run16_eq))

def box17503_13_gram816 : Tree 11 := .close 24 0x209660949062605292a140818490a98064802180215091a851a850a85198a098608495a384a1a981a081908140818031
private theorem box17503_13_gram816_checked : box17503_13_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram814_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram816_run (by decide +kernel)

def box17503_13_gram814 : Tree 11 := .split 14 0x608486716194648060529781938191a851a850a886a751a454a3a381 1 8 (92036397290824) box17503_13_gram815 box17503_13_gram816
private theorem box17503_13_gram814_checked : box17503_13_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram812_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram814_run box17503_13_gram814_left_eq box17503_13_gram814_right_eq box17503_13_gram815_checked box17503_13_gram816_checked

def box17503_13_gram812 : Tree 11 := .split 12 0x54a14381408153a891a451a4718387a184a1a381a081a031 8 10 (-138346814106351) box17503_13_gram813 box17503_13_gram814
private theorem box17503_13_gram812_checked : box17503_13_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram806_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram812_run box17503_13_gram812_left_eq box17503_13_gram812_right_eq box17503_13_gram813_checked box17503_13_gram814_checked

def box17503_13_gram806 : Tree 11 := .split 9 0x9081849091a4a980908191a891a4a9818031 1 10 (163102426405524) box17503_13_gram807 box17503_13_gram812
private theorem box17503_13_gram806_checked : box17503_13_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram802_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram806_run box17503_13_gram806_left_eq box17503_13_gram806_right_eq box17503_13_gram807_checked box17503_13_gram812_checked

def box17503_13_gram802 : Tree 11 := .split 6 0x9041408182a5a28591a484a1 1 8 (80014236450439) box17503_13_gram803 box17503_13_gram806
private theorem box17503_13_gram802_checked : box17503_13_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram801_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram802_run box17503_13_gram802_left_eq box17503_13_gram802_right_eq box17503_13_gram803_checked box17503_13_gram806_checked

private theorem box17503_13_gram817_run : box17503_13_gram801_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram801_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram801_right

private def box17503_13_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram801_right 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram817_left : Option (Grid 11) := box17503_13_gram817_leftRows.map Grid.ofRows
private theorem box17503_13_gram817_left_eq : splitChild? row17503Orientation.signs box17503_13_gram801_right 0 0 1 8 (80014236450439) false = box17503_13_gram817_left := by decide +kernel

private def box17503_13_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram801_right 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram817_right : Option (Grid 11) := box17503_13_gram817_rightRows.map Grid.ofRows
private theorem box17503_13_gram817_right_eq : splitChild? row17503Orientation.signs box17503_13_gram801_right 0 0 1 8 (80014236450439) true = box17503_13_gram817_right := by decide +kernel

private def box17503_13_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram817_left.bind (run row17503Orientation.signs 8 0x908140819184978184a0a0814081a071904191a484a1a9817081408187318031))).map Grid.toRows)
private def box17503_13_gram818_run0 : Option (Grid 11) := box17503_13_gram818_run0Rows.map Grid.ofRows
private theorem box17503_13_gram818_run0_eq : (box17503_13_gram817_left.bind (run row17503Orientation.signs 8 0x908140819184978184a0a0814081a071904191a484a1a9817081408187318031)) = box17503_13_gram818_run0 := by decide +kernel

private def box17503_13_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram818_run0.bind (run row17503Orientation.signs 8 0x908140819184978184a0a0814081a071))).map Grid.toRows)
private def box17503_13_gram818_run8 : Option (Grid 11) := box17503_13_gram818_run8Rows.map Grid.ofRows
private theorem box17503_13_gram818_run8_eq : (box17503_13_gram818_run0.bind (run row17503Orientation.signs 8 0x908140819184978184a0a0814081a071)) = box17503_13_gram818_run8 := by decide +kernel

private theorem box17503_13_gram818_run : box17503_13_gram817_left.bind (run row17503Orientation.signs 16 0x908140819184978184a0a0814081a071904191a484a1a9817081408187318031) = box17503_13_gram818_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x908140819184978184a0a0814081a071904191a484a1a9817081408187318031 box17503_13_gram818_run0_eq (box17503_13_gram818_run8_eq)

private def box17503_13_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram818_run8 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram818_left : Option (Grid 11) := box17503_13_gram818_leftRows.map Grid.ofRows
private theorem box17503_13_gram818_left_eq : splitChild? row17503Orientation.signs box17503_13_gram818_run8 0 0 1 10 (163102426405524) false = box17503_13_gram818_left := by decide +kernel

private def box17503_13_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram818_run8 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram818_right : Option (Grid 11) := box17503_13_gram818_rightRows.map Grid.ofRows
private theorem box17503_13_gram818_right_eq : splitChild? row17503Orientation.signs box17503_13_gram818_run8 0 0 1 10 (163102426405524) true = box17503_13_gram818_right := by decide +kernel

private def box17503_13_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram818_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_13_gram819_run0 : Option (Grid 11) := box17503_13_gram819_run0Rows.map Grid.ofRows
private theorem box17503_13_gram819_run0_eq : (box17503_13_gram818_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_13_gram819_run0 := by decide +kernel

private theorem box17503_13_gram819_run : box17503_13_gram818_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_13_gram819_run0 :=
  box17503_13_gram819_run0_eq

private def box17503_13_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram819_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram819_left : Option (Grid 11) := box17503_13_gram819_leftRows.map Grid.ofRows
private theorem box17503_13_gram819_left_eq : splitChild? row17503Orientation.signs box17503_13_gram819_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram819_left := by decide +kernel

private def box17503_13_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram819_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram819_right : Option (Grid 11) := box17503_13_gram819_rightRows.map Grid.ofRows
private theorem box17503_13_gram819_right_eq : splitChild? row17503Orientation.signs box17503_13_gram819_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram819_right := by decide +kernel

private def box17503_13_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram819_left.bind (run row17503Orientation.signs 8 0x5092958290528291928192a082a021a095809076a285918490846052408184a082a0a98050a882a5a285))).map Grid.toRows)
private def box17503_13_gram820_run0 : Option (Grid 11) := box17503_13_gram820_run0Rows.map Grid.ofRows
private theorem box17503_13_gram820_run0_eq : (box17503_13_gram819_left.bind (run row17503Orientation.signs 8 0x5092958290528291928192a082a021a095809076a285918490846052408184a082a0a98050a882a5a285)) = box17503_13_gram820_run0 := by decide +kernel

private def box17503_13_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram820_run0.bind (run row17503Orientation.signs 8 0x5092958290528291928192a082a021a095809076a28591849084))).map Grid.toRows)
private def box17503_13_gram820_run8 : Option (Grid 11) := box17503_13_gram820_run8Rows.map Grid.ofRows
private theorem box17503_13_gram820_run8_eq : (box17503_13_gram820_run0.bind (run row17503Orientation.signs 8 0x5092958290528291928192a082a021a095809076a28591849084)) = box17503_13_gram820_run8 := by decide +kernel

private def box17503_13_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram820_run8.bind (run row17503Orientation.signs 5 0x50929582905282919281))).map Grid.toRows)
private def box17503_13_gram820_run16 : Option (Grid 11) := box17503_13_gram820_run16Rows.map Grid.ofRows
private theorem box17503_13_gram820_run16_eq : (box17503_13_gram820_run8.bind (run row17503Orientation.signs 5 0x50929582905282919281)) = box17503_13_gram820_run16 := by decide +kernel

private theorem box17503_13_gram820_run : box17503_13_gram819_left.bind (run row17503Orientation.signs 21 0x5092958290528291928192a082a021a095809076a285918490846052408184a082a0a98050a882a5a285) = box17503_13_gram820_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x5092958290528291928192a082a021a095809076a285918490846052408184a082a0a98050a882a5a285 box17503_13_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x5092958290528291928192a082a021a095809076a28591849084 box17503_13_gram820_run8_eq (box17503_13_gram820_run16_eq))

def box17503_13_gram820 : Tree 11 := .close 21 0x5092958290528291928192a082a021a095809076a285918490846052408184a082a0a98050a882a5a285
private theorem box17503_13_gram820_checked : box17503_13_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram819_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram820_run (by decide +kernel)

private def box17503_13_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram819_right.bind (run row17503Orientation.signs 8 0x50a25092958290529281923182a032a021a09580a31050a8a2859384918490844381a08184a082a0))).map Grid.toRows)
private def box17503_13_gram821_run0 : Option (Grid 11) := box17503_13_gram821_run0Rows.map Grid.ofRows
private theorem box17503_13_gram821_run0_eq : (box17503_13_gram819_right.bind (run row17503Orientation.signs 8 0x50a25092958290529281923182a032a021a09580a31050a8a2859384918490844381a08184a082a0)) = box17503_13_gram821_run0 := by decide +kernel

private def box17503_13_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram821_run0.bind (run row17503Orientation.signs 8 0x50a25092958290529281923182a032a021a09580a31050a8))).map Grid.toRows)
private def box17503_13_gram821_run8 : Option (Grid 11) := box17503_13_gram821_run8Rows.map Grid.ofRows
private theorem box17503_13_gram821_run8_eq : (box17503_13_gram821_run0.bind (run row17503Orientation.signs 8 0x50a25092958290529281923182a032a021a09580a31050a8)) = box17503_13_gram821_run8 := by decide +kernel

private def box17503_13_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram821_run8.bind (run row17503Orientation.signs 4 0x50a2509295829052))).map Grid.toRows)
private def box17503_13_gram821_run16 : Option (Grid 11) := box17503_13_gram821_run16Rows.map Grid.ofRows
private theorem box17503_13_gram821_run16_eq : (box17503_13_gram821_run8.bind (run row17503Orientation.signs 4 0x50a2509295829052)) = box17503_13_gram821_run16 := by decide +kernel

private theorem box17503_13_gram821_run : box17503_13_gram819_right.bind (run row17503Orientation.signs 20 0x50a25092958290529281923182a032a021a09580a31050a8a2859384918490844381a08184a082a0) = box17503_13_gram821_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x50a25092958290529281923182a032a021a09580a31050a8a2859384918490844381a08184a082a0 box17503_13_gram821_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x50a25092958290529281923182a032a021a09580a31050a8 box17503_13_gram821_run8_eq (box17503_13_gram821_run16_eq))

def box17503_13_gram821 : Tree 11 := .close 20 0x50a25092958290529281923182a032a021a09580a31050a8a2859384918490844381a08184a082a0
private theorem box17503_13_gram821_checked : box17503_13_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram819_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram821_run (by decide +kernel)

def box17503_13_gram819 : Tree 11 := .split 1 0xa081 8 10 (-113591201807177) box17503_13_gram820 box17503_13_gram821
private theorem box17503_13_gram819_checked : box17503_13_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram818_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram819_run box17503_13_gram819_left_eq box17503_13_gram819_right_eq box17503_13_gram820_checked box17503_13_gram821_checked

private def box17503_13_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram818_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a9809580a920a2859285908182a09076a2859184605284a082a09580a25050a8a041))).map Grid.toRows)
private def box17503_13_gram822_run0 : Option (Grid 11) := box17503_13_gram822_run0Rows.map Grid.ofRows
private theorem box17503_13_gram822_run0_eq : (box17503_13_gram818_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a9809580a920a2859285908182a09076a2859184605284a082a09580a25050a8a041)) = box17503_13_gram822_run0 := by decide +kernel

private def box17503_13_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram822_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a9809580a920a2859285908182a09076a285))).map Grid.toRows)
private def box17503_13_gram822_run8 : Option (Grid 11) := box17503_13_gram822_run8Rows.map Grid.ofRows
private theorem box17503_13_gram822_run8_eq : (box17503_13_gram822_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a9809580a920a2859285908182a09076a285)) = box17503_13_gram822_run8 := by decide +kernel

private def box17503_13_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram822_run8.bind (run row17503Orientation.signs 6 0x90a2a092905292a121a0a980))).map Grid.toRows)
private def box17503_13_gram822_run16 : Option (Grid 11) := box17503_13_gram822_run16Rows.map Grid.ofRows
private theorem box17503_13_gram822_run16_eq : (box17503_13_gram822_run8.bind (run row17503Orientation.signs 6 0x90a2a092905292a121a0a980)) = box17503_13_gram822_run16 := by decide +kernel

private theorem box17503_13_gram822_run : box17503_13_gram818_right.bind (run row17503Orientation.signs 22 0x90a2a092905292a121a0a9809580a920a2859285908182a09076a2859184605284a082a09580a25050a8a041) = box17503_13_gram822_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90a2a092905292a121a0a9809580a920a2859285908182a09076a2859184605284a082a09580a25050a8a041 box17503_13_gram822_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2a092905292a121a0a9809580a920a2859285908182a09076a285 box17503_13_gram822_run8_eq (box17503_13_gram822_run16_eq))

def box17503_13_gram822 : Tree 11 := .close 22 0x90a2a092905292a121a0a9809580a920a2859285908182a09076a2859184605284a082a09580a25050a8a041
private theorem box17503_13_gram822_checked : box17503_13_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram818_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram822_run (by decide +kernel)

def box17503_13_gram818 : Tree 11 := .split 16 0x908140819184978184a0a0814081a071904191a484a1a9817081408187318031 1 10 (163102426405524) box17503_13_gram819 box17503_13_gram822
private theorem box17503_13_gram818_checked : box17503_13_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram817_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram818_run box17503_13_gram818_left_eq box17503_13_gram818_right_eq box17503_13_gram819_checked box17503_13_gram822_checked

private def box17503_13_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram817_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031))).map Grid.toRows)
private def box17503_13_gram823_run0 : Option (Grid 11) := box17503_13_gram823_run0Rows.map Grid.ofRows
private theorem box17503_13_gram823_run0_eq : (box17503_13_gram817_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031)) = box17503_13_gram823_run0 := by decide +kernel

private theorem box17503_13_gram823_run : box17503_13_gram817_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031) = box17503_13_gram823_run0 :=
  box17503_13_gram823_run0_eq

private def box17503_13_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram823_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram823_left : Option (Grid 11) := box17503_13_gram823_leftRows.map Grid.ofRows
private theorem box17503_13_gram823_left_eq : splitChild? row17503Orientation.signs box17503_13_gram823_run0 0 0 1 10 (163102426405524) false = box17503_13_gram823_left := by decide +kernel

private def box17503_13_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram823_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram823_right : Option (Grid 11) := box17503_13_gram823_rightRows.map Grid.ofRows
private theorem box17503_13_gram823_right_eq : splitChild? row17503Orientation.signs box17503_13_gram823_run0 0 0 1 10 (163102426405524) true = box17503_13_gram823_right := by decide +kernel

private def box17503_13_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram823_left.bind (run row17503Orientation.signs 2 0x51a484a1))).map Grid.toRows)
private def box17503_13_gram824_run0 : Option (Grid 11) := box17503_13_gram824_run0Rows.map Grid.ofRows
private theorem box17503_13_gram824_run0_eq : (box17503_13_gram823_left.bind (run row17503Orientation.signs 2 0x51a484a1)) = box17503_13_gram824_run0 := by decide +kernel

private theorem box17503_13_gram824_run : box17503_13_gram823_left.bind (run row17503Orientation.signs 2 0x51a484a1) = box17503_13_gram824_run0 :=
  box17503_13_gram824_run0_eq

private def box17503_13_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram824_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram824_left : Option (Grid 11) := box17503_13_gram824_leftRows.map Grid.ofRows
private theorem box17503_13_gram824_left_eq : splitChild? row17503Orientation.signs box17503_13_gram824_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram824_left := by decide +kernel

private def box17503_13_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram824_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram824_right : Option (Grid 11) := box17503_13_gram824_rightRows.map Grid.ofRows
private theorem box17503_13_gram824_right_eq : splitChild? row17503Orientation.signs box17503_13_gram824_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram824_right := by decide +kernel

private def box17503_13_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram824_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_13_gram825_run0 : Option (Grid 11) := box17503_13_gram825_run0Rows.map Grid.ofRows
private theorem box17503_13_gram825_run0_eq : (box17503_13_gram824_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_13_gram825_run0 := by decide +kernel

private theorem box17503_13_gram825_run : box17503_13_gram824_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_13_gram825_run0 :=
  box17503_13_gram825_run0_eq

private def box17503_13_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram825_run0 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram825_left : Option (Grid 11) := box17503_13_gram825_leftRows.map Grid.ofRows
private theorem box17503_13_gram825_left_eq : splitChild? row17503Orientation.signs box17503_13_gram825_run0 0 0 1 8 (92036397290824) false = box17503_13_gram825_left := by decide +kernel

private def box17503_13_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram825_run0 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram825_right : Option (Grid 11) := box17503_13_gram825_rightRows.map Grid.ofRows
private theorem box17503_13_gram825_right_eq : splitChild? row17503Orientation.signs box17503_13_gram825_run0 0 0 1 8 (92036397290824) true = box17503_13_gram825_right := by decide +kernel

private def box17503_13_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram825_left.bind (run row17503Orientation.signs 8 0x50929582905282919281908182a095802180821021a9a2859184908492a1a25184a082a0a9802180215051a850a8a081908140818031))).map Grid.toRows)
private def box17503_13_gram826_run0 : Option (Grid 11) := box17503_13_gram826_run0Rows.map Grid.ofRows
private theorem box17503_13_gram826_run0_eq : (box17503_13_gram825_left.bind (run row17503Orientation.signs 8 0x50929582905282919281908182a095802180821021a9a2859184908492a1a25184a082a0a9802180215051a850a8a081908140818031)) = box17503_13_gram826_run0 := by decide +kernel

private def box17503_13_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram826_run0.bind (run row17503Orientation.signs 8 0x50929582905282919281908182a095802180821021a9a2859184908492a1a25184a082a0a980))).map Grid.toRows)
private def box17503_13_gram826_run8 : Option (Grid 11) := box17503_13_gram826_run8Rows.map Grid.ofRows
private theorem box17503_13_gram826_run8_eq : (box17503_13_gram826_run0.bind (run row17503Orientation.signs 8 0x50929582905282919281908182a095802180821021a9a2859184908492a1a25184a082a0a980)) = box17503_13_gram826_run8 := by decide +kernel

private def box17503_13_gram826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram826_run8.bind (run row17503Orientation.signs 8 0x50929582905282919281908182a095802180821021a9))).map Grid.toRows)
private def box17503_13_gram826_run16 : Option (Grid 11) := box17503_13_gram826_run16Rows.map Grid.ofRows
private theorem box17503_13_gram826_run16_eq : (box17503_13_gram826_run8.bind (run row17503Orientation.signs 8 0x50929582905282919281908182a095802180821021a9)) = box17503_13_gram826_run16 := by decide +kernel

private def box17503_13_gram826_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram826_run16.bind (run row17503Orientation.signs 3 0x509295829052))).map Grid.toRows)
private def box17503_13_gram826_run24 : Option (Grid 11) := box17503_13_gram826_run24Rows.map Grid.ofRows
private theorem box17503_13_gram826_run24_eq : (box17503_13_gram826_run16.bind (run row17503Orientation.signs 3 0x509295829052)) = box17503_13_gram826_run24 := by decide +kernel

private theorem box17503_13_gram826_run : box17503_13_gram825_left.bind (run row17503Orientation.signs 27 0x50929582905282919281908182a095802180821021a9a2859184908492a1a25184a082a0a9802180215051a850a8a081908140818031) = box17503_13_gram826_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x50929582905282919281908182a095802180821021a9a2859184908492a1a25184a082a0a9802180215051a850a8a081908140818031 box17503_13_gram826_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x50929582905282919281908182a095802180821021a9a2859184908492a1a25184a082a0a980 box17503_13_gram826_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x50929582905282919281908182a095802180821021a9 box17503_13_gram826_run16_eq (box17503_13_gram826_run24_eq)))

def box17503_13_gram826 : Tree 11 := .close 27 0x50929582905282919281908182a095802180821021a9a2859184908492a1a25184a082a0a9802180215051a850a8a081908140818031
private theorem box17503_13_gram826_checked : box17503_13_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram825_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram826_run (by decide +kernel)

private def box17503_13_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram825_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a02180a28582a0a9809580a250215091a851a850a8a08190818031))).map Grid.toRows)
private def box17503_13_gram827_run0 : Option (Grid 11) := box17503_13_gram827_run0Rows.map Grid.ofRows
private theorem box17503_13_gram827_run0_eq : (box17503_13_gram825_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a02180a28582a0a9809580a250215091a851a850a8a08190818031)) = box17503_13_gram827_run0 := by decide +kernel

private def box17503_13_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram827_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a02180a28582a0a9809580))).map Grid.toRows)
private def box17503_13_gram827_run8 : Option (Grid 11) := box17503_13_gram827_run8Rows.map Grid.ofRows
private theorem box17503_13_gram827_run8_eq : (box17503_13_gram827_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a02180a28582a0a9809580)) = box17503_13_gram827_run8 := by decide +kernel

private def box17503_13_gram827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram827_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_13_gram827_run16 : Option (Grid 11) := box17503_13_gram827_run16Rows.map Grid.ofRows
private theorem box17503_13_gram827_run16_eq : (box17503_13_gram827_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_13_gram827_run16 := by decide +kernel

private theorem box17503_13_gram827_run : box17503_13_gram825_right.bind (run row17503Orientation.signs 19 0x809490a2905292a1408184a02180a28582a0a9809580a250215091a851a850a8a08190818031) = box17503_13_gram827_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1408184a02180a28582a0a9809580a250215091a851a850a8a08190818031 box17503_13_gram827_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1408184a02180a28582a0a9809580 box17503_13_gram827_run8_eq (box17503_13_gram827_run16_eq))

def box17503_13_gram827 : Tree 11 := .close 19 0x809490a2905292a1408184a02180a28582a0a9809580a250215091a851a850a8a08190818031
private theorem box17503_13_gram827_checked : box17503_13_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram825_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram827_run (by decide +kernel)

def box17503_13_gram825 : Tree 11 := .split 2 0x82a5a285 1 8 (92036397290824) box17503_13_gram826 box17503_13_gram827
private theorem box17503_13_gram825_checked : box17503_13_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram824_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram825_run box17503_13_gram825_left_eq box17503_13_gram825_right_eq box17503_13_gram826_checked box17503_13_gram827_checked

private def box17503_13_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram824_right.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a92021a9a28592859184906292a184a082a021a0a9809580a285908182a0918460524081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_13_gram828_run0 : Option (Grid 11) := box17503_13_gram828_run0Rows.map Grid.ofRows
private theorem box17503_13_gram828_run0_eq : (box17503_13_gram824_right.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a92021a9a28592859184906292a184a082a021a0a9809580a285908182a0918460524081a25184a051a850a8a081)) = box17503_13_gram828_run0 := by decide +kernel

private def box17503_13_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram828_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a92021a9a28592859184906292a184a082a021a0a9809580a285908182a0))).map Grid.toRows)
private def box17503_13_gram828_run8 : Option (Grid 11) := box17503_13_gram828_run8Rows.map Grid.ofRows
private theorem box17503_13_gram828_run8_eq : (box17503_13_gram828_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a92021a9a28592859184906292a184a082a021a0a9809580a285908182a0)) = box17503_13_gram828_run8 := by decide +kernel

private def box17503_13_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram828_run8.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a92021a9a28592859184906292a1))).map Grid.toRows)
private def box17503_13_gram828_run16 : Option (Grid 11) := box17503_13_gram828_run16Rows.map Grid.ofRows
private theorem box17503_13_gram828_run16_eq : (box17503_13_gram828_run8.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a92021a9a28592859184906292a1)) = box17503_13_gram828_run16 := by decide +kernel

private def box17503_13_gram828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram828_run16.bind (run row17503Orientation.signs 4 0xa092905292a19081))).map Grid.toRows)
private def box17503_13_gram828_run24 : Option (Grid 11) := box17503_13_gram828_run24Rows.map Grid.ofRows
private theorem box17503_13_gram828_run24_eq : (box17503_13_gram828_run16.bind (run row17503Orientation.signs 4 0xa092905292a19081)) = box17503_13_gram828_run24 := by decide +kernel

private theorem box17503_13_gram828_run : box17503_13_gram824_right.bind (run row17503Orientation.signs 28 0xa092905292a1908121a0a92021a9a28592859184906292a184a082a021a0a9809580a285908182a0918460524081a25184a051a850a8a081) = box17503_13_gram828_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa092905292a1908121a0a92021a9a28592859184906292a184a082a021a0a9809580a285908182a0918460524081a25184a051a850a8a081 box17503_13_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa092905292a1908121a0a92021a9a28592859184906292a184a082a021a0a9809580a285908182a0 box17503_13_gram828_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a1908121a0a92021a9a28592859184906292a1 box17503_13_gram828_run16_eq (box17503_13_gram828_run24_eq)))

def box17503_13_gram828 : Tree 11 := .close 28 0xa092905292a1908121a0a92021a9a28592859184906292a184a082a021a0a9809580a285908182a0918460524081a25184a051a850a8a081
private theorem box17503_13_gram828_checked : box17503_13_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram824_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram828_run (by decide +kernel)

def box17503_13_gram824 : Tree 11 := .split 2 0x51a484a1 8 10 (-113591201807177) box17503_13_gram825 box17503_13_gram828
private theorem box17503_13_gram824_checked : box17503_13_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram823_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram824_run box17503_13_gram824_left_eq box17503_13_gram824_right_eq box17503_13_gram825_checked box17503_13_gram828_checked

private def box17503_13_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram823_right.bind (run row17503Orientation.signs 7 0x908191a4a9809081a081a041a031))).map Grid.toRows)
private def box17503_13_gram829_run0 : Option (Grid 11) := box17503_13_gram829_run0Rows.map Grid.ofRows
private theorem box17503_13_gram829_run0_eq : (box17503_13_gram823_right.bind (run row17503Orientation.signs 7 0x908191a4a9809081a081a041a031)) = box17503_13_gram829_run0 := by decide +kernel

private theorem box17503_13_gram829_run : box17503_13_gram823_right.bind (run row17503Orientation.signs 7 0x908191a4a9809081a081a041a031) = box17503_13_gram829_run0 :=
  box17503_13_gram829_run0_eq

private def box17503_13_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram829_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram829_left : Option (Grid 11) := box17503_13_gram829_leftRows.map Grid.ofRows
private theorem box17503_13_gram829_left_eq : splitChild? row17503Orientation.signs box17503_13_gram829_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram829_left := by decide +kernel

private def box17503_13_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram829_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram829_right : Option (Grid 11) := box17503_13_gram829_rightRows.map Grid.ofRows
private theorem box17503_13_gram829_right_eq : splitChild? row17503Orientation.signs box17503_13_gram829_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram829_right := by decide +kernel

private def box17503_13_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram829_left.bind (run row17503Orientation.signs 8 0x54a151a4605253a891a850a882a584a1a381))).map Grid.toRows)
private def box17503_13_gram830_run0 : Option (Grid 11) := box17503_13_gram830_run0Rows.map Grid.ofRows
private theorem box17503_13_gram830_run0_eq : (box17503_13_gram829_left.bind (run row17503Orientation.signs 8 0x54a151a4605253a891a850a882a584a1a381)) = box17503_13_gram830_run0 := by decide +kernel

private def box17503_13_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram830_run0.bind (run row17503Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box17503_13_gram830_run8 : Option (Grid 11) := box17503_13_gram830_run8Rows.map Grid.ofRows
private theorem box17503_13_gram830_run8_eq : (box17503_13_gram830_run0.bind (run row17503Orientation.signs 1 0x54a1)) = box17503_13_gram830_run8 := by decide +kernel

private theorem box17503_13_gram830_run : box17503_13_gram829_left.bind (run row17503Orientation.signs 9 0x54a151a4605253a891a850a882a584a1a381) = box17503_13_gram830_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x54a151a4605253a891a850a882a584a1a381 box17503_13_gram830_run0_eq (box17503_13_gram830_run8_eq)

private def box17503_13_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram830_run8 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram830_left : Option (Grid 11) := box17503_13_gram830_leftRows.map Grid.ofRows
private theorem box17503_13_gram830_left_eq : splitChild? row17503Orientation.signs box17503_13_gram830_run8 0 0 1 8 (92036397290824) false = box17503_13_gram830_left := by decide +kernel

private def box17503_13_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram830_run8 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram830_right : Option (Grid 11) := box17503_13_gram830_rightRows.map Grid.ofRows
private theorem box17503_13_gram830_right_eq : splitChild? row17503Orientation.signs box17503_13_gram830_run8 0 0 1 8 (92036397290824) true = box17503_13_gram830_right := by decide +kernel

private def box17503_13_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram830_left.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a142814081a251425184a082a0a98064802180a250215051a850a886a787a354a3a3814381a081908140818031))).map Grid.toRows)
private def box17503_13_gram831_run0 : Option (Grid 11) := box17503_13_gram831_run0Rows.map Grid.ofRows
private theorem box17503_13_gram831_run0_eq : (box17503_13_gram830_left.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a142814081a251425184a082a0a98064802180a250215051a850a886a787a354a3a3814381a081908140818031)) = box17503_13_gram831_run0 := by decide +kernel

private def box17503_13_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram831_run0.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a142814081a251425184a082a0a98064802180a250215051a850a886a7))).map Grid.toRows)
private def box17503_13_gram831_run8 : Option (Grid 11) := box17503_13_gram831_run8Rows.map Grid.ofRows
private theorem box17503_13_gram831_run8_eq : (box17503_13_gram831_run0.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a142814081a251425184a082a0a98064802180a250215051a850a886a7)) = box17503_13_gram831_run8 := by decide +kernel

private def box17503_13_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram831_run8.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a142814081a251425184a082a0))).map Grid.toRows)
private def box17503_13_gram831_run16 : Option (Grid 11) := box17503_13_gram831_run16Rows.map Grid.ofRows
private theorem box17503_13_gram831_run16_eq : (box17503_13_gram831_run8.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a142814081a251425184a082a0)) = box17503_13_gram831_run16 := by decide +kernel

private def box17503_13_gram831_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram831_run16.bind (run row17503Orientation.signs 4 0xa142218082404296))).map Grid.toRows)
private def box17503_13_gram831_run24 : Option (Grid 11) := box17503_13_gram831_run24Rows.map Grid.ofRows
private theorem box17503_13_gram831_run24_eq : (box17503_13_gram831_run16.bind (run row17503Orientation.signs 4 0xa142218082404296)) = box17503_13_gram831_run24 := by decide +kernel

private theorem box17503_13_gram831_run : box17503_13_gram830_left.bind (run row17503Orientation.signs 28 0xa142218082404296a28592a142814081a251425184a082a0a98064802180a250215051a850a886a787a354a3a3814381a081908140818031) = box17503_13_gram831_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa142218082404296a28592a142814081a251425184a082a0a98064802180a250215051a850a886a787a354a3a3814381a081908140818031 box17503_13_gram831_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa142218082404296a28592a142814081a251425184a082a0a98064802180a250215051a850a886a7 box17503_13_gram831_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa142218082404296a28592a142814081a251425184a082a0 box17503_13_gram831_run16_eq (box17503_13_gram831_run24_eq)))

def box17503_13_gram831 : Tree 11 := .close 28 0xa142218082404296a28592a142814081a251425184a082a0a98064802180a250215051a850a886a787a354a3a3814381a081908140818031
private theorem box17503_13_gram831_checked : box17503_13_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram830_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram831_run (by decide +kernel)

private def box17503_13_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram830_right.bind (run row17503Orientation.signs 8 0x5042429654a392a143814081a2514251a98064802180215053a891a851a850a886a791a451a487a184a1a981a381a08190818031))).map Grid.toRows)
private def box17503_13_gram832_run0 : Option (Grid 11) := box17503_13_gram832_run0Rows.map Grid.ofRows
private theorem box17503_13_gram832_run0_eq : (box17503_13_gram830_right.bind (run row17503Orientation.signs 8 0x5042429654a392a143814081a2514251a98064802180215053a891a851a850a886a791a451a487a184a1a981a381a08190818031)) = box17503_13_gram832_run0 := by decide +kernel

private def box17503_13_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram832_run0.bind (run row17503Orientation.signs 8 0x5042429654a392a143814081a2514251a98064802180215053a891a851a850a886a791a4))).map Grid.toRows)
private def box17503_13_gram832_run8 : Option (Grid 11) := box17503_13_gram832_run8Rows.map Grid.ofRows
private theorem box17503_13_gram832_run8_eq : (box17503_13_gram832_run0.bind (run row17503Orientation.signs 8 0x5042429654a392a143814081a2514251a98064802180215053a891a851a850a886a791a4)) = box17503_13_gram832_run8 := by decide +kernel

private def box17503_13_gram832_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram832_run8.bind (run row17503Orientation.signs 8 0x5042429654a392a143814081a2514251a9806480))).map Grid.toRows)
private def box17503_13_gram832_run16 : Option (Grid 11) := box17503_13_gram832_run16Rows.map Grid.ofRows
private theorem box17503_13_gram832_run16_eq : (box17503_13_gram832_run8.bind (run row17503Orientation.signs 8 0x5042429654a392a143814081a2514251a9806480)) = box17503_13_gram832_run16 := by decide +kernel

private def box17503_13_gram832_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram832_run16.bind (run row17503Orientation.signs 2 0x50424296))).map Grid.toRows)
private def box17503_13_gram832_run24 : Option (Grid 11) := box17503_13_gram832_run24Rows.map Grid.ofRows
private theorem box17503_13_gram832_run24_eq : (box17503_13_gram832_run16.bind (run row17503Orientation.signs 2 0x50424296)) = box17503_13_gram832_run24 := by decide +kernel

private theorem box17503_13_gram832_run : box17503_13_gram830_right.bind (run row17503Orientation.signs 26 0x5042429654a392a143814081a2514251a98064802180215053a891a851a850a886a791a451a487a184a1a981a381a08190818031) = box17503_13_gram832_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x5042429654a392a143814081a2514251a98064802180215053a891a851a850a886a791a451a487a184a1a981a381a08190818031 box17503_13_gram832_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x5042429654a392a143814081a2514251a98064802180215053a891a851a850a886a791a4 box17503_13_gram832_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x5042429654a392a143814081a2514251a9806480 box17503_13_gram832_run16_eq (box17503_13_gram832_run24_eq)))

def box17503_13_gram832 : Tree 11 := .close 26 0x5042429654a392a143814081a2514251a98064802180215053a891a851a850a886a791a451a487a184a1a981a381a08190818031
private theorem box17503_13_gram832_checked : box17503_13_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram830_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram832_run (by decide +kernel)

def box17503_13_gram830 : Tree 11 := .split 9 0x54a151a4605253a891a850a882a584a1a381 1 8 (92036397290824) box17503_13_gram831 box17503_13_gram832
private theorem box17503_13_gram830_checked : box17503_13_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram829_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram830_run box17503_13_gram830_left_eq box17503_13_gram830_right_eq box17503_13_gram831_checked box17503_13_gram832_checked

private def box17503_13_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram829_right.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a14081a920a28591a2905292a184a082a021a0a28582a0a28582a0958050a8a081))).map Grid.toRows)
private def box17503_13_gram833_run0 : Option (Grid 11) := box17503_13_gram833_run0Rows.map Grid.ofRows
private theorem box17503_13_gram833_run0_eq : (box17503_13_gram829_right.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a14081a920a28591a2905292a184a082a021a0a28582a0a28582a0958050a8a081)) = box17503_13_gram833_run0 := by decide +kernel

private def box17503_13_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram833_run0.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a14081a920a28591a2905292a184a082a0))).map Grid.toRows)
private def box17503_13_gram833_run8 : Option (Grid 11) := box17503_13_gram833_run8Rows.map Grid.ofRows
private theorem box17503_13_gram833_run8_eq : (box17503_13_gram833_run0.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a14081a920a28591a2905292a184a082a0)) = box17503_13_gram833_run8 := by decide +kernel

private def box17503_13_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram833_run8.bind (run row17503Orientation.signs 7 0xa921a94021a991a491a2905292a1))).map Grid.toRows)
private def box17503_13_gram833_run16 : Option (Grid 11) := box17503_13_gram833_run16Rows.map Grid.ofRows
private theorem box17503_13_gram833_run16_eq : (box17503_13_gram833_run8.bind (run row17503Orientation.signs 7 0xa921a94021a991a491a2905292a1)) = box17503_13_gram833_run16 := by decide +kernel

private theorem box17503_13_gram833_run : box17503_13_gram829_right.bind (run row17503Orientation.signs 23 0xa921a94021a991a491a2905292a14081a920a28591a2905292a184a082a021a0a28582a0a28582a0958050a8a081) = box17503_13_gram833_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa921a94021a991a491a2905292a14081a920a28591a2905292a184a082a021a0a28582a0a28582a0958050a8a081 box17503_13_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa921a94021a991a491a2905292a14081a920a28591a2905292a184a082a0 box17503_13_gram833_run8_eq (box17503_13_gram833_run16_eq))

def box17503_13_gram833 : Tree 11 := .close 23 0xa921a94021a991a491a2905292a14081a920a28591a2905292a184a082a021a0a28582a0a28582a0958050a8a081
private theorem box17503_13_gram833_checked : box17503_13_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram829_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram833_run (by decide +kernel)

def box17503_13_gram829 : Tree 11 := .split 7 0x908191a4a9809081a081a041a031 8 10 (-113591201807177) box17503_13_gram830 box17503_13_gram833
private theorem box17503_13_gram829_checked : box17503_13_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram823_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram829_run box17503_13_gram829_left_eq box17503_13_gram829_right_eq box17503_13_gram830_checked box17503_13_gram833_checked

def box17503_13_gram823 : Tree 11 := .split 7 0x904191a4a981408191a484a18031 1 10 (163102426405524) box17503_13_gram824 box17503_13_gram829
private theorem box17503_13_gram823_checked : box17503_13_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram817_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram823_run box17503_13_gram823_left_eq box17503_13_gram823_right_eq box17503_13_gram824_checked box17503_13_gram829_checked

def box17503_13_gram817 : Tree 11 := .split 0 0x0 1 8 (80014236450439) box17503_13_gram818 box17503_13_gram823
private theorem box17503_13_gram817_checked : box17503_13_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram801_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram817_run box17503_13_gram817_left_eq box17503_13_gram817_right_eq box17503_13_gram818_checked box17503_13_gram823_checked

def box17503_13_gram801 : Tree 11 := .split 0 0x0 8 10 (-125969007956764) box17503_13_gram802 box17503_13_gram817
theorem box17503_13_gram801_checked : box17503_13_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram800_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram801_run box17503_13_gram801_left_eq box17503_13_gram801_right_eq box17503_13_gram802_checked box17503_13_gram817_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
