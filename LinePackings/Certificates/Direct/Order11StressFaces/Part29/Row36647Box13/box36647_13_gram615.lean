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
private theorem box36647_13_gram615_run : box36647_13_gram557_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram557_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram557_right

private def box36647_13_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram557_right 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram615_left : Option (Grid 11) := box36647_13_gram615_leftRows.map Grid.ofRows
private theorem box36647_13_gram615_left_eq : splitChild? row36647Orientation.signs box36647_13_gram557_right 0 0 4 6 (-175480232555113) false = box36647_13_gram615_left := by decide +kernel

private def box36647_13_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram557_right 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram615_right : Option (Grid 11) := box36647_13_gram615_rightRows.map Grid.ofRows
private theorem box36647_13_gram615_right_eq : splitChild? row36647Orientation.signs box36647_13_gram557_right 0 0 4 6 (-175480232555113) true = box36647_13_gram615_right := by decide +kernel

private def box36647_13_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram615_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694))).map Grid.toRows)
private def box36647_13_gram616_run0 : Option (Grid 11) := box36647_13_gram616_run0Rows.map Grid.ofRows
private theorem box36647_13_gram616_run0_eq : (box36647_13_gram615_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694)) = box36647_13_gram616_run0 := by decide +kernel

private theorem box36647_13_gram616_run : box36647_13_gram615_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694) = box36647_13_gram616_run0 :=
  box36647_13_gram616_run0_eq

private def box36647_13_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram616_run0 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram616_left : Option (Grid 11) := box36647_13_gram616_leftRows.map Grid.ofRows
private theorem box36647_13_gram616_left_eq : splitChild? row36647Orientation.signs box36647_13_gram616_run0 0 0 4 5 (39324364909651) false = box36647_13_gram616_left := by decide +kernel

private def box36647_13_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram616_run0 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram616_right : Option (Grid 11) := box36647_13_gram616_rightRows.map Grid.ofRows
private theorem box36647_13_gram616_right_eq : splitChild? row36647Orientation.signs box36647_13_gram616_run0 0 0 4 5 (39324364909651) true = box36647_13_gram616_right := by decide +kernel

private def box36647_13_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram616_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_13_gram617_run0 : Option (Grid 11) := box36647_13_gram617_run0Rows.map Grid.ofRows
private theorem box36647_13_gram617_run0_eq : (box36647_13_gram616_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_13_gram617_run0 := by decide +kernel

private theorem box36647_13_gram617_run : box36647_13_gram616_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_13_gram617_run0 :=
  box36647_13_gram617_run0_eq

private def box36647_13_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram617_run0 0 0 5 6 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram617_left : Option (Grid 11) := box36647_13_gram617_leftRows.map Grid.ofRows
private theorem box36647_13_gram617_left_eq : splitChild? row36647Orientation.signs box36647_13_gram617_run0 0 0 5 6 (163102426405524) false = box36647_13_gram617_left := by decide +kernel

private def box36647_13_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram617_run0 0 0 5 6 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram617_right : Option (Grid 11) := box36647_13_gram617_rightRows.map Grid.ofRows
private theorem box36647_13_gram617_right_eq : splitChild? row36647Orientation.signs box36647_13_gram617_run0 0 0 5 6 (163102426405524) true = box36647_13_gram617_right := by decide +kernel

private def box36647_13_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram617_left.bind (run row36647Orientation.signs 3 0x85a682a6a265))).map Grid.toRows)
private def box36647_13_gram618_run0 : Option (Grid 11) := box36647_13_gram618_run0Rows.map Grid.ofRows
private theorem box36647_13_gram618_run0_eq : (box36647_13_gram617_left.bind (run row36647Orientation.signs 3 0x85a682a6a265)) = box36647_13_gram618_run0 := by decide +kernel

private theorem box36647_13_gram618_run : box36647_13_gram617_left.bind (run row36647Orientation.signs 3 0x85a682a6a265) = box36647_13_gram618_run0 :=
  box36647_13_gram618_run0_eq

private def box36647_13_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram618_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram618_left : Option (Grid 11) := box36647_13_gram618_leftRows.map Grid.ofRows
private theorem box36647_13_gram618_left_eq : splitChild? row36647Orientation.signs box36647_13_gram618_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram618_left := by decide +kernel

private def box36647_13_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram618_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram618_right : Option (Grid 11) := box36647_13_gram618_rightRows.map Grid.ofRows
private theorem box36647_13_gram618_right_eq : splitChild? row36647Orientation.signs box36647_13_gram618_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram618_right := by decide +kernel

private def box36647_13_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram618_left.bind (run row36647Orientation.signs 8 0x429692544296925421a94296925485a6a961915492a642a642658694619495646154))).map Grid.toRows)
private def box36647_13_gram619_run0 : Option (Grid 11) := box36647_13_gram619_run0Rows.map Grid.ofRows
private theorem box36647_13_gram619_run0_eq : (box36647_13_gram618_left.bind (run row36647Orientation.signs 8 0x429692544296925421a94296925485a6a961915492a642a642658694619495646154)) = box36647_13_gram619_run0 := by decide +kernel

private def box36647_13_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram619_run0.bind (run row36647Orientation.signs 8 0x429692544296925421a94296925485a6a961))).map Grid.toRows)
private def box36647_13_gram619_run8 : Option (Grid 11) := box36647_13_gram619_run8Rows.map Grid.ofRows
private theorem box36647_13_gram619_run8_eq : (box36647_13_gram619_run0.bind (run row36647Orientation.signs 8 0x429692544296925421a94296925485a6a961)) = box36647_13_gram619_run8 := by decide +kernel

private def box36647_13_gram619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram619_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_13_gram619_run16 : Option (Grid 11) := box36647_13_gram619_run16Rows.map Grid.ofRows
private theorem box36647_13_gram619_run16_eq : (box36647_13_gram619_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_13_gram619_run16 := by decide +kernel

private theorem box36647_13_gram619_run : box36647_13_gram618_left.bind (run row36647Orientation.signs 17 0x429692544296925421a94296925485a6a961915492a642a642658694619495646154) = box36647_13_gram619_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x429692544296925421a94296925485a6a961915492a642a642658694619495646154 box36647_13_gram619_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x429692544296925421a94296925485a6a961 box36647_13_gram619_run8_eq (box36647_13_gram619_run16_eq))

private def box36647_13_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram619_run16 0 0 4 5 (33135461834857) false).map Grid.toRows)
private def box36647_13_gram619_left : Option (Grid 11) := box36647_13_gram619_leftRows.map Grid.ofRows
private theorem box36647_13_gram619_left_eq : splitChild? row36647Orientation.signs box36647_13_gram619_run16 0 0 4 5 (33135461834857) false = box36647_13_gram619_left := by decide +kernel

private def box36647_13_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram619_run16 0 0 4 5 (33135461834857) true).map Grid.toRows)
private def box36647_13_gram619_right : Option (Grid 11) := box36647_13_gram619_rightRows.map Grid.ofRows
private theorem box36647_13_gram619_right_eq : splitChild? row36647Orientation.signs box36647_13_gram619_run16 0 0 4 5 (33135461834857) true = box36647_13_gram619_right := by decide +kernel

private def box36647_13_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram619_left.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a98154a961405185a981a961949854915450626052a96150616194956491546154))).map Grid.toRows)
private def box36647_13_gram620_run0 : Option (Grid 11) := box36647_13_gram620_run0Rows.map Grid.ofRows
private theorem box36647_13_gram620_run0_eq : (box36647_13_gram619_left.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a98154a961405185a981a961949854915450626052a96150616194956491546154)) = box36647_13_gram620_run0 := by decide +kernel

private def box36647_13_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram620_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a98154a961405185a981a9619498549154))).map Grid.toRows)
private def box36647_13_gram620_run8 : Option (Grid 11) := box36647_13_gram620_run8Rows.map Grid.ofRows
private theorem box36647_13_gram620_run8_eq : (box36647_13_gram620_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a98154a961405185a981a9619498549154)) = box36647_13_gram620_run8 := by decide +kernel

private def box36647_13_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram620_run8.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a9))).map Grid.toRows)
private def box36647_13_gram620_run16 : Option (Grid 11) := box36647_13_gram620_run16Rows.map Grid.ofRows
private theorem box36647_13_gram620_run16_eq : (box36647_13_gram620_run8.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a9)) = box36647_13_gram620_run16 := by decide +kernel

private def box36647_13_gram620_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram620_run16.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a9825082906260525042408185418041))).map Grid.toRows)
private def box36647_13_gram620_run24 : Option (Grid 11) := box36647_13_gram620_run24Rows.map Grid.ofRows
private theorem box36647_13_gram620_run24_eq : (box36647_13_gram620_run16.bind (run row36647Orientation.signs 8 0xa0989085a065a084508498548054a9825082906260525042408185418041)) = box36647_13_gram620_run24 := by decide +kernel

private def box36647_13_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram620_run24.bind (run row36647Orientation.signs 7 0xa0989085a065a084508498548054))).map Grid.toRows)
private def box36647_13_gram620_run32 : Option (Grid 11) := box36647_13_gram620_run32Rows.map Grid.ofRows
private theorem box36647_13_gram620_run32_eq : (box36647_13_gram620_run24.bind (run row36647Orientation.signs 7 0xa0989085a065a084508498548054)) = box36647_13_gram620_run32 := by decide +kernel

private theorem box36647_13_gram620_run : box36647_13_gram619_left.bind (run row36647Orientation.signs 39 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a98154a961405185a981a961949854915450626052a96150616194956491546154) = box36647_13_gram620_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a98154a961405185a981a961949854915450626052a96150616194956491546154 box36647_13_gram620_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a98154a961405185a981a9619498549154 box36647_13_gram620_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a9 box36647_13_gram620_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa0989085a065a084508498548054a9825082906260525042408185418041 box36647_13_gram620_run24_eq (box36647_13_gram620_run32_eq))))

def box36647_13_gram620 : Tree 11 := .close 39 0xa0989085a065a084508498548054a98250829062605250424081854180418120821082a9508498544081804185a98154a961405185a981a961949854915450626052a96150616194956491546154
private theorem box36647_13_gram620_checked : box36647_13_gram620.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram619_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram620_run (by decide +kernel)

private def box36647_13_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram619_right.bind (run row36647Orientation.signs 8 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a9429661949854925491542154a96150614051502185a981a9429661949564985492549154615421544251))).map Grid.toRows)
private def box36647_13_gram621_run0 : Option (Grid 11) := box36647_13_gram621_run0Rows.map Grid.ofRows
private theorem box36647_13_gram621_run0_eq : (box36647_13_gram619_right.bind (run row36647Orientation.signs 8 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a9429661949854925491542154a96150614051502185a981a9429661949564985492549154615421544251)) = box36647_13_gram621_run0 := by decide +kernel

private def box36647_13_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram621_run0.bind (run row36647Orientation.signs 8 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a9429661949854925491542154a96150614051502185a981a94296))).map Grid.toRows)
private def box36647_13_gram621_run8 : Option (Grid 11) := box36647_13_gram621_run8Rows.map Grid.ofRows
private theorem box36647_13_gram621_run8_eq : (box36647_13_gram621_run0.bind (run row36647Orientation.signs 8 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a9429661949854925491542154a96150614051502185a981a94296)) = box36647_13_gram621_run8 := by decide +kernel

private def box36647_13_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram621_run8.bind (run row36647Orientation.signs 8 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a942966194985492549154))).map Grid.toRows)
private def box36647_13_gram621_run16 : Option (Grid 11) := box36647_13_gram621_run16Rows.map Grid.ofRows
private theorem box36647_13_gram621_run16_eq : (box36647_13_gram621_run8.bind (run row36647Orientation.signs 8 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a942966194985492549154)) = box36647_13_gram621_run16 := by decide +kernel

private def box36647_13_gram621_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram621_run16.bind (run row36647Orientation.signs 8 0x541040855084508250424081405180415021821085a982a99854815421548054a9614051))).map Grid.toRows)
private def box36647_13_gram621_run24 : Option (Grid 11) := box36647_13_gram621_run24Rows.map Grid.ofRows
private theorem box36647_13_gram621_run24_eq : (box36647_13_gram621_run16.bind (run row36647Orientation.signs 8 0x541040855084508250424081405180415021821085a982a99854815421548054a9614051)) = box36647_13_gram621_run24 := by decide +kernel

private def box36647_13_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram621_run24.bind (run row36647Orientation.signs 8 0x5410408550845082504240814051804150218210))).map Grid.toRows)
private def box36647_13_gram621_run32 : Option (Grid 11) := box36647_13_gram621_run32Rows.map Grid.ofRows
private theorem box36647_13_gram621_run32_eq : (box36647_13_gram621_run24.bind (run row36647Orientation.signs 8 0x5410408550845082504240814051804150218210)) = box36647_13_gram621_run32 := by decide +kernel

private def box36647_13_gram621_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram621_run32.bind (run row36647Orientation.signs 2 0x54104085))).map Grid.toRows)
private def box36647_13_gram621_run40 : Option (Grid 11) := box36647_13_gram621_run40Rows.map Grid.ofRows
private theorem box36647_13_gram621_run40_eq : (box36647_13_gram621_run32.bind (run row36647Orientation.signs 2 0x54104085)) = box36647_13_gram621_run40 := by decide +kernel

private theorem box36647_13_gram621_run : box36647_13_gram619_right.bind (run row36647Orientation.signs 42 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a9429661949854925491542154a96150614051502185a981a9429661949564985492549154615421544251) = box36647_13_gram621_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a9429661949854925491542154a96150614051502185a981a9429661949564985492549154615421544251 box36647_13_gram621_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a9429661949854925491542154a96150614051502185a981a94296 box36647_13_gram621_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a942966194985492549154 box36647_13_gram621_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x541040855084508250424081405180415021821085a982a99854815421548054a9614051 box36647_13_gram621_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x5410408550845082504240814051804150218210 box36647_13_gram621_run32_eq (box36647_13_gram621_run40_eq)))))

def box36647_13_gram621 : Tree 11 := .close 42 0x541040855084508250424081405180415021821085a982a99854815421548054a96140518041502185a9429661949854925491542154a96150614051502185a981a9429661949564985492549154615421544251
private theorem box36647_13_gram621_checked : box36647_13_gram621.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram619_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram621_run (by decide +kernel)

def box36647_13_gram619 : Tree 11 := .split 17 0x429692544296925421a94296925485a6a961915492a642a642658694619495646154 4 5 (33135461834857) box36647_13_gram620 box36647_13_gram621
private theorem box36647_13_gram619_checked : box36647_13_gram619.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram618_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram619_run box36647_13_gram619_left_eq box36647_13_gram619_right_eq box36647_13_gram620_checked box36647_13_gram621_checked

private def box36647_13_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram618_right.bind (run row36647Orientation.signs 8 0xa961506161522154a062426521656194915421a642a5a46561949564))).map Grid.toRows)
private def box36647_13_gram622_run0 : Option (Grid 11) := box36647_13_gram622_run0Rows.map Grid.ofRows
private theorem box36647_13_gram622_run0_eq : (box36647_13_gram618_right.bind (run row36647Orientation.signs 8 0xa961506161522154a062426521656194915421a642a5a46561949564)) = box36647_13_gram622_run0 := by decide +kernel

private def box36647_13_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram622_run0.bind (run row36647Orientation.signs 6 0xa961506161522154a0624265))).map Grid.toRows)
private def box36647_13_gram622_run8 : Option (Grid 11) := box36647_13_gram622_run8Rows.map Grid.ofRows
private theorem box36647_13_gram622_run8_eq : (box36647_13_gram622_run0.bind (run row36647Orientation.signs 6 0xa961506161522154a0624265)) = box36647_13_gram622_run8 := by decide +kernel

private theorem box36647_13_gram622_run : box36647_13_gram618_right.bind (run row36647Orientation.signs 14 0xa961506161522154a062426521656194915421a642a5a46561949564) = box36647_13_gram622_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa961506161522154a062426521656194915421a642a5a46561949564 box36647_13_gram622_run0_eq (box36647_13_gram622_run8_eq)

private def box36647_13_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram622_run8 0 0 4 5 (33135461834857) false).map Grid.toRows)
private def box36647_13_gram622_left : Option (Grid 11) := box36647_13_gram622_leftRows.map Grid.ofRows
private theorem box36647_13_gram622_left_eq : splitChild? row36647Orientation.signs box36647_13_gram622_run8 0 0 4 5 (33135461834857) false = box36647_13_gram622_left := by decide +kernel

private def box36647_13_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram622_run8 0 0 4 5 (33135461834857) true).map Grid.toRows)
private def box36647_13_gram622_right : Option (Grid 11) := box36647_13_gram622_rightRows.map Grid.ofRows
private theorem box36647_13_gram622_right_eq : splitChild? row36647Orientation.signs box36647_13_gram622_run8 0 0 4 5 (33135461834857) true = box36647_13_gram622_right := by decide +kernel

private def box36647_13_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram622_left.bind (run row36647Orientation.signs 8 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a961506140518041502185a981a9a4654265a16521659564985491548154615442514051))).map Grid.toRows)
private def box36647_13_gram623_run0 : Option (Grid 11) := box36647_13_gram623_run0Rows.map Grid.ofRows
private theorem box36647_13_gram623_run0_eq : (box36647_13_gram622_left.bind (run row36647Orientation.signs 8 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a961506140518041502185a981a9a4654265a16521659564985491548154615442514051)) = box36647_13_gram623_run0 := by decide +kernel

private def box36647_13_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram623_run0.bind (run row36647Orientation.signs 8 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a961506140518041502185a981a9a4654265a165))).map Grid.toRows)
private def box36647_13_gram623_run8 : Option (Grid 11) := box36647_13_gram623_run8Rows.map Grid.ofRows
private theorem box36647_13_gram623_run8_eq : (box36647_13_gram623_run0.bind (run row36647Orientation.signs 8 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a961506140518041502185a981a9a4654265a165)) = box36647_13_gram623_run8 := by decide +kernel

private def box36647_13_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram623_run8.bind (run row36647Orientation.signs 8 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a9615061))).map Grid.toRows)
private def box36647_13_gram623_run16 : Option (Grid 11) := box36647_13_gram623_run16Rows.map Grid.ofRows
private theorem box36647_13_gram623_run16_eq : (box36647_13_gram623_run8.bind (run row36647Orientation.signs 8 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a9615061)) = box36647_13_gram623_run16 := by decide +kernel

private def box36647_13_gram623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram623_run16.bind (run row36647Orientation.signs 8 0x40a8408550844081a061804150218120821085a982a9))).map Grid.toRows)
private def box36647_13_gram623_run24 : Option (Grid 11) := box36647_13_gram623_run24Rows.map Grid.ofRows
private theorem box36647_13_gram623_run24_eq : (box36647_13_gram623_run16.bind (run row36647Orientation.signs 8 0x40a8408550844081a061804150218120821085a982a9)) = box36647_13_gram623_run24 := by decide +kernel

private def box36647_13_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram623_run24.bind (run row36647Orientation.signs 3 0x40a840855084))).map Grid.toRows)
private def box36647_13_gram623_run32 : Option (Grid 11) := box36647_13_gram623_run32Rows.map Grid.ofRows
private theorem box36647_13_gram623_run32_eq : (box36647_13_gram623_run24.bind (run row36647Orientation.signs 3 0x40a840855084)) = box36647_13_gram623_run32 := by decide +kernel

private theorem box36647_13_gram623_run : box36647_13_gram622_left.bind (run row36647Orientation.signs 35 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a961506140518041502185a981a9a4654265a16521659564985491548154615442514051) = box36647_13_gram623_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a961506140518041502185a981a9a4654265a16521659564985491548154615442514051 box36647_13_gram623_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a961506140518041502185a981a9a4654265a165 box36647_13_gram623_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a9615061 box36647_13_gram623_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8408550844081a061804150218120821085a982a9 box36647_13_gram623_run24_eq (box36647_13_gram623_run32_eq))))

def box36647_13_gram623 : Tree 11 := .close 35 0x40a8408550844081a061804150218120821085a982a99854925421548054a4526052a961506140518041502185a981a9a4654265a16521659564985491548154615442514051
private theorem box36647_13_gram623_checked : box36647_13_gram623.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram622_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram623_run (by decide +kernel)

private def box36647_13_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram622_right.bind (run row36647Orientation.signs 8 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054a96140518041a021502185a981a94265a1659564985491546154215442514051))).map Grid.toRows)
private def box36647_13_gram624_run0 : Option (Grid 11) := box36647_13_gram624_run0Rows.map Grid.ofRows
private theorem box36647_13_gram624_run0_eq : (box36647_13_gram622_right.bind (run row36647Orientation.signs 8 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054a96140518041a021502185a981a94265a1659564985491546154215442514051)) = box36647_13_gram624_run0 := by decide +kernel

private def box36647_13_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram624_run0.bind (run row36647Orientation.signs 8 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054a96140518041a021502185a981a94265))).map Grid.toRows)
private def box36647_13_gram624_run8 : Option (Grid 11) := box36647_13_gram624_run8Rows.map Grid.ofRows
private theorem box36647_13_gram624_run8_eq : (box36647_13_gram624_run0.bind (run row36647Orientation.signs 8 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054a96140518041a021502185a981a94265)) = box36647_13_gram624_run8 := by decide +kernel

private def box36647_13_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram624_run8.bind (run row36647Orientation.signs 8 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054))).map Grid.toRows)
private def box36647_13_gram624_run16 : Option (Grid 11) := box36647_13_gram624_run16Rows.map Grid.ofRows
private theorem box36647_13_gram624_run16_eq : (box36647_13_gram624_run8.bind (run row36647Orientation.signs 8 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054)) = box36647_13_gram624_run16 := by decide +kernel

private def box36647_13_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram624_run16.bind (run row36647Orientation.signs 8 0x542040a84296408550848054a4524081405150218120))).map Grid.toRows)
private def box36647_13_gram624_run24 : Option (Grid 11) := box36647_13_gram624_run24Rows.map Grid.ofRows
private theorem box36647_13_gram624_run24_eq : (box36647_13_gram624_run16.bind (run row36647Orientation.signs 8 0x542040a84296408550848054a4524081405150218120)) = box36647_13_gram624_run24 := by decide +kernel

private def box36647_13_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram624_run24.bind (run row36647Orientation.signs 3 0x542040a84296))).map Grid.toRows)
private def box36647_13_gram624_run32 : Option (Grid 11) := box36647_13_gram624_run32Rows.map Grid.ofRows
private theorem box36647_13_gram624_run32_eq : (box36647_13_gram624_run24.bind (run row36647Orientation.signs 3 0x542040a84296)) = box36647_13_gram624_run32 := by decide +kernel

private theorem box36647_13_gram624_run : box36647_13_gram622_right.bind (run row36647Orientation.signs 35 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054a96140518041a021502185a981a94265a1659564985491546154215442514051) = box36647_13_gram624_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054a96140518041a021502185a981a94265a1659564985491546154215442514051 box36647_13_gram624_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054a96140518041a021502185a981a94265 box36647_13_gram624_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054 box36647_13_gram624_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x542040a84296408550848054a4524081405150218120 box36647_13_gram624_run24_eq (box36647_13_gram624_run32_eq))))

def box36647_13_gram624 : Tree 11 := .close 35 0x542040a84296408550848054a4524081405150218120821085a982a998549254815421548054a96140518041a021502185a981a94265a1659564985491546154215442514051
private theorem box36647_13_gram624_checked : box36647_13_gram624.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram622_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram624_run (by decide +kernel)

def box36647_13_gram622 : Tree 11 := .split 14 0xa961506161522154a062426521656194915421a642a5a46561949564 4 5 (33135461834857) box36647_13_gram623 box36647_13_gram624
private theorem box36647_13_gram622_checked : box36647_13_gram622.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram618_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram622_run box36647_13_gram622_left_eq box36647_13_gram622_right_eq box36647_13_gram623_checked box36647_13_gram624_checked

def box36647_13_gram618 : Tree 11 := .split 3 0x85a682a6a265 4 6 (-187858038704700) box36647_13_gram619 box36647_13_gram622
private theorem box36647_13_gram618_checked : box36647_13_gram618.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram617_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram618_run box36647_13_gram618_left_eq box36647_13_gram618_right_eq box36647_13_gram619_checked box36647_13_gram622_checked

private def box36647_13_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram617_right.bind (run row36647Orientation.signs 8 0x429692a14251927676a59154a75282a621a5a765a2659564))).map Grid.toRows)
private def box36647_13_gram625_run0 : Option (Grid 11) := box36647_13_gram625_run0Rows.map Grid.ofRows
private theorem box36647_13_gram625_run0_eq : (box36647_13_gram617_right.bind (run row36647Orientation.signs 8 0x429692a14251927676a59154a75282a621a5a765a2659564)) = box36647_13_gram625_run0 := by decide +kernel

private def box36647_13_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram625_run0.bind (run row36647Orientation.signs 4 0x429692a142519276))).map Grid.toRows)
private def box36647_13_gram625_run8 : Option (Grid 11) := box36647_13_gram625_run8Rows.map Grid.ofRows
private theorem box36647_13_gram625_run8_eq : (box36647_13_gram625_run0.bind (run row36647Orientation.signs 4 0x429692a142519276)) = box36647_13_gram625_run8 := by decide +kernel

private theorem box36647_13_gram625_run : box36647_13_gram617_right.bind (run row36647Orientation.signs 12 0x429692a14251927676a59154a75282a621a5a765a2659564) = box36647_13_gram625_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x429692a14251927676a59154a75282a621a5a765a2659564 box36647_13_gram625_run0_eq (box36647_13_gram625_run8_eq)

private def box36647_13_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram625_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram625_left : Option (Grid 11) := box36647_13_gram625_leftRows.map Grid.ofRows
private theorem box36647_13_gram625_left_eq : splitChild? row36647Orientation.signs box36647_13_gram625_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram625_left := by decide +kernel

private def box36647_13_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram625_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram625_right : Option (Grid 11) := box36647_13_gram625_rightRows.map Grid.ofRows
private theorem box36647_13_gram625_right_eq : splitChild? row36647Orientation.signs box36647_13_gram625_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram625_right := by decide +kernel

private def box36647_13_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram625_left.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654925491547154437250626052a961506174964296a46574654265956492546154))).map Grid.toRows)
private def box36647_13_gram626_run0 : Option (Grid 11) := box36647_13_gram626_run0Rows.map Grid.ofRows
private theorem box36647_13_gram626_run0_eq : (box36647_13_gram625_left.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654925491547154437250626052a961506174964296a46574654265956492546154)) = box36647_13_gram626_run0 := by decide +kernel

private def box36647_13_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram626_run0.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654925491547154437250626052a9615061))).map Grid.toRows)
private def box36647_13_gram626_run8 : Option (Grid 11) := box36647_13_gram626_run8Rows.map Grid.ofRows
private theorem box36647_13_gram626_run8_eq : (box36647_13_gram626_run0.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654925491547154437250626052a9615061)) = box36647_13_gram626_run8 := by decide +kernel

private def box36647_13_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram626_run8.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654))).map Grid.toRows)
private def box36647_13_gram626_run16 : Option (Grid 11) := box36647_13_gram626_run16Rows.map Grid.ofRows
private theorem box36647_13_gram626_run16_eq : (box36647_13_gram626_run8.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654)) = box36647_13_gram626_run16 := by decide +kernel

private def box36647_13_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram626_run16.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061))).map Grid.toRows)
private def box36647_13_gram626_run24 : Option (Grid 11) := box36647_13_gram626_run24Rows.map Grid.ofRows
private theorem box36647_13_gram626_run24_eq : (box36647_13_gram626_run16.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061)) = box36647_13_gram626_run24 := by decide +kernel

private def box36647_13_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram626_run24.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495))).map Grid.toRows)
private def box36647_13_gram626_run32 : Option (Grid 11) := box36647_13_gram626_run32Rows.map Grid.ofRows
private theorem box36647_13_gram626_run32_eq : (box36647_13_gram626_run24.bind (run row36647Orientation.signs 8 0xa120a210a17571542154a083a342a761804181a943a874964296a495)) = box36647_13_gram626_run32 := by decide +kernel

private def box36647_13_gram626_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram626_run32.bind (run row36647Orientation.signs 6 0xa120a210a17571542154a083))).map Grid.toRows)
private def box36647_13_gram626_run40 : Option (Grid 11) := box36647_13_gram626_run40Rows.map Grid.ofRows
private theorem box36647_13_gram626_run40_eq : (box36647_13_gram626_run32.bind (run row36647Orientation.signs 6 0xa120a210a17571542154a083)) = box36647_13_gram626_run40 := by decide +kernel

private theorem box36647_13_gram626_run : box36647_13_gram625_left.bind (run row36647Orientation.signs 46 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654925491547154437250626052a961506174964296a46574654265956492546154) = box36647_13_gram626_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654925491547154437250626052a961506174964296a46574654265956492546154 box36647_13_gram626_run0_eq (run_from_eq row36647Orientation.signs 8 30 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654925491547154437250626052a9615061 box36647_13_gram626_run8_eq (run_from_eq row36647Orientation.signs 8 22 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654 box36647_13_gram626_run16_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061 box36647_13_gram626_run24_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a210a17571542154a083a342a761804181a943a874964296a495 box36647_13_gram626_run32_eq (box36647_13_gram626_run40_eq)))))

def box36647_13_gram626 : Tree 11 := .close 46 0xa120a210a17571542154a083a342a761804181a943a874964296a495769498549254a0626052a342a9615061405185a921a985a67496429661947654925491547154437250626052a961506174964296a46574654265956492546154
private theorem box36647_13_gram626_checked : box36647_13_gram626.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram625_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram626_run (by decide +kernel)

private def box36647_13_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram625_right.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a921a9429698549254a961425121a6429661949254915485a64296956492546154))).map Grid.toRows)
private def box36647_13_gram627_run0 : Option (Grid 11) := box36647_13_gram627_run0Rows.map Grid.ofRows
private theorem box36647_13_gram627_run0_eq : (box36647_13_gram625_right.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a921a9429698549254a961425121a6429661949254915485a64296956492546154)) = box36647_13_gram627_run0 := by decide +kernel

private def box36647_13_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram627_run0.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a921a9429698549254a961425121a64296))).map Grid.toRows)
private def box36647_13_gram627_run8 : Option (Grid 11) := box36647_13_gram627_run8Rows.map Grid.ofRows
private theorem box36647_13_gram627_run8_eq : (box36647_13_gram627_run0.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a921a9429698549254a961425121a64296)) = box36647_13_gram627_run8 := by decide +kernel

private def box36647_13_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram627_run8.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a9))).map Grid.toRows)
private def box36647_13_gram627_run16 : Option (Grid 11) := box36647_13_gram627_run16Rows.map Grid.ofRows
private theorem box36647_13_gram627_run16_eq : (box36647_13_gram627_run8.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a9)) = box36647_13_gram627_run16 := by decide +kernel

private def box36647_13_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram627_run16.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a9614051))).map Grid.toRows)
private def box36647_13_gram627_run24 : Option (Grid 11) := box36647_13_gram627_run24Rows.map Grid.ofRows
private theorem box36647_13_gram627_run24_eq : (box36647_13_gram627_run16.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a9614051)) = box36647_13_gram627_run24 := by decide +kernel

private def box36647_13_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram627_run24.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a9614051))).map Grid.toRows)
private def box36647_13_gram627_run32 : Option (Grid 11) := box36647_13_gram627_run32Rows.map Grid.ofRows
private theorem box36647_13_gram627_run32_eq : (box36647_13_gram627_run24.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a9614051)) = box36647_13_gram627_run32 := by decide +kernel

private def box36647_13_gram627_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram627_run32.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a96180418120))).map Grid.toRows)
private def box36647_13_gram627_run40 : Option (Grid 11) := box36647_13_gram627_run40Rows.map Grid.ofRows
private theorem box36647_13_gram627_run40_eq : (box36647_13_gram627_run32.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120821082a9508498544081a96180418120)) = box36647_13_gram627_run40 := by decide +kernel

private def box36647_13_gram627_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram627_run40.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120))).map Grid.toRows)
private def box36647_13_gram627_run48 : Option (Grid 11) := box36647_13_gram627_run48Rows.map Grid.ofRows
private theorem box36647_13_gram627_run48_eq : (box36647_13_gram627_run40.bind (run row36647Orientation.signs 8 0xa083a372a05250424081a321328081203120)) = box36647_13_gram627_run48 := by decide +kernel

private def box36647_13_gram627_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram627_run48.bind (run row36647Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36647_13_gram627_run56 : Option (Grid 11) := box36647_13_gram627_run56Rows.map Grid.ofRows
private theorem box36647_13_gram627_run56_eq : (box36647_13_gram627_run48.bind (run row36647Orientation.signs 1 0xa083)) = box36647_13_gram627_run56 := by decide +kernel

private theorem box36647_13_gram627_run : box36647_13_gram625_right.bind (run row36647Orientation.signs 57 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a921a9429698549254a961425121a6429661949254915485a64296956492546154) = box36647_13_gram627_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a921a9429698549254a961425121a6429661949254915485a64296956492546154 box36647_13_gram627_run0_eq (run_from_eq row36647Orientation.signs 8 41 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a921a9429698549254a961425121a64296 box36647_13_gram627_run8_eq (run_from_eq row36647Orientation.signs 8 33 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a9 box36647_13_gram627_run16_eq (run_from_eq row36647Orientation.signs 8 25 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a9614051 box36647_13_gram627_run24_eq (run_from_eq row36647Orientation.signs 8 17 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a9614051 box36647_13_gram627_run32_eq (run_from_eq row36647Orientation.signs 8 9 0xa083a372a05250424081a321328081203120821082a9508498544081a96180418120 box36647_13_gram627_run40_eq (run_from_eq row36647Orientation.signs 8 1 0xa083a372a05250424081a321328081203120 box36647_13_gram627_run48_eq (box36647_13_gram627_run56_eq)))))))

def box36647_13_gram627 : Tree 11 := .close 57 0xa083a372a05250424081a321328081203120821082a9508498544081a9618041812085a982a981a9985480546152a961405180415021823085a921546152a961405150214296985492542154615285a981a921a9429698549254a961425121a6429661949254915485a64296956492546154
private theorem box36647_13_gram627_checked : box36647_13_gram627.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram625_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram627_run (by decide +kernel)

def box36647_13_gram625 : Tree 11 := .split 12 0x429692a14251927676a59154a75282a621a5a765a2659564 4 6 (-187858038704700) box36647_13_gram626 box36647_13_gram627
private theorem box36647_13_gram625_checked : box36647_13_gram625.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram617_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram625_run box36647_13_gram625_left_eq box36647_13_gram625_right_eq box36647_13_gram626_checked box36647_13_gram627_checked

def box36647_13_gram617 : Tree 11 := .split 2 0x91549564 5 6 (163102426405524) box36647_13_gram618 box36647_13_gram625
private theorem box36647_13_gram617_checked : box36647_13_gram617.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram616_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram617_run box36647_13_gram617_left_eq box36647_13_gram617_right_eq box36647_13_gram618_checked box36647_13_gram625_checked

private def box36647_13_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram616_right.bind (run row36647Orientation.signs 4 0x6194915495644051))).map Grid.toRows)
private def box36647_13_gram628_run0 : Option (Grid 11) := box36647_13_gram628_run0Rows.map Grid.ofRows
private theorem box36647_13_gram628_run0_eq : (box36647_13_gram616_right.bind (run row36647Orientation.signs 4 0x6194915495644051)) = box36647_13_gram628_run0 := by decide +kernel

private theorem box36647_13_gram628_run : box36647_13_gram616_right.bind (run row36647Orientation.signs 4 0x6194915495644051) = box36647_13_gram628_run0 :=
  box36647_13_gram628_run0_eq

private def box36647_13_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram628_run0 0 0 5 6 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram628_left : Option (Grid 11) := box36647_13_gram628_leftRows.map Grid.ofRows
private theorem box36647_13_gram628_left_eq : splitChild? row36647Orientation.signs box36647_13_gram628_run0 0 0 5 6 (163102426405524) false = box36647_13_gram628_left := by decide +kernel

private def box36647_13_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram628_run0 0 0 5 6 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram628_right : Option (Grid 11) := box36647_13_gram628_rightRows.map Grid.ofRows
private theorem box36647_13_gram628_right_eq : splitChild? row36647Orientation.signs box36647_13_gram628_run0 0 0 5 6 (163102426405524) true = box36647_13_gram628_right := by decide +kernel

private def box36647_13_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram628_left.bind (run row36647Orientation.signs 8 0x615285a62154904121a942969254a961429692546152a052425121a9429692a1a961a2656154))).map Grid.toRows)
private def box36647_13_gram629_run0 : Option (Grid 11) := box36647_13_gram629_run0Rows.map Grid.ofRows
private theorem box36647_13_gram629_run0_eq : (box36647_13_gram628_left.bind (run row36647Orientation.signs 8 0x615285a62154904121a942969254a961429692546152a052425121a9429692a1a961a2656154)) = box36647_13_gram629_run0 := by decide +kernel

private def box36647_13_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram629_run0.bind (run row36647Orientation.signs 8 0x615285a62154904121a942969254a961429692546152))).map Grid.toRows)
private def box36647_13_gram629_run8 : Option (Grid 11) := box36647_13_gram629_run8Rows.map Grid.ofRows
private theorem box36647_13_gram629_run8_eq : (box36647_13_gram629_run0.bind (run row36647Orientation.signs 8 0x615285a62154904121a942969254a961429692546152)) = box36647_13_gram629_run8 := by decide +kernel

private def box36647_13_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram629_run8.bind (run row36647Orientation.signs 3 0x615285a62154))).map Grid.toRows)
private def box36647_13_gram629_run16 : Option (Grid 11) := box36647_13_gram629_run16Rows.map Grid.ofRows
private theorem box36647_13_gram629_run16_eq : (box36647_13_gram629_run8.bind (run row36647Orientation.signs 3 0x615285a62154)) = box36647_13_gram629_run16 := by decide +kernel

private theorem box36647_13_gram629_run : box36647_13_gram628_left.bind (run row36647Orientation.signs 19 0x615285a62154904121a942969254a961429692546152a052425121a9429692a1a961a2656154) = box36647_13_gram629_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x615285a62154904121a942969254a961429692546152a052425121a9429692a1a961a2656154 box36647_13_gram629_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x615285a62154904121a942969254a961429692546152 box36647_13_gram629_run8_eq (box36647_13_gram629_run16_eq))

private def box36647_13_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram629_run16 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram629_left : Option (Grid 11) := box36647_13_gram629_leftRows.map Grid.ofRows
private theorem box36647_13_gram629_left_eq : splitChild? row36647Orientation.signs box36647_13_gram629_run16 0 0 4 6 (-187858038704700) false = box36647_13_gram629_left := by decide +kernel

private def box36647_13_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram629_run16 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram629_right : Option (Grid 11) := box36647_13_gram629_rightRows.map Grid.ofRows
private theorem box36647_13_gram629_right_eq : splitChild? row36647Orientation.signs box36647_13_gram629_run16 0 0 4 6 (-187858038704700) true = box36647_13_gram629_right := by decide +kernel

private def box36647_13_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram629_left.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062605285a981a9a49674964296a4657465986495648654925450626052a9615061))).map Grid.toRows)
private def box36647_13_gram630_run0 : Option (Grid 11) := box36647_13_gram630_run0Rows.map Grid.ofRows
private theorem box36647_13_gram630_run0_eq : (box36647_13_gram629_left.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062605285a981a9a49674964296a4657465986495648654925450626052a9615061)) = box36647_13_gram630_run0 := by decide +kernel

private def box36647_13_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram630_run0.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062605285a981a9a49674964296a4657465))).map Grid.toRows)
private def box36647_13_gram630_run8 : Option (Grid 11) := box36647_13_gram630_run8Rows.map Grid.ofRows
private theorem box36647_13_gram630_run8_eq : (box36647_13_gram630_run0.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062605285a981a9a49674964296a4657465)) = box36647_13_gram630_run8 := by decide +kernel

private def box36647_13_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram630_run8.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062))).map Grid.toRows)
private def box36647_13_gram630_run16 : Option (Grid 11) := box36647_13_gram630_run16Rows.map Grid.ofRows
private theorem box36647_13_gram630_run16_eq : (box36647_13_gram630_run8.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062)) = box36647_13_gram630_run16 := by decide +kernel

private def box36647_13_gram630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram630_run16.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a97496429692767694))).map Grid.toRows)
private def box36647_13_gram630_run24 : Option (Grid 11) := box36647_13_gram630_run24Rows.map Grid.ofRows
private theorem box36647_13_gram630_run24_eq : (box36647_13_gram630_run16.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a97496429692767694)) = box36647_13_gram630_run24 := by decide +kernel

private def box36647_13_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram630_run24.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a342))).map Grid.toRows)
private def box36647_13_gram630_run32 : Option (Grid 11) := box36647_13_gram630_run32Rows.map Grid.ofRows
private theorem box36647_13_gram630_run32_eq : (box36647_13_gram630_run24.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a342)) = box36647_13_gram630_run32 := by decide +kernel

private def box36647_13_gram630_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram630_run32.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a84296))).map Grid.toRows)
private def box36647_13_gram630_run40 : Option (Grid 11) := box36647_13_gram630_run40Rows.map Grid.ofRows
private theorem box36647_13_gram630_run40_eq : (box36647_13_gram630_run32.bind (run row36647Orientation.signs 8 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a84296)) = box36647_13_gram630_run40 := by decide +kernel

private def box36647_13_gram630_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram630_run40.bind (run row36647Orientation.signs 6 0xa52121a0a120a2102154a083))).map Grid.toRows)
private def box36647_13_gram630_run48 : Option (Grid 11) := box36647_13_gram630_run48Rows.map Grid.ofRows
private theorem box36647_13_gram630_run48_eq : (box36647_13_gram630_run40.bind (run row36647Orientation.signs 6 0xa52121a0a120a2102154a083)) = box36647_13_gram630_run48 := by decide +kernel

private theorem box36647_13_gram630_run : box36647_13_gram629_left.bind (run row36647Orientation.signs 54 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062605285a981a9a49674964296a4657465986495648654925450626052a9615061) = box36647_13_gram630_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062605285a981a9a49674964296a4657465986495648654925450626052a9615061 box36647_13_gram630_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062605285a981a9a49674964296a4657465 box36647_13_gram630_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062 box36647_13_gram630_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a97496429692767694 box36647_13_gram630_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a342 box36647_13_gram630_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a84296 box36647_13_gram630_run40_eq (box36647_13_gram630_run48_eq))))))

def box36647_13_gram630 : Tree 11 := .close 54 0xa52121a0a120a2102154a083a092a34290a1a9618041a02143a8429692767694925481542154a0836152a34240518041327085a9749642969276769498549254915481542154437270625062605285a981a9a49674964296a4657465986495648654925450626052a9615061
private theorem box36647_13_gram630_checked : box36647_13_gram630.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram629_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram630_run (by decide +kernel)

private def box36647_13_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram629_right.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a942969854925421546152a96185a981a9429661949854925491542154a961a465426561949564))).map Grid.toRows)
private def box36647_13_gram631_run0 : Option (Grid 11) := box36647_13_gram631_run0Rows.map Grid.ofRows
private theorem box36647_13_gram631_run0_eq : (box36647_13_gram629_right.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a942969854925421546152a96185a981a9429661949854925491542154a961a465426561949564)) = box36647_13_gram631_run0 := by decide +kernel

private def box36647_13_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram631_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a942969854925421546152a96185a981a9429661949854))).map Grid.toRows)
private def box36647_13_gram631_run8 : Option (Grid 11) := box36647_13_gram631_run8Rows.map Grid.ofRows
private theorem box36647_13_gram631_run8_eq : (box36647_13_gram631_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a942969854925421546152a96185a981a9429661949854)) = box36647_13_gram631_run8 := by decide +kernel

private def box36647_13_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram631_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a9429698549254))).map Grid.toRows)
private def box36647_13_gram631_run16 : Option (Grid 11) := box36647_13_gram631_run16Rows.map Grid.ofRows
private theorem box36647_13_gram631_run16_eq : (box36647_13_gram631_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a9429698549254)) = box36647_13_gram631_run16 := by decide +kernel

private def box36647_13_gram631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram631_run16.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152))).map Grid.toRows)
private def box36647_13_gram631_run24 : Option (Grid 11) := box36647_13_gram631_run24Rows.map Grid.ofRows
private theorem box36647_13_gram631_run24_eq : (box36647_13_gram631_run16.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152)) = box36647_13_gram631_run24 := by decide +kernel

private def box36647_13_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram631_run24.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a961))).map Grid.toRows)
private def box36647_13_gram631_run32 : Option (Grid 11) := box36647_13_gram631_run32Rows.map Grid.ofRows
private theorem box36647_13_gram631_run32_eq : (box36647_13_gram631_run24.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a961)) = box36647_13_gram631_run32 := by decide +kernel

private def box36647_13_gram631_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram631_run32.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021))).map Grid.toRows)
private def box36647_13_gram631_run40 : Option (Grid 11) := box36647_13_gram631_run40Rows.map Grid.ofRows
private theorem box36647_13_gram631_run40_eq : (box36647_13_gram631_run32.bind (run row36647Orientation.signs 8 0x5042504140a8a0655084605250424081a0615061405180415021)) = box36647_13_gram631_run40 := by decide +kernel

private def box36647_13_gram631_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram631_run40.bind (run row36647Orientation.signs 5 0x5042504140a8a0655084))).map Grid.toRows)
private def box36647_13_gram631_run48 : Option (Grid 11) := box36647_13_gram631_run48Rows.map Grid.ofRows
private theorem box36647_13_gram631_run48_eq : (box36647_13_gram631_run40.bind (run row36647Orientation.signs 5 0x5042504140a8a0655084)) = box36647_13_gram631_run48 := by decide +kernel

private theorem box36647_13_gram631_run : box36647_13_gram629_right.bind (run row36647Orientation.signs 53 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a942969854925421546152a96185a981a9429661949854925491542154a961a465426561949564) = box36647_13_gram631_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a942969854925421546152a96185a981a9429661949854925491542154a961a465426561949564 box36647_13_gram631_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a942969854925421546152a96185a981a9429661949854 box36647_13_gram631_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a9429698549254 box36647_13_gram631_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152 box36647_13_gram631_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a961 box36647_13_gram631_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x5042504140a8a0655084605250424081a0615061405180415021 box36647_13_gram631_run40_eq (box36647_13_gram631_run48_eq))))))

def box36647_13_gram631 : Tree 11 := .close 53 0x5042504140a8a0655084605250424081a0615061405180415021812085a982a94296985492542154a9618041821085a942969854925481546152a96140518041502185a942969854925421546152a96185a981a9429661949854925491542154a961a465426561949564
private theorem box36647_13_gram631_checked : box36647_13_gram631.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram629_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram631_run (by decide +kernel)

def box36647_13_gram629 : Tree 11 := .split 19 0x615285a62154904121a942969254a961429692546152a052425121a9429692a1a961a2656154 4 6 (-187858038704700) box36647_13_gram630 box36647_13_gram631
private theorem box36647_13_gram629_checked : box36647_13_gram629.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram628_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram629_run box36647_13_gram629_left_eq box36647_13_gram629_right_eq box36647_13_gram630_checked box36647_13_gram631_checked

private def box36647_13_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram628_right.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296927686a576a561949154a752a05292a1a96185a6a4657465a265956486546154))).map Grid.toRows)
private def box36647_13_gram632_run0 : Option (Grid 11) := box36647_13_gram632_run0Rows.map Grid.ofRows
private theorem box36647_13_gram632_run0_eq : (box36647_13_gram628_right.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296927686a576a561949154a752a05292a1a96185a6a4657465a265956486546154)) = box36647_13_gram632_run0 := by decide +kernel

private def box36647_13_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram632_run0.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296927686a576a561949154a752a05292a1))).map Grid.toRows)
private def box36647_13_gram632_run8 : Option (Grid 11) := box36647_13_gram632_run8Rows.map Grid.ofRows
private theorem box36647_13_gram632_run8_eq : (box36647_13_gram632_run0.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296927686a576a561949154a752a05292a1)) = box36647_13_gram632_run8 := by decide +kernel

private def box36647_13_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram632_run8.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296))).map Grid.toRows)
private def box36647_13_gram632_run16 : Option (Grid 11) := box36647_13_gram632_run16Rows.map Grid.ofRows
private theorem box36647_13_gram632_run16_eq : (box36647_13_gram632_run8.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296)) = box36647_13_gram632_run16 := by decide +kernel

private def box36647_13_gram632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram632_run16.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254))).map Grid.toRows)
private def box36647_13_gram632_run24 : Option (Grid 11) := box36647_13_gram632_run24Rows.map Grid.ofRows
private theorem box36647_13_gram632_run24_eq : (box36647_13_gram632_run16.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254)) = box36647_13_gram632_run24 := by decide +kernel

private def box36647_13_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram632_run24.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152))).map Grid.toRows)
private def box36647_13_gram632_run32 : Option (Grid 11) := box36647_13_gram632_run32Rows.map Grid.ofRows
private theorem box36647_13_gram632_run32_eq : (box36647_13_gram632_run24.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152)) = box36647_13_gram632_run32 := by decide +kernel

private def box36647_13_gram632_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram632_run32.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a0213270))).map Grid.toRows)
private def box36647_13_gram632_run40 : Option (Grid 11) := box36647_13_gram632_run40Rows.map Grid.ofRows
private theorem box36647_13_gram632_run40_eq : (box36647_13_gram632_run32.bind (run row36647Orientation.signs 8 0xa92121a0a120a210925491542154a0839562a342a9618041a0213270)) = box36647_13_gram632_run40 := by decide +kernel

private def box36647_13_gram632_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram632_run40.bind (run row36647Orientation.signs 6 0xa92121a0a120a21092549154))).map Grid.toRows)
private def box36647_13_gram632_run48 : Option (Grid 11) := box36647_13_gram632_run48Rows.map Grid.ofRows
private theorem box36647_13_gram632_run48_eq : (box36647_13_gram632_run40.bind (run row36647Orientation.signs 6 0xa92121a0a120a21092549154)) = box36647_13_gram632_run48 := by decide +kernel

private theorem box36647_13_gram632_run : box36647_13_gram628_right.bind (run row36647Orientation.signs 54 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296927686a576a561949154a752a05292a1a96185a6a4657465a265956486546154) = box36647_13_gram632_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296927686a576a561949154a752a05292a1a96185a6a4657465a265956486546154 box36647_13_gram632_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296927686a576a561949154a752a05292a1 box36647_13_gram632_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296 box36647_13_gram632_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254 box36647_13_gram632_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152 box36647_13_gram632_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa92121a0a120a210925491542154a0839562a342a9618041a0213270 box36647_13_gram632_run40_eq (box36647_13_gram632_run48_eq))))))

def box36647_13_gram632 : Tree 11 := .close 54 0xa92121a0a120a210925491542154a0839562a342a9618041a021327043a84296925481542154a492a4526152a3427042a96185a981a9429698549254215443726152a961425121a985a64296927686a576a561949154a752a05292a1a96185a6a4657465a265956486546154
private theorem box36647_13_gram632_checked : box36647_13_gram632.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram628_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram632_run (by decide +kernel)

def box36647_13_gram628 : Tree 11 := .split 4 0x6194915495644051 5 6 (163102426405524) box36647_13_gram629 box36647_13_gram632
private theorem box36647_13_gram628_checked : box36647_13_gram628.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram616_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram628_run box36647_13_gram628_left_eq box36647_13_gram628_right_eq box36647_13_gram629_checked box36647_13_gram632_checked

def box36647_13_gram616 : Tree 11 := .split 4 0xa9649864a4968694 4 5 (39324364909651) box36647_13_gram617 box36647_13_gram628
private theorem box36647_13_gram616_checked : box36647_13_gram616.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram615_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram616_run box36647_13_gram616_left_eq box36647_13_gram616_right_eq box36647_13_gram617_checked box36647_13_gram628_checked

private theorem box36647_13_gram633_run : box36647_13_gram615_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram615_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram615_right

private def box36647_13_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram615_right 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram633_left : Option (Grid 11) := box36647_13_gram633_leftRows.map Grid.ofRows
private theorem box36647_13_gram633_left_eq : splitChild? row36647Orientation.signs box36647_13_gram615_right 0 0 4 5 (39324364909651) false = box36647_13_gram633_left := by decide +kernel

private def box36647_13_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram615_right 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram633_right : Option (Grid 11) := box36647_13_gram633_rightRows.map Grid.ofRows
private theorem box36647_13_gram633_right_eq : splitChild? row36647Orientation.signs box36647_13_gram615_right 0 0 4 5 (39324364909651) true = box36647_13_gram633_right := by decide +kernel

private theorem box36647_13_gram634_run : box36647_13_gram633_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram633_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram633_left

private def box36647_13_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram633_left 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram634_left : Option (Grid 11) := box36647_13_gram634_leftRows.map Grid.ofRows
private theorem box36647_13_gram634_left_eq : splitChild? row36647Orientation.signs box36647_13_gram633_left 0 0 4 6 (-163102426405526) false = box36647_13_gram634_left := by decide +kernel

private def box36647_13_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram633_left 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram634_right : Option (Grid 11) := box36647_13_gram634_rightRows.map Grid.ofRows
private theorem box36647_13_gram634_right_eq : splitChild? row36647Orientation.signs box36647_13_gram633_left 0 0 4 6 (-163102426405526) true = box36647_13_gram634_right := by decide +kernel

private def box36647_13_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram634_left.bind (run row36647Orientation.signs 8 0x21a6615242a621a66194a9649864915482a6a49686949564))).map Grid.toRows)
private def box36647_13_gram635_run0 : Option (Grid 11) := box36647_13_gram635_run0Rows.map Grid.ofRows
private theorem box36647_13_gram635_run0_eq : (box36647_13_gram634_left.bind (run row36647Orientation.signs 8 0x21a6615242a621a66194a9649864915482a6a49686949564)) = box36647_13_gram635_run0 := by decide +kernel

private def box36647_13_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram635_run0.bind (run row36647Orientation.signs 4 0x21a6615242a621a6))).map Grid.toRows)
private def box36647_13_gram635_run8 : Option (Grid 11) := box36647_13_gram635_run8Rows.map Grid.ofRows
private theorem box36647_13_gram635_run8_eq : (box36647_13_gram635_run0.bind (run row36647Orientation.signs 4 0x21a6615242a621a6)) = box36647_13_gram635_run8 := by decide +kernel

private theorem box36647_13_gram635_run : box36647_13_gram634_left.bind (run row36647Orientation.signs 12 0x21a6615242a621a66194a9649864915482a6a49686949564) = box36647_13_gram635_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x21a6615242a621a66194a9649864915482a6a49686949564 box36647_13_gram635_run0_eq (box36647_13_gram635_run8_eq)

private def box36647_13_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram635_run8 0 0 5 6 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram635_left : Option (Grid 11) := box36647_13_gram635_leftRows.map Grid.ofRows
private theorem box36647_13_gram635_left_eq : splitChild? row36647Orientation.signs box36647_13_gram635_run8 0 0 5 6 (163102426405524) false = box36647_13_gram635_left := by decide +kernel

private def box36647_13_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram635_run8 0 0 5 6 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram635_right : Option (Grid 11) := box36647_13_gram635_rightRows.map Grid.ofRows
private theorem box36647_13_gram635_right_eq : splitChild? row36647Orientation.signs box36647_13_gram635_run8 0 0 5 6 (163102426405524) true = box36647_13_gram635_right := by decide +kernel

private def box36647_13_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram635_left.bind (run row36647Orientation.signs 8 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a16586a42154a4526152a961425140515021a2654265a165216595646154a0626152))).map Grid.toRows)
private def box36647_13_gram636_run0 : Option (Grid 11) := box36647_13_gram636_run0Rows.map Grid.ofRows
private theorem box36647_13_gram636_run0_eq : (box36647_13_gram635_left.bind (run row36647Orientation.signs 8 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a16586a42154a4526152a961425140515021a2654265a165216595646154a0626152)) = box36647_13_gram636_run0 := by decide +kernel

private def box36647_13_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram636_run0.bind (run row36647Orientation.signs 8 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a16586a42154a4526152a961425140515021))).map Grid.toRows)
private def box36647_13_gram636_run8 : Option (Grid 11) := box36647_13_gram636_run8Rows.map Grid.ofRows
private theorem box36647_13_gram636_run8_eq : (box36647_13_gram636_run0.bind (run row36647Orientation.signs 8 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a16586a42154a4526152a961425140515021)) = box36647_13_gram636_run8 := by decide +kernel

private def box36647_13_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram636_run8.bind (run row36647Orientation.signs 8 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a165))).map Grid.toRows)
private def box36647_13_gram636_run16 : Option (Grid 11) := box36647_13_gram636_run16Rows.map Grid.ofRows
private theorem box36647_13_gram636_run16_eq : (box36647_13_gram636_run8.bind (run row36647Orientation.signs 8 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a165)) = box36647_13_gram636_run16 := by decide +kernel

private def box36647_13_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram636_run16.bind (run row36647Orientation.signs 8 0x408550848041504185a981a940a898548054a961a061))).map Grid.toRows)
private def box36647_13_gram636_run24 : Option (Grid 11) := box36647_13_gram636_run24Rows.map Grid.ofRows
private theorem box36647_13_gram636_run24_eq : (box36647_13_gram636_run16.bind (run row36647Orientation.signs 8 0x408550848041504185a981a940a898548054a961a061)) = box36647_13_gram636_run24 := by decide +kernel

private def box36647_13_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram636_run24.bind (run row36647Orientation.signs 3 0x408550848041))).map Grid.toRows)
private def box36647_13_gram636_run32 : Option (Grid 11) := box36647_13_gram636_run32Rows.map Grid.ofRows
private theorem box36647_13_gram636_run32_eq : (box36647_13_gram636_run24.bind (run row36647Orientation.signs 3 0x408550848041)) = box36647_13_gram636_run32 := by decide +kernel

private theorem box36647_13_gram636_run : box36647_13_gram635_left.bind (run row36647Orientation.signs 35 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a16586a42154a4526152a961425140515021a2654265a165216595646154a0626152) = box36647_13_gram636_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a16586a42154a4526152a961425140515021a2654265a165216595646154a0626152 box36647_13_gram636_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a16586a42154a4526152a961425140515021 box36647_13_gram636_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a165 box36647_13_gram636_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x408550848041504185a981a940a898548054a961a061 box36647_13_gram636_run24_eq (box36647_13_gram636_run32_eq))))

def box36647_13_gram636 : Tree 11 := .close 35 0x408550848041504185a981a940a898548054a961a06140518041a021502185a981a985a6a16586a42154a4526152a961425140515021a2654265a165216595646154a0626152
private theorem box36647_13_gram636_checked : box36647_13_gram636.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram635_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram636_run (by decide +kernel)

private def box36647_13_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram635_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296925421546152a961429621656194925491546152425185a621a6a465a2659564))).map Grid.toRows)
private def box36647_13_gram637_run0 : Option (Grid 11) := box36647_13_gram637_run0Rows.map Grid.ofRows
private theorem box36647_13_gram637_run0_eq : (box36647_13_gram635_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296925421546152a961429621656194925491546152425185a621a6a465a2659564)) = box36647_13_gram637_run0 := by decide +kernel

private def box36647_13_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram637_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296925421546152a9614296216561949254))).map Grid.toRows)
private def box36647_13_gram637_run8 : Option (Grid 11) := box36647_13_gram637_run8Rows.map Grid.ofRows
private theorem box36647_13_gram637_run8_eq : (box36647_13_gram637_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296925421546152a9614296216561949254)) = box36647_13_gram637_run8 := by decide +kernel

private def box36647_13_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram637_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296))).map Grid.toRows)
private def box36647_13_gram637_run16 : Option (Grid 11) := box36647_13_gram637_run16Rows.map Grid.ofRows
private theorem box36647_13_gram637_run16_eq : (box36647_13_gram637_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296)) = box36647_13_gram637_run16 := by decide +kernel

private def box36647_13_gram637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram637_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a998549254))).map Grid.toRows)
private def box36647_13_gram637_run24 : Option (Grid 11) := box36647_13_gram637_run24Rows.map Grid.ofRows
private theorem box36647_13_gram637_run24_eq : (box36647_13_gram637_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a998549254)) = box36647_13_gram637_run24 := by decide +kernel

private def box36647_13_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram637_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961))).map Grid.toRows)
private def box36647_13_gram637_run32 : Option (Grid 11) := box36647_13_gram637_run32Rows.map Grid.ofRows
private theorem box36647_13_gram637_run32_eq : (box36647_13_gram637_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961)) = box36647_13_gram637_run32 := by decide +kernel

private def box36647_13_gram637_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram637_run32.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120))).map Grid.toRows)
private def box36647_13_gram637_run40 : Option (Grid 11) := box36647_13_gram637_run40Rows.map Grid.ofRows
private theorem box36647_13_gram637_run40_eq : (box36647_13_gram637_run32.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180218120)) = box36647_13_gram637_run40 := by decide +kernel

private theorem box36647_13_gram637_run : box36647_13_gram635_right.bind (run row36647Orientation.signs 48 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296925421546152a961429621656194925491546152425185a621a6a465a2659564) = box36647_13_gram637_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296925421546152a961429621656194925491546152425185a621a6a465a2659564 box36647_13_gram637_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296925421546152a9614296216561949254 box36647_13_gram637_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296 box36647_13_gram637_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a998549254 box36647_13_gram637_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961 box36647_13_gram637_run32_eq (box36647_13_gram637_run40_eq)))))

def box36647_13_gram637 : Tree 11 := .close 48 0x40a8a065a08450845042408180218120821085a982a94296985480546052a961506140518041502185a981a9985492542154a4526152a9614051502185a94296925421546152a961429621656194925491546152425185a621a6a465a2659564
private theorem box36647_13_gram637_checked : box36647_13_gram637.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram635_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram637_run (by decide +kernel)

def box36647_13_gram635 : Tree 11 := .split 12 0x21a6615242a621a66194a9649864915482a6a49686949564 5 6 (163102426405524) box36647_13_gram636 box36647_13_gram637
private theorem box36647_13_gram635_checked : box36647_13_gram635.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram634_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram635_run box36647_13_gram635_left_eq box36647_13_gram635_right_eq box36647_13_gram636_checked box36647_13_gram637_checked

private def box36647_13_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram634_right.bind (run row36647Orientation.signs 8 0x52646452425121a642656194915442a69564))).map Grid.toRows)
private def box36647_13_gram638_run0 : Option (Grid 11) := box36647_13_gram638_run0Rows.map Grid.ofRows
private theorem box36647_13_gram638_run0_eq : (box36647_13_gram634_right.bind (run row36647Orientation.signs 8 0x52646452425121a642656194915442a69564)) = box36647_13_gram638_run0 := by decide +kernel

private def box36647_13_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram638_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_13_gram638_run8 : Option (Grid 11) := box36647_13_gram638_run8Rows.map Grid.ofRows
private theorem box36647_13_gram638_run8_eq : (box36647_13_gram638_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_13_gram638_run8 := by decide +kernel

private theorem box36647_13_gram638_run : box36647_13_gram634_right.bind (run row36647Orientation.signs 9 0x52646452425121a642656194915442a69564) = box36647_13_gram638_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x52646452425121a642656194915442a69564 box36647_13_gram638_run0_eq (box36647_13_gram638_run8_eq)

def box36647_13_gram638 : Tree 11 := .close 9 0x52646452425121a642656194915442a69564
private theorem box36647_13_gram638_checked : box36647_13_gram638.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram634_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram638_run (by decide +kernel)

def box36647_13_gram634 : Tree 11 := .split 0 0x0 4 6 (-163102426405526) box36647_13_gram635 box36647_13_gram638
private theorem box36647_13_gram634_checked : box36647_13_gram634.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram633_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram634_run box36647_13_gram634_left_eq box36647_13_gram634_right_eq box36647_13_gram635_checked box36647_13_gram638_checked

private theorem box36647_13_gram639_run : box36647_13_gram633_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram633_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram633_right

private def box36647_13_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram633_right 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram639_left : Option (Grid 11) := box36647_13_gram639_leftRows.map Grid.ofRows
private theorem box36647_13_gram639_left_eq : splitChild? row36647Orientation.signs box36647_13_gram633_right 0 0 4 6 (-163102426405526) false = box36647_13_gram639_left := by decide +kernel

private def box36647_13_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram633_right 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram639_right : Option (Grid 11) := box36647_13_gram639_rightRows.map Grid.ofRows
private theorem box36647_13_gram639_right_eq : splitChild? row36647Orientation.signs box36647_13_gram633_right 0 0 4 6 (-163102426405526) true = box36647_13_gram639_right := by decide +kernel

private def box36647_13_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram639_left.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a9429692548542a961425182a94296615292a121a66194a9649864915482a6a49695648654))).map Grid.toRows)
private def box36647_13_gram640_run0 : Option (Grid 11) := box36647_13_gram640_run0Rows.map Grid.ofRows
private theorem box36647_13_gram640_run0_eq : (box36647_13_gram639_left.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a9429692548542a961425182a94296615292a121a66194a9649864915482a6a49695648654)) = box36647_13_gram640_run0 := by decide +kernel

private def box36647_13_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram640_run0.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a9429692548542a961425182a94296615292a121a6))).map Grid.toRows)
private def box36647_13_gram640_run8 : Option (Grid 11) := box36647_13_gram640_run8Rows.map Grid.ofRows
private theorem box36647_13_gram640_run8_eq : (box36647_13_gram640_run0.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a9429692548542a961425182a94296615292a121a6)) = box36647_13_gram640_run8 := by decide +kernel

private def box36647_13_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram640_run8.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a942969254))).map Grid.toRows)
private def box36647_13_gram640_run16 : Option (Grid 11) := box36647_13_gram640_run16Rows.map Grid.ofRows
private theorem box36647_13_gram640_run16_eq : (box36647_13_gram640_run8.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a942969254)) = box36647_13_gram640_run16 := by decide +kernel

private def box36647_13_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram640_run16.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a942969254))).map Grid.toRows)
private def box36647_13_gram640_run24 : Option (Grid 11) := box36647_13_gram640_run24Rows.map Grid.ofRows
private theorem box36647_13_gram640_run24_eq : (box36647_13_gram640_run16.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a942969254)) = box36647_13_gram640_run24 := by decide +kernel

private def box36647_13_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram640_run24.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a9))).map Grid.toRows)
private def box36647_13_gram640_run32 : Option (Grid 11) := box36647_13_gram640_run32Rows.map Grid.ofRows
private theorem box36647_13_gram640_run32_eq : (box36647_13_gram640_run24.bind (run row36647Orientation.signs 8 0x542040855084805440518041502185a9985421549562a9614051502185a9)) = box36647_13_gram640_run32 := by decide +kernel

private def box36647_13_gram640_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram640_run32.bind (run row36647Orientation.signs 7 0x5420408550848054405180415021))).map Grid.toRows)
private def box36647_13_gram640_run40 : Option (Grid 11) := box36647_13_gram640_run40Rows.map Grid.ofRows
private theorem box36647_13_gram640_run40_eq : (box36647_13_gram640_run32.bind (run row36647Orientation.signs 7 0x5420408550848054405180415021)) = box36647_13_gram640_run40 := by decide +kernel

private theorem box36647_13_gram640_run : box36647_13_gram639_left.bind (run row36647Orientation.signs 47 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a9429692548542a961425182a94296615292a121a66194a9649864915482a6a49695648654) = box36647_13_gram640_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a9429692548542a961425182a94296615292a121a66194a9649864915482a6a49695648654 box36647_13_gram640_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a9429692548542a961425182a94296615292a121a6 box36647_13_gram640_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a942969254 box36647_13_gram640_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a942969254 box36647_13_gram640_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x542040855084805440518041502185a9985421549562a9614051502185a9 box36647_13_gram640_run32_eq (box36647_13_gram640_run40_eq)))))

def box36647_13_gram640 : Tree 11 := .close 47 0x542040855084805440518041502185a9985421549562a9614051502185a94296926492546152a96181a9429692542154615242969254425121a9429692548542a961425182a94296615292a121a66194a9649864915482a6a49695648654
private theorem box36647_13_gram640_checked : box36647_13_gram640.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram639_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram640_run (by decide +kernel)

private def box36647_13_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram639_right.bind (run row36647Orientation.signs 8 0x5264425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_13_gram641_run0 : Option (Grid 11) := box36647_13_gram641_run0Rows.map Grid.ofRows
private theorem box36647_13_gram641_run0_eq : (box36647_13_gram639_right.bind (run row36647Orientation.signs 8 0x5264425121a642656194915442a6a4659564)) = box36647_13_gram641_run0 := by decide +kernel

private def box36647_13_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram641_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_13_gram641_run8 : Option (Grid 11) := box36647_13_gram641_run8Rows.map Grid.ofRows
private theorem box36647_13_gram641_run8_eq : (box36647_13_gram641_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_13_gram641_run8 := by decide +kernel

private theorem box36647_13_gram641_run : box36647_13_gram639_right.bind (run row36647Orientation.signs 9 0x5264425121a642656194915442a6a4659564) = box36647_13_gram641_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x5264425121a642656194915442a6a4659564 box36647_13_gram641_run0_eq (box36647_13_gram641_run8_eq)

def box36647_13_gram641 : Tree 11 := .close 9 0x5264425121a642656194915442a6a4659564
private theorem box36647_13_gram641_checked : box36647_13_gram641.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram639_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram641_run (by decide +kernel)

def box36647_13_gram639 : Tree 11 := .split 0 0x0 4 6 (-163102426405526) box36647_13_gram640 box36647_13_gram641
private theorem box36647_13_gram639_checked : box36647_13_gram639.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram633_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram639_run box36647_13_gram639_left_eq box36647_13_gram639_right_eq box36647_13_gram640_checked box36647_13_gram641_checked

def box36647_13_gram633 : Tree 11 := .split 0 0x0 4 5 (39324364909651) box36647_13_gram634 box36647_13_gram639
private theorem box36647_13_gram633_checked : box36647_13_gram633.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram615_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram633_run box36647_13_gram633_left_eq box36647_13_gram633_right_eq box36647_13_gram634_checked box36647_13_gram639_checked

def box36647_13_gram615 : Tree 11 := .split 0 0x0 4 6 (-175480232555113) box36647_13_gram616 box36647_13_gram633
theorem box36647_13_gram615_checked : box36647_13_gram615.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram557_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram615_run box36647_13_gram615_left_eq box36647_13_gram615_right_eq box36647_13_gram616_checked box36647_13_gram633_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
