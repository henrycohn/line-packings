module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram75_left.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_2_gram76_run0 : Option (Grid 11) := box17503_2_gram76_run0Rows.map Grid.ofRows
private theorem box17503_2_gram76_run0_eq : (box17503_2_gram75_left.bind (run row17503Orientation.signs 1 0x4081)) = box17503_2_gram76_run0 := by decide +kernel

private theorem box17503_2_gram76_run : box17503_2_gram75_left.bind (run row17503Orientation.signs 1 0x4081) = box17503_2_gram76_run0 :=
  box17503_2_gram76_run0_eq

private def box17503_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram76_run0 0 0 1 10 (66392500394353) false).map Grid.toRows)
private def box17503_2_gram76_left : Option (Grid 11) := box17503_2_gram76_leftRows.map Grid.ofRows
private theorem box17503_2_gram76_left_eq : splitChild? row17503Orientation.signs box17503_2_gram76_run0 0 0 1 10 (66392500394353) false = box17503_2_gram76_left := by decide +kernel

private def box17503_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram76_run0 0 0 1 10 (66392500394353) true).map Grid.toRows)
private def box17503_2_gram76_right : Option (Grid 11) := box17503_2_gram76_rightRows.map Grid.ofRows
private theorem box17503_2_gram76_right_eq : splitChild? row17503Orientation.signs box17503_2_gram76_run0 0 0 1 10 (66392500394353) true = box17503_2_gram76_right := by decide +kernel

private def box17503_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram76_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram77_run0 : Option (Grid 11) := box17503_2_gram77_run0Rows.map Grid.ofRows
private theorem box17503_2_gram77_run0_eq : (box17503_2_gram76_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram77_run0 := by decide +kernel

private theorem box17503_2_gram77_run : box17503_2_gram76_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram77_run0 :=
  box17503_2_gram77_run0_eq

private def box17503_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram77_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram77_left : Option (Grid 11) := box17503_2_gram77_leftRows.map Grid.ofRows
private theorem box17503_2_gram77_left_eq : splitChild? row17503Orientation.signs box17503_2_gram77_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram77_left := by decide +kernel

private def box17503_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram77_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram77_right : Option (Grid 11) := box17503_2_gram77_rightRows.map Grid.ofRows
private theorem box17503_2_gram77_right_eq : splitChild? row17503Orientation.signs box17503_2_gram77_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram77_right := by decide +kernel

private def box17503_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram77_left.bind (run row17503Orientation.signs 2 0x75a887a5))).map Grid.toRows)
private def box17503_2_gram78_run0 : Option (Grid 11) := box17503_2_gram78_run0Rows.map Grid.ofRows
private theorem box17503_2_gram78_run0_eq : (box17503_2_gram77_left.bind (run row17503Orientation.signs 2 0x75a887a5)) = box17503_2_gram78_run0 := by decide +kernel

private theorem box17503_2_gram78_run : box17503_2_gram77_left.bind (run row17503Orientation.signs 2 0x75a887a5) = box17503_2_gram78_run0 :=
  box17503_2_gram78_run0_eq

private def box17503_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram78_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram78_left : Option (Grid 11) := box17503_2_gram78_leftRows.map Grid.ofRows
private theorem box17503_2_gram78_left_eq : splitChild? row17503Orientation.signs box17503_2_gram78_run0 0 0 1 8 (120579426961502) false = box17503_2_gram78_left := by decide +kernel

private def box17503_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram78_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram78_right : Option (Grid 11) := box17503_2_gram78_rightRows.map Grid.ofRows
private theorem box17503_2_gram78_right_eq : splitChild? row17503Orientation.signs box17503_2_gram78_run0 0 0 1 8 (120579426961502) true = box17503_2_gram78_right := by decide +kernel

private def box17503_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram78_left.bind (run row17503Orientation.signs 8 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031))).map Grid.toRows)
private def box17503_2_gram79_run0 : Option (Grid 11) := box17503_2_gram79_run0Rows.map Grid.ofRows
private theorem box17503_2_gram79_run0_eq : (box17503_2_gram78_left.bind (run row17503Orientation.signs 8 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031)) = box17503_2_gram79_run0 := by decide +kernel

private def box17503_2_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram79_run0.bind (run row17503Orientation.signs 6 0xa052a27150a8729697a192a1))).map Grid.toRows)
private def box17503_2_gram79_run8 : Option (Grid 11) := box17503_2_gram79_run8Rows.map Grid.ofRows
private theorem box17503_2_gram79_run8_eq : (box17503_2_gram79_run0.bind (run row17503Orientation.signs 6 0xa052a27150a8729697a192a1)) = box17503_2_gram79_run8 := by decide +kernel

private theorem box17503_2_gram79_run : box17503_2_gram78_left.bind (run row17503Orientation.signs 14 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031) = box17503_2_gram79_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031 box17503_2_gram79_run0_eq (box17503_2_gram79_run8_eq)

def box17503_2_gram79 : Tree 11 := .close 14 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031
private theorem box17503_2_gram79_checked : box17503_2_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram78_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram79_run (by decide +kernel)

private def box17503_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram78_right.bind (run row17503Orientation.signs 8 0xa041403190839381438175a887a5918484a18031))).map Grid.toRows)
private def box17503_2_gram80_run0 : Option (Grid 11) := box17503_2_gram80_run0Rows.map Grid.ofRows
private theorem box17503_2_gram80_run0_eq : (box17503_2_gram78_right.bind (run row17503Orientation.signs 8 0xa041403190839381438175a887a5918484a18031)) = box17503_2_gram80_run0 := by decide +kernel

private def box17503_2_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram80_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_2_gram80_run8 : Option (Grid 11) := box17503_2_gram80_run8Rows.map Grid.ofRows
private theorem box17503_2_gram80_run8_eq : (box17503_2_gram80_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_2_gram80_run8 := by decide +kernel

private theorem box17503_2_gram80_run : box17503_2_gram78_right.bind (run row17503Orientation.signs 10 0xa041403190839381438175a887a5918484a18031) = box17503_2_gram80_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403190839381438175a887a5918484a18031 box17503_2_gram80_run0_eq (box17503_2_gram80_run8_eq)

private def box17503_2_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram80_run8 0 0 1 10 (53481017520955) false).map Grid.toRows)
private def box17503_2_gram80_left : Option (Grid 11) := box17503_2_gram80_leftRows.map Grid.ofRows
private theorem box17503_2_gram80_left_eq : splitChild? row17503Orientation.signs box17503_2_gram80_run8 0 0 1 10 (53481017520955) false = box17503_2_gram80_left := by decide +kernel

private def box17503_2_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram80_run8 0 0 1 10 (53481017520955) true).map Grid.toRows)
private def box17503_2_gram80_right : Option (Grid 11) := box17503_2_gram80_rightRows.map Grid.ofRows
private theorem box17503_2_gram80_right_eq : splitChild? row17503Orientation.signs box17503_2_gram80_run8 0 0 1 10 (53481017520955) true = box17503_2_gram80_right := by decide +kernel

private def box17503_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram80_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9802130321021a9927697a172a190a1a981a081a041))).map Grid.toRows)
private def box17503_2_gram81_run0 : Option (Grid 11) := box17503_2_gram81_run0Rows.map Grid.ofRows
private theorem box17503_2_gram81_run0_eq : (box17503_2_gram80_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9802130321021a9927697a172a190a1a981a081a041)) = box17503_2_gram81_run0 := by decide +kernel

private def box17503_2_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram81_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a98021303210))).map Grid.toRows)
private def box17503_2_gram81_run8 : Option (Grid 11) := box17503_2_gram81_run8Rows.map Grid.ofRows
private theorem box17503_2_gram81_run8_eq : (box17503_2_gram81_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a98021303210)) = box17503_2_gram81_run8 := by decide +kernel

private def box17503_2_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram81_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_2_gram81_run16 : Option (Grid 11) := box17503_2_gram81_run16Rows.map Grid.ofRows
private theorem box17503_2_gram81_run16_eq : (box17503_2_gram81_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_2_gram81_run16 := by decide +kernel

private theorem box17503_2_gram81_run : box17503_2_gram80_left.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a18231a9802130321021a9927697a172a190a1a981a081a041) = box17503_2_gram81_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a18231a9802130321021a9927697a172a190a1a981a081a041 box17503_2_gram81_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a18231a98021303210 box17503_2_gram81_run8_eq (box17503_2_gram81_run16_eq))

def box17503_2_gram81 : Tree 11 := .close 17 0x21a77296a28597a192a18231a9802130321021a9927697a172a190a1a981a081a041
private theorem box17503_2_gram81_checked : box17503_2_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram80_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram81_run (by decide +kernel)

private def box17503_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram80_right.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120321021a97296927697a192a190a1a98051a850a8918484a172a190a1a981a081))).map Grid.toRows)
private def box17503_2_gram82_run0 : Option (Grid 11) := box17503_2_gram82_run0Rows.map Grid.ofRows
private theorem box17503_2_gram82_run0_eq : (box17503_2_gram80_right.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120321021a97296927697a192a190a1a98051a850a8918484a172a190a1a981a081)) = box17503_2_gram82_run0 := by decide +kernel

private def box17503_2_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram82_run0.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120321021a97296927697a192a190a1a980))).map Grid.toRows)
private def box17503_2_gram82_run8 : Option (Grid 11) := box17503_2_gram82_run8Rows.map Grid.ofRows
private theorem box17503_2_gram82_run8_eq : (box17503_2_gram82_run0.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120321021a97296927697a192a190a1a980)) = box17503_2_gram82_run8 := by decide +kernel

private def box17503_2_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram82_run8.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120))).map Grid.toRows)
private def box17503_2_gram82_run16 : Option (Grid 11) := box17503_2_gram82_run16Rows.map Grid.ofRows
private theorem box17503_2_gram82_run16_eq : (box17503_2_gram82_run8.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120)) = box17503_2_gram82_run16 := by decide +kernel

private def box17503_2_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram82_run16.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976297a175a1))).map Grid.toRows)
private def box17503_2_gram82_run24 : Option (Grid 11) := box17503_2_gram82_run24Rows.map Grid.ofRows
private theorem box17503_2_gram82_run24_eq : (box17503_2_gram82_run16.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976297a175a1)) = box17503_2_gram82_run24 := by decide +kernel

private theorem box17503_2_gram82_run : box17503_2_gram80_right.bind (run row17503Orientation.signs 32 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120321021a97296927697a192a190a1a98051a850a8918484a172a190a1a981a081) = box17503_2_gram82_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120321021a97296927697a192a190a1a98051a850a8918484a172a190a1a981a081 box17503_2_gram82_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120321021a97296927697a192a190a1a980 box17503_2_gram82_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120 box17503_2_gram82_run16_eq (box17503_2_gram82_run24_eq)))

def box17503_2_gram82 : Tree 11 := .close 32 0xa2977296927672a5a285976297a175a192a172a1a2718231a980218021305120321021a97296927697a192a190a1a98051a850a8918484a172a190a1a981a081
private theorem box17503_2_gram82_checked : box17503_2_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram80_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram82_run (by decide +kernel)

def box17503_2_gram80 : Tree 11 := .split 10 0xa041403190839381438175a887a5918484a18031 1 10 (53481017520955) box17503_2_gram81 box17503_2_gram82
private theorem box17503_2_gram80_checked : box17503_2_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram78_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram80_run box17503_2_gram80_left_eq box17503_2_gram80_right_eq box17503_2_gram81_checked box17503_2_gram82_checked

def box17503_2_gram78 : Tree 11 := .split 2 0x75a887a5 1 8 (120579426961502) box17503_2_gram79 box17503_2_gram80
private theorem box17503_2_gram78_checked : box17503_2_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram77_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram78_run box17503_2_gram78_left_eq box17503_2_gram78_right_eq box17503_2_gram79_checked box17503_2_gram80_checked

private def box17503_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram77_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_2_gram83_run0 : Option (Grid 11) := box17503_2_gram83_run0Rows.map Grid.ofRows
private theorem box17503_2_gram83_run0_eq : (box17503_2_gram77_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_2_gram83_run0 := by decide +kernel

private theorem box17503_2_gram83_run : box17503_2_gram77_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_2_gram83_run0 :=
  box17503_2_gram83_run0_eq

private def box17503_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram83_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram83_left : Option (Grid 11) := box17503_2_gram83_leftRows.map Grid.ofRows
private theorem box17503_2_gram83_left_eq : splitChild? row17503Orientation.signs box17503_2_gram83_run0 0 0 1 8 (120579426961502) false = box17503_2_gram83_left := by decide +kernel

private def box17503_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram83_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram83_right : Option (Grid 11) := box17503_2_gram83_rightRows.map Grid.ofRows
private theorem box17503_2_gram83_right_eq : splitChild? row17503Orientation.signs box17503_2_gram83_run0 0 0 1 8 (120579426961502) true = box17503_2_gram83_right := by decide +kernel

private def box17503_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram83_left.bind (run row17503Orientation.signs 8 0x805282a1a28182712180827050a8a087708350a287a1a08187318031))).map Grid.toRows)
private def box17503_2_gram84_run0 : Option (Grid 11) := box17503_2_gram84_run0Rows.map Grid.ofRows
private theorem box17503_2_gram84_run0_eq : (box17503_2_gram83_left.bind (run row17503Orientation.signs 8 0x805282a1a28182712180827050a8a087708350a287a1a08187318031)) = box17503_2_gram84_run0 := by decide +kernel

private def box17503_2_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram84_run0.bind (run row17503Orientation.signs 6 0x805282a1a281827121808270))).map Grid.toRows)
private def box17503_2_gram84_run8 : Option (Grid 11) := box17503_2_gram84_run8Rows.map Grid.ofRows
private theorem box17503_2_gram84_run8_eq : (box17503_2_gram84_run0.bind (run row17503Orientation.signs 6 0x805282a1a281827121808270)) = box17503_2_gram84_run8 := by decide +kernel

private theorem box17503_2_gram84_run : box17503_2_gram83_left.bind (run row17503Orientation.signs 14 0x805282a1a28182712180827050a8a087708350a287a1a08187318031) = box17503_2_gram84_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x805282a1a28182712180827050a8a087708350a287a1a08187318031 box17503_2_gram84_run0_eq (box17503_2_gram84_run8_eq)

def box17503_2_gram84 : Tree 11 := .close 14 0x805282a1a28182712180827050a8a087708350a287a1a08187318031
private theorem box17503_2_gram84_checked : box17503_2_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram83_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram84_run (by decide +kernel)

private def box17503_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram83_right.bind (run row17503Orientation.signs 8 0x5183a04153a84081a34184a143818031))).map Grid.toRows)
private def box17503_2_gram85_run0 : Option (Grid 11) := box17503_2_gram85_run0Rows.map Grid.ofRows
private theorem box17503_2_gram85_run0_eq : (box17503_2_gram83_right.bind (run row17503Orientation.signs 8 0x5183a04153a84081a34184a143818031)) = box17503_2_gram85_run0 := by decide +kernel

private theorem box17503_2_gram85_run : box17503_2_gram83_right.bind (run row17503Orientation.signs 8 0x5183a04153a84081a34184a143818031) = box17503_2_gram85_run0 :=
  box17503_2_gram85_run0_eq

private def box17503_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram85_run0 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram85_left : Option (Grid 11) := box17503_2_gram85_leftRows.map Grid.ofRows
private theorem box17503_2_gram85_left_eq : splitChild? row17503Orientation.signs box17503_2_gram85_run0 0 0 8 10 (-156772880508143) false = box17503_2_gram85_left := by decide +kernel

private def box17503_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram85_run0 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram85_right : Option (Grid 11) := box17503_2_gram85_rightRows.map Grid.ofRows
private theorem box17503_2_gram85_right_eq : splitChild? row17503Orientation.signs box17503_2_gram85_run0 0 0 8 10 (-156772880508143) true = box17503_2_gram85_right := by decide +kernel

private def box17503_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram85_left.bind (run row17503Orientation.signs 8 0x8231218082302130321021a9927697a1725121a0a98090839062a052605275a19381a25151a850a89184a081))).map Grid.toRows)
private def box17503_2_gram86_run0 : Option (Grid 11) := box17503_2_gram86_run0Rows.map Grid.ofRows
private theorem box17503_2_gram86_run0_eq : (box17503_2_gram85_left.bind (run row17503Orientation.signs 8 0x8231218082302130321021a9927697a1725121a0a98090839062a052605275a19381a25151a850a89184a081)) = box17503_2_gram86_run0 := by decide +kernel

private def box17503_2_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram86_run0.bind (run row17503Orientation.signs 8 0x8231218082302130321021a9927697a1725121a0a98090839062a052))).map Grid.toRows)
private def box17503_2_gram86_run8 : Option (Grid 11) := box17503_2_gram86_run8Rows.map Grid.ofRows
private theorem box17503_2_gram86_run8_eq : (box17503_2_gram86_run0.bind (run row17503Orientation.signs 8 0x8231218082302130321021a9927697a1725121a0a98090839062a052)) = box17503_2_gram86_run8 := by decide +kernel

private def box17503_2_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram86_run8.bind (run row17503Orientation.signs 6 0x8231218082302130321021a9))).map Grid.toRows)
private def box17503_2_gram86_run16 : Option (Grid 11) := box17503_2_gram86_run16Rows.map Grid.ofRows
private theorem box17503_2_gram86_run16_eq : (box17503_2_gram86_run8.bind (run row17503Orientation.signs 6 0x8231218082302130321021a9)) = box17503_2_gram86_run16 := by decide +kernel

private theorem box17503_2_gram86_run : box17503_2_gram85_left.bind (run row17503Orientation.signs 22 0x8231218082302130321021a9927697a1725121a0a98090839062a052605275a19381a25151a850a89184a081) = box17503_2_gram86_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8231218082302130321021a9927697a1725121a0a98090839062a052605275a19381a25151a850a89184a081 box17503_2_gram86_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8231218082302130321021a9927697a1725121a0a98090839062a052 box17503_2_gram86_run8_eq (box17503_2_gram86_run16_eq))

def box17503_2_gram86 : Tree 11 := .close 22 0x8231218082302130321021a9927697a1725121a0a98090839062a052605275a19381a25151a850a89184a081
private theorem box17503_2_gram86_checked : box17503_2_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram85_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram86_run (by decide +kernel)

private def box17503_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram85_right.bind (run row17503Orientation.signs 8 0x92767285976292a19781a25182a0a98072802180213032a821a8518787a582a5a28587a175a182a172a170a1a25151a870a8918487a3a381a081))).map Grid.toRows)
private def box17503_2_gram87_run0 : Option (Grid 11) := box17503_2_gram87_run0Rows.map Grid.ofRows
private theorem box17503_2_gram87_run0_eq : (box17503_2_gram85_right.bind (run row17503Orientation.signs 8 0x92767285976292a19781a25182a0a98072802180213032a821a8518787a582a5a28587a175a182a172a170a1a25151a870a8918487a3a381a081)) = box17503_2_gram87_run0 := by decide +kernel

private def box17503_2_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram87_run0.bind (run row17503Orientation.signs 8 0x92767285976292a19781a25182a0a98072802180213032a821a8518787a582a5a28587a175a182a172a1))).map Grid.toRows)
private def box17503_2_gram87_run8 : Option (Grid 11) := box17503_2_gram87_run8Rows.map Grid.ofRows
private theorem box17503_2_gram87_run8_eq : (box17503_2_gram87_run0.bind (run row17503Orientation.signs 8 0x92767285976292a19781a25182a0a98072802180213032a821a8518787a582a5a28587a175a182a172a1)) = box17503_2_gram87_run8 := by decide +kernel

private def box17503_2_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram87_run8.bind (run row17503Orientation.signs 8 0x92767285976292a19781a25182a0a98072802180213032a821a8))).map Grid.toRows)
private def box17503_2_gram87_run16 : Option (Grid 11) := box17503_2_gram87_run16Rows.map Grid.ofRows
private theorem box17503_2_gram87_run16_eq : (box17503_2_gram87_run8.bind (run row17503Orientation.signs 8 0x92767285976292a19781a25182a0a98072802180213032a821a8)) = box17503_2_gram87_run16 := by decide +kernel

private def box17503_2_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram87_run16.bind (run row17503Orientation.signs 5 0x92767285976292a19781))).map Grid.toRows)
private def box17503_2_gram87_run24 : Option (Grid 11) := box17503_2_gram87_run24Rows.map Grid.ofRows
private theorem box17503_2_gram87_run24_eq : (box17503_2_gram87_run16.bind (run row17503Orientation.signs 5 0x92767285976292a19781)) = box17503_2_gram87_run24 := by decide +kernel

private theorem box17503_2_gram87_run : box17503_2_gram85_right.bind (run row17503Orientation.signs 29 0x92767285976292a19781a25182a0a98072802180213032a821a8518787a582a5a28587a175a182a172a170a1a25151a870a8918487a3a381a081) = box17503_2_gram87_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x92767285976292a19781a25182a0a98072802180213032a821a8518787a582a5a28587a175a182a172a170a1a25151a870a8918487a3a381a081 box17503_2_gram87_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x92767285976292a19781a25182a0a98072802180213032a821a8518787a582a5a28587a175a182a172a1 box17503_2_gram87_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x92767285976292a19781a25182a0a98072802180213032a821a8 box17503_2_gram87_run16_eq (box17503_2_gram87_run24_eq)))

def box17503_2_gram87 : Tree 11 := .close 29 0x92767285976292a19781a25182a0a98072802180213032a821a8518787a582a5a28587a175a182a172a170a1a25151a870a8918487a3a381a081
private theorem box17503_2_gram87_checked : box17503_2_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram85_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram87_run (by decide +kernel)

def box17503_2_gram85 : Tree 11 := .split 8 0x5183a04153a84081a34184a143818031 8 10 (-156772880508143) box17503_2_gram86 box17503_2_gram87
private theorem box17503_2_gram85_checked : box17503_2_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram85_run box17503_2_gram85_left_eq box17503_2_gram85_right_eq box17503_2_gram86_checked box17503_2_gram87_checked

def box17503_2_gram83 : Tree 11 := .split 1 0x72a1 1 8 (120579426961502) box17503_2_gram84 box17503_2_gram85
private theorem box17503_2_gram83_checked : box17503_2_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram77_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram83_run box17503_2_gram83_left_eq box17503_2_gram83_right_eq box17503_2_gram84_checked box17503_2_gram85_checked

def box17503_2_gram77 : Tree 11 := .split 1 0xa041 8 10 (-169684363381541) box17503_2_gram78 box17503_2_gram83
private theorem box17503_2_gram77_checked : box17503_2_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram76_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram77_run box17503_2_gram77_left_eq box17503_2_gram77_right_eq box17503_2_gram78_checked box17503_2_gram83_checked

private theorem box17503_2_gram88_run : box17503_2_gram76_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram76_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram76_right

private def box17503_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram76_right 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram88_left : Option (Grid 11) := box17503_2_gram88_leftRows.map Grid.ofRows
private theorem box17503_2_gram88_left_eq : splitChild? row17503Orientation.signs box17503_2_gram76_right 0 0 8 10 (-169684363381541) false = box17503_2_gram88_left := by decide +kernel

private def box17503_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram76_right 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram88_right : Option (Grid 11) := box17503_2_gram88_rightRows.map Grid.ofRows
private theorem box17503_2_gram88_right_eq : splitChild? row17503Orientation.signs box17503_2_gram76_right 0 0 8 10 (-169684363381541) true = box17503_2_gram88_right := by decide +kernel

private theorem box17503_2_gram89_run : box17503_2_gram88_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram88_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram88_left

private def box17503_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram88_left 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram89_left : Option (Grid 11) := box17503_2_gram89_leftRows.map Grid.ofRows
private theorem box17503_2_gram89_left_eq : splitChild? row17503Orientation.signs box17503_2_gram88_left 0 0 1 8 (120579426961502) false = box17503_2_gram89_left := by decide +kernel

private def box17503_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram88_left 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram89_right : Option (Grid 11) := box17503_2_gram89_rightRows.map Grid.ofRows
private theorem box17503_2_gram89_right_eq : splitChild? row17503Orientation.signs box17503_2_gram88_left 0 0 1 8 (120579426961502) true = box17503_2_gram89_right := by decide +kernel

private def box17503_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram89_left.bind (run row17503Orientation.signs 8 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231a9804210321071a474a192a17481a04190412180918484a1a981a08140818031))).map Grid.toRows)
private def box17503_2_gram90_run0 : Option (Grid 11) := box17503_2_gram90_run0Rows.map Grid.ofRows
private theorem box17503_2_gram90_run0_eq : (box17503_2_gram89_left.bind (run row17503Orientation.signs 8 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231a9804210321071a474a192a17481a04190412180918484a1a981a08140818031)) = box17503_2_gram90_run0 := by decide +kernel

private def box17503_2_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram90_run0.bind (run row17503Orientation.signs 8 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231a9804210321071a474a192a17481a041))).map Grid.toRows)
private def box17503_2_gram90_run8 : Option (Grid 11) := box17503_2_gram90_run8Rows.map Grid.ofRows
private theorem box17503_2_gram90_run8_eq : (box17503_2_gram90_run0.bind (run row17503Orientation.signs 8 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231a9804210321071a474a192a17481a041)) = box17503_2_gram90_run8 := by decide +kernel

private def box17503_2_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram90_run8.bind (run row17503Orientation.signs 8 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231))).map Grid.toRows)
private def box17503_2_gram90_run16 : Option (Grid 11) := box17503_2_gram90_run16Rows.map Grid.ofRows
private theorem box17503_2_gram90_run16_eq : (box17503_2_gram90_run8.bind (run row17503Orientation.signs 8 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231)) = box17503_2_gram90_run16 := by decide +kernel

private def box17503_2_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram90_run16.bind (run row17503Orientation.signs 8 0x974297a172a142a1978192814281a2718231a9218721321021a7))).map Grid.toRows)
private def box17503_2_gram90_run24 : Option (Grid 11) := box17503_2_gram90_run24Rows.map Grid.ofRows
private theorem box17503_2_gram90_run24_eq : (box17503_2_gram90_run16.bind (run row17503Orientation.signs 8 0x974297a172a142a1978192814281a2718231a9218721321021a7)) = box17503_2_gram90_run24 := by decide +kernel

private def box17503_2_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram90_run24.bind (run row17503Orientation.signs 5 0x974297a172a142a19781))).map Grid.toRows)
private def box17503_2_gram90_run32 : Option (Grid 11) := box17503_2_gram90_run32Rows.map Grid.ofRows
private theorem box17503_2_gram90_run32_eq : (box17503_2_gram90_run24.bind (run row17503Orientation.signs 5 0x974297a172a142a19781)) = box17503_2_gram90_run32 := by decide +kernel

private theorem box17503_2_gram90_run : box17503_2_gram89_left.bind (run row17503Orientation.signs 37 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231a9804210321071a474a192a17481a04190412180918484a1a981a08140818031) = box17503_2_gram90_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231a9804210321071a474a192a17481a04190412180918484a1a981a08140818031 box17503_2_gram90_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231a9804210321071a474a192a17481a041 box17503_2_gram90_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231 box17503_2_gram90_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x974297a172a142a1978192814281a2718231a9218721321021a7 box17503_2_gram90_run24_eq (box17503_2_gram90_run32_eq))))

def box17503_2_gram90 : Tree 11 := .close 37 0x974297a172a142a1978192814281a2718231a9218721321021a77296927682a5a28597a172a192818231a9804210321071a474a192a17481a04190412180918484a1a981a08140818031
private theorem box17503_2_gram90_checked : box17503_2_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram89_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram90_run (by decide +kernel)

private def box17503_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram89_right.bind (run row17503Orientation.signs 8 0x7481a0414031748390839381438191a887a184a1a0818031))).map Grid.toRows)
private def box17503_2_gram91_run0 : Option (Grid 11) := box17503_2_gram91_run0Rows.map Grid.ofRows
private theorem box17503_2_gram91_run0_eq : (box17503_2_gram89_right.bind (run row17503Orientation.signs 8 0x7481a0414031748390839381438191a887a184a1a0818031)) = box17503_2_gram91_run0 := by decide +kernel

private def box17503_2_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram91_run0.bind (run row17503Orientation.signs 4 0x7481a04140317483))).map Grid.toRows)
private def box17503_2_gram91_run8 : Option (Grid 11) := box17503_2_gram91_run8Rows.map Grid.ofRows
private theorem box17503_2_gram91_run8_eq : (box17503_2_gram91_run0.bind (run row17503Orientation.signs 4 0x7481a04140317483)) = box17503_2_gram91_run8 := by decide +kernel

private theorem box17503_2_gram91_run : box17503_2_gram89_right.bind (run row17503Orientation.signs 12 0x7481a0414031748390839381438191a887a184a1a0818031) = box17503_2_gram91_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x7481a0414031748390839381438191a887a184a1a0818031 box17503_2_gram91_run0_eq (box17503_2_gram91_run8_eq)

private def box17503_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram91_run8 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram91_left : Option (Grid 11) := box17503_2_gram91_leftRows.map Grid.ofRows
private theorem box17503_2_gram91_left_eq : splitChild? row17503Orientation.signs box17503_2_gram91_run8 0 0 1 10 (79303983267751) false = box17503_2_gram91_left := by decide +kernel

private def box17503_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram91_run8 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram91_right : Option (Grid 11) := box17503_2_gram91_rightRows.map Grid.ofRows
private theorem box17503_2_gram91_right_eq : splitChild? row17503Orientation.signs box17503_2_gram91_run8 0 0 1 10 (79303983267751) true = box17503_2_gram91_right := by decide +kernel

private def box17503_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram91_left.bind (run row17503Orientation.signs 8 0x64a7a67474a172a190a1a371a041a98064a7718387a171a4918484a174a1))).map Grid.toRows)
private def box17503_2_gram92_run0 : Option (Grid 11) := box17503_2_gram92_run0Rows.map Grid.ofRows
private theorem box17503_2_gram92_run0_eq : (box17503_2_gram91_left.bind (run row17503Orientation.signs 8 0x64a7a67474a172a190a1a371a041a98064a7718387a171a4918484a174a1)) = box17503_2_gram92_run0 := by decide +kernel

private def box17503_2_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram92_run0.bind (run row17503Orientation.signs 7 0x64a7a67474a172a190a1a371a041))).map Grid.toRows)
private def box17503_2_gram92_run8 : Option (Grid 11) := box17503_2_gram92_run8Rows.map Grid.ofRows
private theorem box17503_2_gram92_run8_eq : (box17503_2_gram92_run0.bind (run row17503Orientation.signs 7 0x64a7a67474a172a190a1a371a041)) = box17503_2_gram92_run8 := by decide +kernel

private theorem box17503_2_gram92_run : box17503_2_gram91_left.bind (run row17503Orientation.signs 15 0x64a7a67474a172a190a1a371a041a98064a7718387a171a4918484a174a1) = box17503_2_gram92_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x64a7a67474a172a190a1a371a041a98064a7718387a171a4918484a174a1 box17503_2_gram92_run0_eq (box17503_2_gram92_run8_eq)

private def box17503_2_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram92_run8 0 0 8 10 (-182595846254939) false).map Grid.toRows)
private def box17503_2_gram92_left : Option (Grid 11) := box17503_2_gram92_leftRows.map Grid.ofRows
private theorem box17503_2_gram92_left_eq : splitChild? row17503Orientation.signs box17503_2_gram92_run8 0 0 8 10 (-182595846254939) false = box17503_2_gram92_left := by decide +kernel

private def box17503_2_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram92_run8 0 0 8 10 (-182595846254939) true).map Grid.toRows)
private def box17503_2_gram92_right : Option (Grid 11) := box17503_2_gram92_rightRows.map Grid.ofRows
private theorem box17503_2_gram92_right_eq : splitChild? row17503Orientation.signs box17503_2_gram92_run8 0 0 8 10 (-182595846254939) true = box17503_2_gram92_right := by decide +kernel

private def box17503_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram92_left.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a0a98091a842969276718397a187a184a192a190a140a1a081a980))).map Grid.toRows)
private def box17503_2_gram93_run0 : Option (Grid 11) := box17503_2_gram93_run0Rows.map Grid.ofRows
private theorem box17503_2_gram93_run0_eq : (box17503_2_gram92_left.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a0a98091a842969276718397a187a184a192a190a140a1a081a980)) = box17503_2_gram93_run0 := by decide +kernel

private def box17503_2_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram93_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a0a98091a8429692767183))).map Grid.toRows)
private def box17503_2_gram93_run8 : Option (Grid 11) := box17503_2_gram93_run8Rows.map Grid.ofRows
private theorem box17503_2_gram93_run8_eq : (box17503_2_gram93_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a0a98091a8429692767183)) = box17503_2_gram93_run8 := by decide +kernel

private def box17503_2_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram93_run8.bind (run row17503Orientation.signs 5 0x21a77296a285824397a1))).map Grid.toRows)
private def box17503_2_gram93_run16 : Option (Grid 11) := box17503_2_gram93_run16Rows.map Grid.ofRows
private theorem box17503_2_gram93_run16_eq : (box17503_2_gram93_run8.bind (run row17503Orientation.signs 5 0x21a77296a285824397a1)) = box17503_2_gram93_run16 := by decide +kernel

private theorem box17503_2_gram93_run : box17503_2_gram92_left.bind (run row17503Orientation.signs 21 0x21a77296a285824397a192a142a021a0a98091a842969276718397a187a184a192a190a140a1a081a980) = box17503_2_gram93_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a285824397a192a142a021a0a98091a842969276718397a187a184a192a190a140a1a081a980 box17503_2_gram93_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a285824397a192a142a021a0a98091a8429692767183 box17503_2_gram93_run8_eq (box17503_2_gram93_run16_eq))

def box17503_2_gram93 : Tree 11 := .close 21 0x21a77296a285824397a192a142a021a0a98091a842969276718397a187a184a192a190a140a1a081a980
private theorem box17503_2_gram93_checked : box17503_2_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram92_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram93_run (by decide +kernel)

private def box17503_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram92_right.bind (run row17503Orientation.signs 8 0x75a17296518392a1a98053a8927682a5a38553a8a38597a190a1a98051a890a1a980))).map Grid.toRows)
private def box17503_2_gram94_run0 : Option (Grid 11) := box17503_2_gram94_run0Rows.map Grid.ofRows
private theorem box17503_2_gram94_run0_eq : (box17503_2_gram92_right.bind (run row17503Orientation.signs 8 0x75a17296518392a1a98053a8927682a5a38553a8a38597a190a1a98051a890a1a980)) = box17503_2_gram94_run0 := by decide +kernel

private def box17503_2_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram94_run0.bind (run row17503Orientation.signs 8 0x75a17296518392a1a98053a8927682a5a385))).map Grid.toRows)
private def box17503_2_gram94_run8 : Option (Grid 11) := box17503_2_gram94_run8Rows.map Grid.ofRows
private theorem box17503_2_gram94_run8_eq : (box17503_2_gram94_run0.bind (run row17503Orientation.signs 8 0x75a17296518392a1a98053a8927682a5a385)) = box17503_2_gram94_run8 := by decide +kernel

private def box17503_2_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram94_run8.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_2_gram94_run16 : Option (Grid 11) := box17503_2_gram94_run16Rows.map Grid.ofRows
private theorem box17503_2_gram94_run16_eq : (box17503_2_gram94_run8.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_2_gram94_run16 := by decide +kernel

private theorem box17503_2_gram94_run : box17503_2_gram92_right.bind (run row17503Orientation.signs 17 0x75a17296518392a1a98053a8927682a5a38553a8a38597a190a1a98051a890a1a980) = box17503_2_gram94_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x75a17296518392a1a98053a8927682a5a38553a8a38597a190a1a98051a890a1a980 box17503_2_gram94_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x75a17296518392a1a98053a8927682a5a385 box17503_2_gram94_run8_eq (box17503_2_gram94_run16_eq))

private def box17503_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram94_run16 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram94_left : Option (Grid 11) := box17503_2_gram94_leftRows.map Grid.ofRows
private theorem box17503_2_gram94_left_eq : splitChild? row17503Orientation.signs box17503_2_gram94_run16 0 0 1 8 (133067410655974) false = box17503_2_gram94_left := by decide +kernel

private def box17503_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram94_run16 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram94_right : Option (Grid 11) := box17503_2_gram94_rightRows.map Grid.ofRows
private theorem box17503_2_gram94_right_eq : splitChild? row17503Orientation.signs box17503_2_gram94_run16 0 0 1 8 (133067410655974) true = box17503_2_gram94_right := by decide +kernel

private def box17503_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram94_left.bind (run row17503Orientation.signs 8 0x80929082905292a18271a25172518731a980218075a851a850a8918487a184a1a08190818031))).map Grid.toRows)
private def box17503_2_gram95_run0 : Option (Grid 11) := box17503_2_gram95_run0Rows.map Grid.ofRows
private theorem box17503_2_gram95_run0_eq : (box17503_2_gram94_left.bind (run row17503Orientation.signs 8 0x80929082905292a18271a25172518731a980218075a851a850a8918487a184a1a08190818031)) = box17503_2_gram95_run0 := by decide +kernel

private def box17503_2_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram95_run0.bind (run row17503Orientation.signs 8 0x80929082905292a18271a25172518731a980218075a8))).map Grid.toRows)
private def box17503_2_gram95_run8 : Option (Grid 11) := box17503_2_gram95_run8Rows.map Grid.ofRows
private theorem box17503_2_gram95_run8_eq : (box17503_2_gram95_run0.bind (run row17503Orientation.signs 8 0x80929082905292a18271a25172518731a980218075a8)) = box17503_2_gram95_run8 := by decide +kernel

private def box17503_2_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram95_run8.bind (run row17503Orientation.signs 3 0x809290829052))).map Grid.toRows)
private def box17503_2_gram95_run16 : Option (Grid 11) := box17503_2_gram95_run16Rows.map Grid.ofRows
private theorem box17503_2_gram95_run16_eq : (box17503_2_gram95_run8.bind (run row17503Orientation.signs 3 0x809290829052)) = box17503_2_gram95_run16 := by decide +kernel

private theorem box17503_2_gram95_run : box17503_2_gram94_left.bind (run row17503Orientation.signs 19 0x80929082905292a18271a25172518731a980218075a851a850a8918487a184a1a08190818031) = box17503_2_gram95_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80929082905292a18271a25172518731a980218075a851a850a8918487a184a1a08190818031 box17503_2_gram95_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80929082905292a18271a25172518731a980218075a8 box17503_2_gram95_run8_eq (box17503_2_gram95_run16_eq))

def box17503_2_gram95 : Tree 11 := .close 19 0x80929082905292a18271a25172518731a980218075a851a850a8918487a184a1a08190818031
private theorem box17503_2_gram95_checked : box17503_2_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram94_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram95_run (by decide +kernel)

private def box17503_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram94_right.bind (run row17503Orientation.signs 8 0xa0969076605297a170a160a1a0819081a6716571a041403151a850a861949184718387a1a9814381a0818031))).map Grid.toRows)
private def box17503_2_gram96_run0 : Option (Grid 11) := box17503_2_gram96_run0Rows.map Grid.ofRows
private theorem box17503_2_gram96_run0_eq : (box17503_2_gram94_right.bind (run row17503Orientation.signs 8 0xa0969076605297a170a160a1a0819081a6716571a041403151a850a861949184718387a1a9814381a0818031)) = box17503_2_gram96_run0 := by decide +kernel

private def box17503_2_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram96_run0.bind (run row17503Orientation.signs 8 0xa0969076605297a170a160a1a0819081a6716571a041403151a850a8))).map Grid.toRows)
private def box17503_2_gram96_run8 : Option (Grid 11) := box17503_2_gram96_run8Rows.map Grid.ofRows
private theorem box17503_2_gram96_run8_eq : (box17503_2_gram96_run0.bind (run row17503Orientation.signs 8 0xa0969076605297a170a160a1a0819081a6716571a041403151a850a8)) = box17503_2_gram96_run8 := by decide +kernel

private def box17503_2_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram96_run8.bind (run row17503Orientation.signs 6 0xa0969076605297a170a160a1))).map Grid.toRows)
private def box17503_2_gram96_run16 : Option (Grid 11) := box17503_2_gram96_run16Rows.map Grid.ofRows
private theorem box17503_2_gram96_run16_eq : (box17503_2_gram96_run8.bind (run row17503Orientation.signs 6 0xa0969076605297a170a160a1)) = box17503_2_gram96_run16 := by decide +kernel

private theorem box17503_2_gram96_run : box17503_2_gram94_right.bind (run row17503Orientation.signs 22 0xa0969076605297a170a160a1a0819081a6716571a041403151a850a861949184718387a1a9814381a0818031) = box17503_2_gram96_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa0969076605297a170a160a1a0819081a6716571a041403151a850a861949184718387a1a9814381a0818031 box17503_2_gram96_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa0969076605297a170a160a1a0819081a6716571a041403151a850a8 box17503_2_gram96_run8_eq (box17503_2_gram96_run16_eq))

def box17503_2_gram96 : Tree 11 := .close 22 0xa0969076605297a170a160a1a0819081a6716571a041403151a850a861949184718387a1a9814381a0818031
private theorem box17503_2_gram96_checked : box17503_2_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram94_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram96_run (by decide +kernel)

def box17503_2_gram94 : Tree 11 := .split 17 0x75a17296518392a1a98053a8927682a5a38553a8a38597a190a1a98051a890a1a980 1 8 (133067410655974) box17503_2_gram95 box17503_2_gram96
private theorem box17503_2_gram94_checked : box17503_2_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram92_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram94_run box17503_2_gram94_left_eq box17503_2_gram94_right_eq box17503_2_gram95_checked box17503_2_gram96_checked

def box17503_2_gram92 : Tree 11 := .split 15 0x64a7a67474a172a190a1a371a041a98064a7718387a171a4918484a174a1 8 10 (-182595846254939) box17503_2_gram93 box17503_2_gram94
private theorem box17503_2_gram92_checked : box17503_2_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram91_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram92_run box17503_2_gram92_left_eq box17503_2_gram92_right_eq box17503_2_gram93_checked box17503_2_gram94_checked

private def box17503_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram91_right.bind (run row17503Orientation.signs 8 0x40214280218082404296927682a572a1a27142a021a064a7729697a174a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081))).map Grid.toRows)
private def box17503_2_gram97_run0 : Option (Grid 11) := box17503_2_gram97_run0Rows.map Grid.ofRows
private theorem box17503_2_gram97_run0_eq : (box17503_2_gram91_right.bind (run row17503Orientation.signs 8 0x40214280218082404296927682a572a1a27142a021a064a7729697a174a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081)) = box17503_2_gram97_run0 := by decide +kernel

private def box17503_2_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram97_run0.bind (run row17503Orientation.signs 8 0x40214280218082404296927682a572a1a27142a021a064a7729697a174a1a0414031718387a192a14381a941))).map Grid.toRows)
private def box17503_2_gram97_run8 : Option (Grid 11) := box17503_2_gram97_run8Rows.map Grid.ofRows
private theorem box17503_2_gram97_run8_eq : (box17503_2_gram97_run0.bind (run row17503Orientation.signs 8 0x40214280218082404296927682a572a1a27142a021a064a7729697a174a1a0414031718387a192a14381a941)) = box17503_2_gram97_run8 := by decide +kernel

private def box17503_2_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram97_run8.bind (run row17503Orientation.signs 8 0x40214280218082404296927682a572a1a27142a021a064a7729697a1))).map Grid.toRows)
private def box17503_2_gram97_run16 : Option (Grid 11) := box17503_2_gram97_run16Rows.map Grid.ofRows
private theorem box17503_2_gram97_run16_eq : (box17503_2_gram97_run8.bind (run row17503Orientation.signs 8 0x40214280218082404296927682a572a1a27142a021a064a7729697a1)) = box17503_2_gram97_run16 := by decide +kernel

private def box17503_2_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram97_run16.bind (run row17503Orientation.signs 6 0x402142802180824042969276))).map Grid.toRows)
private def box17503_2_gram97_run24 : Option (Grid 11) := box17503_2_gram97_run24Rows.map Grid.ofRows
private theorem box17503_2_gram97_run24_eq : (box17503_2_gram97_run16.bind (run row17503Orientation.signs 6 0x402142802180824042969276)) = box17503_2_gram97_run24 := by decide +kernel

private theorem box17503_2_gram97_run : box17503_2_gram91_right.bind (run row17503Orientation.signs 30 0x40214280218082404296927682a572a1a27142a021a064a7729697a174a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081) = box17503_2_gram97_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x40214280218082404296927682a572a1a27142a021a064a7729697a174a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081 box17503_2_gram97_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x40214280218082404296927682a572a1a27142a021a064a7729697a174a1a0414031718387a192a14381a941 box17503_2_gram97_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x40214280218082404296927682a572a1a27142a021a064a7729697a1 box17503_2_gram97_run16_eq (box17503_2_gram97_run24_eq)))

def box17503_2_gram97 : Tree 11 := .close 30 0x40214280218082404296927682a572a1a27142a021a064a7729697a174a1a0414031718387a192a14381a94121a091a891a471a484a174a140a1a081
private theorem box17503_2_gram97_checked : box17503_2_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram91_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram97_run (by decide +kernel)

def box17503_2_gram91 : Tree 11 := .split 12 0x7481a0414031748390839381438191a887a184a1a0818031 1 10 (79303983267751) box17503_2_gram92 box17503_2_gram97
private theorem box17503_2_gram91_checked : box17503_2_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram89_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram91_run box17503_2_gram91_left_eq box17503_2_gram91_right_eq box17503_2_gram92_checked box17503_2_gram97_checked

def box17503_2_gram89 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram90 box17503_2_gram91
private theorem box17503_2_gram89_checked : box17503_2_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram88_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram89_run box17503_2_gram89_left_eq box17503_2_gram89_right_eq box17503_2_gram90_checked box17503_2_gram91_checked

private def box17503_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram88_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_2_gram98_run0 : Option (Grid 11) := box17503_2_gram98_run0Rows.map Grid.ofRows
private theorem box17503_2_gram98_run0_eq : (box17503_2_gram88_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_2_gram98_run0 := by decide +kernel

private theorem box17503_2_gram98_run : box17503_2_gram88_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_2_gram98_run0 :=
  box17503_2_gram98_run0_eq

private def box17503_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram98_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram98_left : Option (Grid 11) := box17503_2_gram98_leftRows.map Grid.ofRows
private theorem box17503_2_gram98_left_eq : splitChild? row17503Orientation.signs box17503_2_gram98_run0 0 0 1 8 (120579426961502) false = box17503_2_gram98_left := by decide +kernel

private def box17503_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram98_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram98_right : Option (Grid 11) := box17503_2_gram98_rightRows.map Grid.ofRows
private theorem box17503_2_gram98_right_eq : splitChild? row17503Orientation.signs box17503_2_gram98_run0 0 0 1 8 (120579426961502) true = box17503_2_gram98_right := by decide +kernel

private def box17503_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram98_left.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1a38143814281823184a0a980a31042103210a0814081a041218084a140818031))).map Grid.toRows)
private def box17503_2_gram99_run0 : Option (Grid 11) := box17503_2_gram99_run0Rows.map Grid.ofRows
private theorem box17503_2_gram99_run0_eq : (box17503_2_gram98_left.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1a38143814281823184a0a980a31042103210a0814081a041218084a140818031)) = box17503_2_gram99_run0 := by decide +kernel

private def box17503_2_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram99_run0.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1a38143814281823184a0a980a3104210))).map Grid.toRows)
private def box17503_2_gram99_run8 : Option (Grid 11) := box17503_2_gram99_run8Rows.map Grid.ofRows
private theorem box17503_2_gram99_run8_eq : (box17503_2_gram99_run0.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1a38143814281823184a0a980a3104210)) = box17503_2_gram99_run8 := by decide +kernel

private def box17503_2_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram99_run8.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1))).map Grid.toRows)
private def box17503_2_gram99_run16 : Option (Grid 11) := box17503_2_gram99_run16Rows.map Grid.ofRows
private theorem box17503_2_gram99_run16_eq : (box17503_2_gram99_run8.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1)) = box17503_2_gram99_run16 := by decide +kernel

private def box17503_2_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram99_run16.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976272a19281328182a0a280))).map Grid.toRows)
private def box17503_2_gram99_run24 : Option (Grid 11) := box17503_2_gram99_run24Rows.map Grid.ofRows
private theorem box17503_2_gram99_run24_eq : (box17503_2_gram99_run16.bind (run row17503Orientation.signs 8 0x42969276645354a265826372976272a19281328182a0a280)) = box17503_2_gram99_run24 := by decide +kernel

private def box17503_2_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram99_run24.bind (run row17503Orientation.signs 4 0x42969276645354a2))).map Grid.toRows)
private def box17503_2_gram99_run32 : Option (Grid 11) := box17503_2_gram99_run32Rows.map Grid.ofRows
private theorem box17503_2_gram99_run32_eq : (box17503_2_gram99_run24.bind (run row17503Orientation.signs 4 0x42969276645354a2)) = box17503_2_gram99_run32 := by decide +kernel

private theorem box17503_2_gram99_run : box17503_2_gram98_left.bind (run row17503Orientation.signs 36 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1a38143814281823184a0a980a31042103210a0814081a041218084a140818031) = box17503_2_gram99_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1a38143814281823184a0a980a31042103210a0814081a041218084a140818031 box17503_2_gram99_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1a38143814281823184a0a980a3104210 box17503_2_gram99_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1 box17503_2_gram99_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x42969276645354a265826372976272a19281328182a0a280 box17503_2_gram99_run24_eq (box17503_2_gram99_run32_eq))))

def box17503_2_gram99 : Tree 11 := .close 36 0x42969276645354a265826372976272a19281328182a0a2804280218053a882a5a28592a4918482a1a38143814281823184a0a980a31042103210a0814081a041218084a140818031
private theorem box17503_2_gram99_checked : box17503_2_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram98_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram99_run (by decide +kernel)

private def box17503_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram98_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram100_run0 : Option (Grid 11) := box17503_2_gram100_run0Rows.map Grid.ofRows
private theorem box17503_2_gram100_run0_eq : (box17503_2_gram98_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram100_run0 := by decide +kernel

private theorem box17503_2_gram100_run : box17503_2_gram98_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram100_run0 :=
  box17503_2_gram100_run0_eq

private def box17503_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram100_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram100_left : Option (Grid 11) := box17503_2_gram100_leftRows.map Grid.ofRows
private theorem box17503_2_gram100_left_eq : splitChild? row17503Orientation.signs box17503_2_gram100_run0 0 0 1 10 (79303983267751) false = box17503_2_gram100_left := by decide +kernel

private def box17503_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram100_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram100_right : Option (Grid 11) := box17503_2_gram100_rightRows.map Grid.ofRows
private theorem box17503_2_gram100_right_eq : splitChild? row17503Orientation.signs box17503_2_gram100_run0 0 0 1 10 (79303983267751) true = box17503_2_gram100_right := by decide +kernel

private def box17503_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram100_left.bind (run row17503Orientation.signs 8 0x745375a154a1512053a850a8a381a081a341a041908393814381408151a8918484a1a371))).map Grid.toRows)
private def box17503_2_gram101_run0 : Option (Grid 11) := box17503_2_gram101_run0Rows.map Grid.ofRows
private theorem box17503_2_gram101_run0_eq : (box17503_2_gram100_left.bind (run row17503Orientation.signs 8 0x745375a154a1512053a850a8a381a081a341a041908393814381408151a8918484a1a371)) = box17503_2_gram101_run0 := by decide +kernel

private def box17503_2_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram101_run0.bind (run row17503Orientation.signs 8 0x745375a154a1512053a850a8a381a081a341a041))).map Grid.toRows)
private def box17503_2_gram101_run8 : Option (Grid 11) := box17503_2_gram101_run8Rows.map Grid.ofRows
private theorem box17503_2_gram101_run8_eq : (box17503_2_gram101_run0.bind (run row17503Orientation.signs 8 0x745375a154a1512053a850a8a381a081a341a041)) = box17503_2_gram101_run8 := by decide +kernel

private def box17503_2_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram101_run8.bind (run row17503Orientation.signs 2 0x745375a1))).map Grid.toRows)
private def box17503_2_gram101_run16 : Option (Grid 11) := box17503_2_gram101_run16Rows.map Grid.ofRows
private theorem box17503_2_gram101_run16_eq : (box17503_2_gram101_run8.bind (run row17503Orientation.signs 2 0x745375a1)) = box17503_2_gram101_run16 := by decide +kernel

private theorem box17503_2_gram101_run : box17503_2_gram100_left.bind (run row17503Orientation.signs 18 0x745375a154a1512053a850a8a381a081a341a041908393814381408151a8918484a1a371) = box17503_2_gram101_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x745375a154a1512053a850a8a381a081a341a041908393814381408151a8918484a1a371 box17503_2_gram101_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x745375a154a1512053a850a8a381a081a341a041 box17503_2_gram101_run8_eq (box17503_2_gram101_run16_eq))

private def box17503_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram101_run16 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram101_left : Option (Grid 11) := box17503_2_gram101_leftRows.map Grid.ofRows
private theorem box17503_2_gram101_left_eq : splitChild? row17503Orientation.signs box17503_2_gram101_run16 0 0 8 10 (-156772880508143) false = box17503_2_gram101_left := by decide +kernel

private def box17503_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram101_run16 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram101_right : Option (Grid 11) := box17503_2_gram101_rightRows.map Grid.ofRows
private theorem box17503_2_gram101_right_eq : splitChild? row17503Orientation.signs box17503_2_gram101_run16 0 0 8 10 (-156772880508143) true = box17503_2_gram101_right := by decide +kernel

private def box17503_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram101_left.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a490839062605275a174a154a17481938121a0512051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_2_gram102_run0 : Option (Grid 11) := box17503_2_gram102_run0Rows.map Grid.ofRows
private theorem box17503_2_gram102_run0_eq : (box17503_2_gram101_left.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a490839062605275a174a154a17481938121a0512051a850a8918484a140a1a081)) = box17503_2_gram102_run0 := by decide +kernel

private def box17503_2_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram102_run0.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a490839062605275a174a154a174819381))).map Grid.toRows)
private def box17503_2_gram102_run8 : Option (Grid 11) := box17503_2_gram102_run8Rows.map Grid.ofRows
private theorem box17503_2_gram102_run8_eq : (box17503_2_gram102_run0.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a490839062605275a174a154a174819381)) = box17503_2_gram102_run8 := by decide +kernel

private def box17503_2_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram102_run8.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a4))).map Grid.toRows)
private def box17503_2_gram102_run16 : Option (Grid 11) := box17503_2_gram102_run16Rows.map Grid.ofRows
private theorem box17503_2_gram102_run16_eq : (box17503_2_gram102_run8.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a4)) = box17503_2_gram102_run16 := by decide +kernel

private def box17503_2_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram102_run16.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94296927682a597a1))).map Grid.toRows)
private def box17503_2_gram102_run24 : Option (Grid 11) := box17503_2_gram102_run24Rows.map Grid.ofRows
private theorem box17503_2_gram102_run24_eq : (box17503_2_gram102_run16.bind (run row17503Orientation.signs 8 0x813232818231218082402130321021a94296927682a597a1)) = box17503_2_gram102_run24 := by decide +kernel

private def box17503_2_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram102_run24.bind (run row17503Orientation.signs 4 0x8132328182312180))).map Grid.toRows)
private def box17503_2_gram102_run32 : Option (Grid 11) := box17503_2_gram102_run32Rows.map Grid.ofRows
private theorem box17503_2_gram102_run32_eq : (box17503_2_gram102_run24.bind (run row17503Orientation.signs 4 0x8132328182312180)) = box17503_2_gram102_run32 := by decide +kernel

private theorem box17503_2_gram102_run : box17503_2_gram101_left.bind (run row17503Orientation.signs 36 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a490839062605275a174a154a17481938121a0512051a850a8918484a140a1a081) = box17503_2_gram102_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a490839062605275a174a154a17481938121a0512051a850a8918484a140a1a081 box17503_2_gram102_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a490839062605275a174a154a174819381 box17503_2_gram102_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a4 box17503_2_gram102_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x813232818231218082402130321021a94296927682a597a1 box17503_2_gram102_run24_eq (box17503_2_gram102_run32_eq))))

def box17503_2_gram102 : Tree 11 := .close 36 0x813232818231218082402130321021a94296927682a597a192a1a25172514251a980648051a871a490839062605275a174a154a17481938121a0512051a850a8918484a140a1a081
private theorem box17503_2_gram102_checked : box17503_2_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram101_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram102_run (by decide +kernel)

private def box17503_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram101_right.bind (run row17503Orientation.signs 8 0x8132328121802130321021a9927697a172a1a251a980215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_2_gram103_run0 : Option (Grid 11) := box17503_2_gram103_run0Rows.map Grid.ofRows
private theorem box17503_2_gram103_run0_eq : (box17503_2_gram101_right.bind (run row17503Orientation.signs 8 0x8132328121802130321021a9927697a172a1a251a980215051a850a8918484a1a081)) = box17503_2_gram103_run0 := by decide +kernel

private def box17503_2_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram103_run0.bind (run row17503Orientation.signs 8 0x8132328121802130321021a9927697a172a1))).map Grid.toRows)
private def box17503_2_gram103_run8 : Option (Grid 11) := box17503_2_gram103_run8Rows.map Grid.ofRows
private theorem box17503_2_gram103_run8_eq : (box17503_2_gram103_run0.bind (run row17503Orientation.signs 8 0x8132328121802130321021a9927697a172a1)) = box17503_2_gram103_run8 := by decide +kernel

private def box17503_2_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram103_run8.bind (run row17503Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17503_2_gram103_run16 : Option (Grid 11) := box17503_2_gram103_run16Rows.map Grid.ofRows
private theorem box17503_2_gram103_run16_eq : (box17503_2_gram103_run8.bind (run row17503Orientation.signs 1 0x8132)) = box17503_2_gram103_run16 := by decide +kernel

private theorem box17503_2_gram103_run : box17503_2_gram101_right.bind (run row17503Orientation.signs 17 0x8132328121802130321021a9927697a172a1a251a980215051a850a8918484a1a081) = box17503_2_gram103_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8132328121802130321021a9927697a172a1a251a980215051a850a8918484a1a081 box17503_2_gram103_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8132328121802130321021a9927697a172a1 box17503_2_gram103_run8_eq (box17503_2_gram103_run16_eq))

def box17503_2_gram103 : Tree 11 := .close 17 0x8132328121802130321021a9927697a172a1a251a980215051a850a8918484a1a081
private theorem box17503_2_gram103_checked : box17503_2_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram101_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram103_run (by decide +kernel)

def box17503_2_gram101 : Tree 11 := .split 18 0x745375a154a1512053a850a8a381a081a341a041908393814381408151a8918484a1a371 8 10 (-156772880508143) box17503_2_gram102 box17503_2_gram103
private theorem box17503_2_gram101_checked : box17503_2_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram100_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram101_run box17503_2_gram101_left_eq box17503_2_gram101_right_eq box17503_2_gram102_checked box17503_2_gram103_checked

private def box17503_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram100_right.bind (run row17503Orientation.signs 8 0x75a1a385438175a851a891a451a487a184a1))).map Grid.toRows)
private def box17503_2_gram104_run0 : Option (Grid 11) := box17503_2_gram104_run0Rows.map Grid.ofRows
private theorem box17503_2_gram104_run0_eq : (box17503_2_gram100_right.bind (run row17503Orientation.signs 8 0x75a1a385438175a851a891a451a487a184a1)) = box17503_2_gram104_run0 := by decide +kernel

private def box17503_2_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram104_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_2_gram104_run8 : Option (Grid 11) := box17503_2_gram104_run8Rows.map Grid.ofRows
private theorem box17503_2_gram104_run8_eq : (box17503_2_gram104_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_2_gram104_run8 := by decide +kernel

private theorem box17503_2_gram104_run : box17503_2_gram100_right.bind (run row17503Orientation.signs 9 0x75a1a385438175a851a891a451a487a184a1) = box17503_2_gram104_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a1a385438175a851a891a451a487a184a1 box17503_2_gram104_run0_eq (box17503_2_gram104_run8_eq)

private def box17503_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram104_run8 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram104_left : Option (Grid 11) := box17503_2_gram104_leftRows.map Grid.ofRows
private theorem box17503_2_gram104_left_eq : splitChild? row17503Orientation.signs box17503_2_gram104_run8 0 0 8 10 (-156772880508143) false = box17503_2_gram104_left := by decide +kernel

private def box17503_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram104_run8 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram104_right : Option (Grid 11) := box17503_2_gram104_rightRows.map Grid.ofRows
private theorem box17503_2_gram104_right_eq : splitChild? row17503Orientation.signs box17503_2_gram104_run8 0 0 8 10 (-156772880508143) true = box17503_2_gram104_right := by decide +kernel

private def box17503_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram104_left.bind (run row17503Orientation.signs 8 0xa38553a864a774a171a474a17481748387a184a1))).map Grid.toRows)
private def box17503_2_gram105_run0 : Option (Grid 11) := box17503_2_gram105_run0Rows.map Grid.ofRows
private theorem box17503_2_gram105_run0_eq : (box17503_2_gram104_left.bind (run row17503Orientation.signs 8 0xa38553a864a774a171a474a17481748387a184a1)) = box17503_2_gram105_run0 := by decide +kernel

private def box17503_2_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram105_run0.bind (run row17503Orientation.signs 2 0xa38553a8))).map Grid.toRows)
private def box17503_2_gram105_run8 : Option (Grid 11) := box17503_2_gram105_run8Rows.map Grid.ofRows
private theorem box17503_2_gram105_run8_eq : (box17503_2_gram105_run0.bind (run row17503Orientation.signs 2 0xa38553a8)) = box17503_2_gram105_run8 := by decide +kernel

private theorem box17503_2_gram105_run : box17503_2_gram104_left.bind (run row17503Orientation.signs 10 0xa38553a864a774a171a474a17481748387a184a1) = box17503_2_gram105_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa38553a864a774a171a474a17481748387a184a1 box17503_2_gram105_run0_eq (box17503_2_gram105_run8_eq)

private def box17503_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram105_run8 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram105_left : Option (Grid 11) := box17503_2_gram105_leftRows.map Grid.ofRows
private theorem box17503_2_gram105_left_eq : splitChild? row17503Orientation.signs box17503_2_gram105_run8 0 0 1 8 (133067410655974) false = box17503_2_gram105_left := by decide +kernel

private def box17503_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram105_run8 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram105_right : Option (Grid 11) := box17503_2_gram105_rightRows.map Grid.ofRows
private theorem box17503_2_gram105_right_eq : splitChild? row17503Orientation.signs box17503_2_gram105_run8 0 0 1 8 (133067410655974) true = box17503_2_gram105_right := by decide +kernel

private def box17503_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram105_left.bind (run row17503Orientation.signs 8 0x927692a197817281a2518731218051a85187918487a1a9818031))).map Grid.toRows)
private def box17503_2_gram106_run0 : Option (Grid 11) := box17503_2_gram106_run0Rows.map Grid.ofRows
private theorem box17503_2_gram106_run0_eq : (box17503_2_gram105_left.bind (run row17503Orientation.signs 8 0x927692a197817281a2518731218051a85187918487a1a9818031)) = box17503_2_gram106_run0 := by decide +kernel

private def box17503_2_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram106_run0.bind (run row17503Orientation.signs 5 0x927692a197817281a251))).map Grid.toRows)
private def box17503_2_gram106_run8 : Option (Grid 11) := box17503_2_gram106_run8Rows.map Grid.ofRows
private theorem box17503_2_gram106_run8_eq : (box17503_2_gram106_run0.bind (run row17503Orientation.signs 5 0x927692a197817281a251)) = box17503_2_gram106_run8 := by decide +kernel

private theorem box17503_2_gram106_run : box17503_2_gram105_left.bind (run row17503Orientation.signs 13 0x927692a197817281a2518731218051a85187918487a1a9818031) = box17503_2_gram106_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927692a197817281a2518731218051a85187918487a1a9818031 box17503_2_gram106_run0_eq (box17503_2_gram106_run8_eq)

def box17503_2_gram106 : Tree 11 := .close 13 0x927692a197817281a2518731218051a85187918487a1a9818031
private theorem box17503_2_gram106_checked : box17503_2_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram105_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram106_run (by decide +kernel)

private def box17503_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram105_right.bind (run row17503Orientation.signs 8 0x9281827187312180824072964296927687a397a192a172a140a1a081a371a94142a021a091847183a08387a184a1a381a08140818031))).map Grid.toRows)
private def box17503_2_gram107_run0 : Option (Grid 11) := box17503_2_gram107_run0Rows.map Grid.ofRows
private theorem box17503_2_gram107_run0_eq : (box17503_2_gram105_right.bind (run row17503Orientation.signs 8 0x9281827187312180824072964296927687a397a192a172a140a1a081a371a94142a021a091847183a08387a184a1a381a08140818031)) = box17503_2_gram107_run0 := by decide +kernel

private def box17503_2_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram107_run0.bind (run row17503Orientation.signs 8 0x9281827187312180824072964296927687a397a192a172a140a1a081a371a94142a021a09184))).map Grid.toRows)
private def box17503_2_gram107_run8 : Option (Grid 11) := box17503_2_gram107_run8Rows.map Grid.ofRows
private theorem box17503_2_gram107_run8_eq : (box17503_2_gram107_run0.bind (run row17503Orientation.signs 8 0x9281827187312180824072964296927687a397a192a172a140a1a081a371a94142a021a09184)) = box17503_2_gram107_run8 := by decide +kernel

private def box17503_2_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram107_run8.bind (run row17503Orientation.signs 8 0x9281827187312180824072964296927687a397a192a1))).map Grid.toRows)
private def box17503_2_gram107_run16 : Option (Grid 11) := box17503_2_gram107_run16Rows.map Grid.ofRows
private theorem box17503_2_gram107_run16_eq : (box17503_2_gram107_run8.bind (run row17503Orientation.signs 8 0x9281827187312180824072964296927687a397a192a1)) = box17503_2_gram107_run16 := by decide +kernel

private def box17503_2_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram107_run16.bind (run row17503Orientation.signs 3 0x928182718731))).map Grid.toRows)
private def box17503_2_gram107_run24 : Option (Grid 11) := box17503_2_gram107_run24Rows.map Grid.ofRows
private theorem box17503_2_gram107_run24_eq : (box17503_2_gram107_run16.bind (run row17503Orientation.signs 3 0x928182718731)) = box17503_2_gram107_run24 := by decide +kernel

private theorem box17503_2_gram107_run : box17503_2_gram105_right.bind (run row17503Orientation.signs 27 0x9281827187312180824072964296927687a397a192a172a140a1a081a371a94142a021a091847183a08387a184a1a381a08140818031) = box17503_2_gram107_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9281827187312180824072964296927687a397a192a172a140a1a081a371a94142a021a091847183a08387a184a1a381a08140818031 box17503_2_gram107_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9281827187312180824072964296927687a397a192a172a140a1a081a371a94142a021a09184 box17503_2_gram107_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9281827187312180824072964296927687a397a192a1 box17503_2_gram107_run16_eq (box17503_2_gram107_run24_eq)))

def box17503_2_gram107 : Tree 11 := .close 27 0x9281827187312180824072964296927687a397a192a172a140a1a081a371a94142a021a091847183a08387a184a1a381a08140818031
private theorem box17503_2_gram107_checked : box17503_2_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram105_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram107_run (by decide +kernel)

def box17503_2_gram105 : Tree 11 := .split 10 0xa38553a864a774a171a474a17481748387a184a1 1 8 (133067410655974) box17503_2_gram106 box17503_2_gram107
private theorem box17503_2_gram105_checked : box17503_2_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram105_run box17503_2_gram105_left_eq box17503_2_gram105_right_eq box17503_2_gram106_checked box17503_2_gram107_checked

private def box17503_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram104_right.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251215051a850a851839083745354a140a19381a081a03153a851a8918484a1a381))).map Grid.toRows)
private def box17503_2_gram108_run0 : Option (Grid 11) := box17503_2_gram108_run0Rows.map Grid.ofRows
private theorem box17503_2_gram108_run0_eq : (box17503_2_gram104_right.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251215051a850a851839083745354a140a19381a081a03153a851a8918484a1a381)) = box17503_2_gram108_run0 := by decide +kernel

private def box17503_2_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram108_run0.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251215051a850a851839083745354a140a1))).map Grid.toRows)
private def box17503_2_gram108_run8 : Option (Grid 11) := box17503_2_gram108_run8Rows.map Grid.ofRows
private theorem box17503_2_gram108_run8_eq : (box17503_2_gram108_run0.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251215051a850a851839083745354a140a1)) = box17503_2_gram108_run8 := by decide +kernel

private def box17503_2_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram108_run8.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251))).map Grid.toRows)
private def box17503_2_gram108_run16 : Option (Grid 11) := box17503_2_gram108_run16Rows.map Grid.ofRows
private theorem box17503_2_gram108_run16_eq : (box17503_2_gram108_run8.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251)) = box17503_2_gram108_run16 := by decide +kernel

private def box17503_2_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram108_run16.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a7))).map Grid.toRows)
private def box17503_2_gram108_run24 : Option (Grid 11) := box17503_2_gram108_run24Rows.map Grid.ofRows
private theorem box17503_2_gram108_run24_eq : (box17503_2_gram108_run16.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a7)) = box17503_2_gram108_run24 := by decide +kernel

private def box17503_2_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram108_run24.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a1))).map Grid.toRows)
private def box17503_2_gram108_run32 : Option (Grid 11) := box17503_2_gram108_run32Rows.map Grid.ofRows
private theorem box17503_2_gram108_run32_eq : (box17503_2_gram108_run24.bind (run row17503Orientation.signs 8 0x924142802180824021a94296927682a597a474a192a1)) = box17503_2_gram108_run32 := by decide +kernel

private def box17503_2_gram108_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram108_run32.bind (run row17503Orientation.signs 3 0x924142802180))).map Grid.toRows)
private def box17503_2_gram108_run40 : Option (Grid 11) := box17503_2_gram108_run40Rows.map Grid.ofRows
private theorem box17503_2_gram108_run40_eq : (box17503_2_gram108_run32.bind (run row17503Orientation.signs 3 0x924142802180)) = box17503_2_gram108_run40 := by decide +kernel

private theorem box17503_2_gram108_run : box17503_2_gram104_right.bind (run row17503Orientation.signs 43 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251215051a850a851839083745354a140a19381a081a03153a851a8918484a1a381) = box17503_2_gram108_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251215051a850a851839083745354a140a19381a081a03153a851a8918484a1a381 box17503_2_gram108_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251215051a850a851839083745354a140a1 box17503_2_gram108_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251 box17503_2_gram108_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a7 box17503_2_gram108_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x924142802180824021a94296927682a597a474a192a1 box17503_2_gram108_run32_eq (box17503_2_gram108_run40_eq)))))

def box17503_2_gram108 : Tree 11 := .close 43 0x924142802180824021a94296927682a597a474a192a142a1a2517251425121a0a980648064a771a49062605275a174a154a17481a251215051a850a851839083745354a140a19381a081a03153a851a8918484a1a381
private theorem box17503_2_gram108_checked : box17503_2_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram104_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram108_run (by decide +kernel)

def box17503_2_gram104 : Tree 11 := .split 9 0x75a1a385438175a851a891a451a487a184a1 8 10 (-156772880508143) box17503_2_gram105 box17503_2_gram108
private theorem box17503_2_gram104_checked : box17503_2_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram100_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram104_run box17503_2_gram104_left_eq box17503_2_gram104_right_eq box17503_2_gram105_checked box17503_2_gram108_checked

def box17503_2_gram100 : Tree 11 := .split 1 0x8031 1 10 (79303983267751) box17503_2_gram101 box17503_2_gram104
private theorem box17503_2_gram100_checked : box17503_2_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram98_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram100_run box17503_2_gram100_left_eq box17503_2_gram100_right_eq box17503_2_gram101_checked box17503_2_gram104_checked

def box17503_2_gram98 : Tree 11 := .split 1 0x75a8 1 8 (120579426961502) box17503_2_gram99 box17503_2_gram100
private theorem box17503_2_gram98_checked : box17503_2_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram88_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram98_run box17503_2_gram98_left_eq box17503_2_gram98_right_eq box17503_2_gram99_checked box17503_2_gram100_checked

def box17503_2_gram88 : Tree 11 := .split 0 0x0 8 10 (-169684363381541) box17503_2_gram89 box17503_2_gram98
private theorem box17503_2_gram88_checked : box17503_2_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram76_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram88_run box17503_2_gram88_left_eq box17503_2_gram88_right_eq box17503_2_gram89_checked box17503_2_gram98_checked

def box17503_2_gram76 : Tree 11 := .split 1 0x4081 1 10 (66392500394353) box17503_2_gram77 box17503_2_gram88
theorem box17503_2_gram76_checked : box17503_2_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram75_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram76_run box17503_2_gram76_left_eq box17503_2_gram76_right_eq box17503_2_gram77_checked box17503_2_gram88_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
