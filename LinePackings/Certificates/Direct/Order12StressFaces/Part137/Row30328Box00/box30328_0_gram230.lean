module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram178_right.bind (run row30328Orientation.signs 8 0xa8b7a6b7a3b787b5ba7575a665b765a7))).map Grid.toRows)
private def box30328_0_gram230_run0 : Option (Grid 12) := box30328_0_gram230_run0Rows.map Grid.ofRows
private theorem box30328_0_gram230_run0_eq : (box30328_0_gram178_right.bind (run row30328Orientation.signs 8 0xa8b7a6b7a3b787b5ba7575a665b765a7)) = box30328_0_gram230_run0 := by decide +kernel

private theorem box30328_0_gram230_run : box30328_0_gram178_right.bind (run row30328Orientation.signs 8 0xa8b7a6b7a3b787b5ba7575a665b765a7) = box30328_0_gram230_run0 :=
  box30328_0_gram230_run0_eq

private def box30328_0_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram230_run0 0 0 0 5 (156381920337462) false).map Grid.toRows)
private def box30328_0_gram230_left : Option (Grid 12) := box30328_0_gram230_leftRows.map Grid.ofRows
private theorem box30328_0_gram230_left_eq : splitChild? row30328Orientation.signs box30328_0_gram230_run0 0 0 0 5 (156381920337462) false = box30328_0_gram230_left := by decide +kernel

private def box30328_0_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram230_run0 0 0 0 5 (156381920337462) true).map Grid.toRows)
private def box30328_0_gram230_right : Option (Grid 12) := box30328_0_gram230_rightRows.map Grid.ofRows
private theorem box30328_0_gram230_right_eq : splitChild? row30328Orientation.signs box30328_0_gram230_run0 0 0 0 5 (156381920337462) true = box30328_0_gram230_right := by decide +kernel

private def box30328_0_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram230_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_0_gram231_run0 : Option (Grid 12) := box30328_0_gram231_run0Rows.map Grid.ofRows
private theorem box30328_0_gram231_run0_eq : (box30328_0_gram230_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_0_gram231_run0 := by decide +kernel

private theorem box30328_0_gram231_run : box30328_0_gram230_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_0_gram231_run0 :=
  box30328_0_gram231_run0_eq

private def box30328_0_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram231_run0 0 0 0 7 (156381920337462) false).map Grid.toRows)
private def box30328_0_gram231_left : Option (Grid 12) := box30328_0_gram231_leftRows.map Grid.ofRows
private theorem box30328_0_gram231_left_eq : splitChild? row30328Orientation.signs box30328_0_gram231_run0 0 0 0 7 (156381920337462) false = box30328_0_gram231_left := by decide +kernel

private def box30328_0_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram231_run0 0 0 0 7 (156381920337462) true).map Grid.toRows)
private def box30328_0_gram231_right : Option (Grid 12) := box30328_0_gram231_rightRows.map Grid.ofRows
private theorem box30328_0_gram231_right_eq : splitChild? row30328Orientation.signs box30328_0_gram231_run0 0 0 0 7 (156381920337462) true = box30328_0_gram231_right := by decide +kernel

private def box30328_0_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram231_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_0_gram232_run0 : Option (Grid 12) := box30328_0_gram232_run0Rows.map Grid.ofRows
private theorem box30328_0_gram232_run0_eq : (box30328_0_gram231_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_0_gram232_run0 := by decide +kernel

private theorem box30328_0_gram232_run : box30328_0_gram231_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_0_gram232_run0 :=
  box30328_0_gram232_run0_eq

private def box30328_0_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram232_run0 0 0 5 7 (-68524970229673) false).map Grid.toRows)
private def box30328_0_gram232_left : Option (Grid 12) := box30328_0_gram232_leftRows.map Grid.ofRows
private theorem box30328_0_gram232_left_eq : splitChild? row30328Orientation.signs box30328_0_gram232_run0 0 0 5 7 (-68524970229673) false = box30328_0_gram232_left := by decide +kernel

private def box30328_0_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram232_run0 0 0 5 7 (-68524970229673) true).map Grid.toRows)
private def box30328_0_gram232_right : Option (Grid 12) := box30328_0_gram232_rightRows.map Grid.ofRows
private theorem box30328_0_gram232_right_eq : splitChild? row30328Orientation.signs box30328_0_gram232_run0 0 0 5 7 (-68524970229673) true = box30328_0_gram232_right := by decide +kernel

private def box30328_0_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram232_left.bind (run row30328Orientation.signs 8 0xb2a6a6b58073605265b7b3a787b5ba75))).map Grid.toRows)
private def box30328_0_gram233_run0 : Option (Grid 12) := box30328_0_gram233_run0Rows.map Grid.ofRows
private theorem box30328_0_gram233_run0_eq : (box30328_0_gram232_left.bind (run row30328Orientation.signs 8 0xb2a6a6b58073605265b7b3a787b5ba75)) = box30328_0_gram233_run0 := by decide +kernel

private theorem box30328_0_gram233_run : box30328_0_gram232_left.bind (run row30328Orientation.signs 8 0xb2a6a6b58073605265b7b3a787b5ba75) = box30328_0_gram233_run0 :=
  box30328_0_gram233_run0_eq

private def box30328_0_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram233_run0 0 0 0 5 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram233_left : Option (Grid 12) := box30328_0_gram233_leftRows.map Grid.ofRows
private theorem box30328_0_gram233_left_eq : splitChild? row30328Orientation.signs box30328_0_gram233_run0 0 0 0 5 (132586579960203) false = box30328_0_gram233_left := by decide +kernel

private def box30328_0_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram233_run0 0 0 0 5 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram233_right : Option (Grid 12) := box30328_0_gram233_rightRows.map Grid.ofRows
private theorem box30328_0_gram233_right_eq : splitChild? row30328Orientation.signs box30328_0_gram233_run0 0 0 0 5 (132586579960203) true = box30328_0_gram233_right := by decide +kernel

private def box30328_0_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram233_left.bind (run row30328Orientation.signs 8 0x80b6b0838073b0526052658087508650))).map Grid.toRows)
private def box30328_0_gram234_run0 : Option (Grid 12) := box30328_0_gram234_run0Rows.map Grid.ofRows
private theorem box30328_0_gram234_run0_eq : (box30328_0_gram233_left.bind (run row30328Orientation.signs 8 0x80b6b0838073b0526052658087508650)) = box30328_0_gram234_run0 := by decide +kernel

private theorem box30328_0_gram234_run : box30328_0_gram233_left.bind (run row30328Orientation.signs 8 0x80b6b0838073b0526052658087508650) = box30328_0_gram234_run0 :=
  box30328_0_gram234_run0_eq

def box30328_0_gram234 : Tree 12 := .close 8 0x80b6b0838073b0526052658087508650
private theorem box30328_0_gram234_checked : box30328_0_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram234_run (by decide +kernel)

private def box30328_0_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram233_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150))).map Grid.toRows)
private def box30328_0_gram235_run0 : Option (Grid 12) := box30328_0_gram235_run0Rows.map Grid.ofRows
private theorem box30328_0_gram235_run0_eq : (box30328_0_gram233_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150)) = box30328_0_gram235_run0 := by decide +kernel

private theorem box30328_0_gram235_run : box30328_0_gram233_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150) = box30328_0_gram235_run0 :=
  box30328_0_gram235_run0_eq

def box30328_0_gram235 : Tree 12 := .close 9 0x807380528760821082b66052865081502150
private theorem box30328_0_gram235_checked : box30328_0_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram235_run (by decide +kernel)

def box30328_0_gram233 : Tree 12 := .split 8 0xb2a6a6b58073605265b7b3a787b5ba75 0 5 (132586579960203) box30328_0_gram234 box30328_0_gram235
private theorem box30328_0_gram233_checked : box30328_0_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram233_run box30328_0_gram233_left_eq box30328_0_gram233_right_eq box30328_0_gram234_checked box30328_0_gram235_checked

private def box30328_0_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram232_right.bind (run row30328Orientation.signs 10 0x80a6a076a6b5a085ba75a8758073605265708750))).map Grid.toRows)
private def box30328_0_gram236_run0 : Option (Grid 12) := box30328_0_gram236_run0Rows.map Grid.ofRows
private theorem box30328_0_gram236_run0_eq : (box30328_0_gram232_right.bind (run row30328Orientation.signs 10 0x80a6a076a6b5a085ba75a8758073605265708750)) = box30328_0_gram236_run0 := by decide +kernel

private theorem box30328_0_gram236_run : box30328_0_gram232_right.bind (run row30328Orientation.signs 10 0x80a6a076a6b5a085ba75a8758073605265708750) = box30328_0_gram236_run0 :=
  box30328_0_gram236_run0_eq

def box30328_0_gram236 : Tree 12 := .close 10 0x80a6a076a6b5a085ba75a8758073605265708750
private theorem box30328_0_gram236_checked : box30328_0_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram236_run (by decide +kernel)

def box30328_0_gram232 : Tree 12 := .split 1 0x8073 5 7 (-68524970229673) box30328_0_gram233 box30328_0_gram236
private theorem box30328_0_gram232_checked : box30328_0_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram232_run box30328_0_gram232_left_eq box30328_0_gram232_right_eq box30328_0_gram233_checked box30328_0_gram236_checked

private def box30328_0_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram231_right.bind (run row30328Orientation.signs 5 0x72a68073873080737230))).map Grid.toRows)
private def box30328_0_gram237_run0 : Option (Grid 12) := box30328_0_gram237_run0Rows.map Grid.ofRows
private theorem box30328_0_gram237_run0_eq : (box30328_0_gram231_right.bind (run row30328Orientation.signs 5 0x72a68073873080737230)) = box30328_0_gram237_run0 := by decide +kernel

private theorem box30328_0_gram237_run : box30328_0_gram231_right.bind (run row30328Orientation.signs 5 0x72a68073873080737230) = box30328_0_gram237_run0 :=
  box30328_0_gram237_run0_eq

private def box30328_0_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram237_run0 0 0 5 7 (-68524970229673) false).map Grid.toRows)
private def box30328_0_gram237_left : Option (Grid 12) := box30328_0_gram237_leftRows.map Grid.ofRows
private theorem box30328_0_gram237_left_eq : splitChild? row30328Orientation.signs box30328_0_gram237_run0 0 0 5 7 (-68524970229673) false = box30328_0_gram237_left := by decide +kernel

private def box30328_0_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram237_run0 0 0 5 7 (-68524970229673) true).map Grid.toRows)
private def box30328_0_gram237_right : Option (Grid 12) := box30328_0_gram237_rightRows.map Grid.ofRows
private theorem box30328_0_gram237_right_eq : splitChild? row30328Orientation.signs box30328_0_gram237_run0 0 0 5 7 (-68524970229673) true = box30328_0_gram237_right := by decide +kernel

private def box30328_0_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram237_left.bind (run row30328Orientation.signs 14 0x763063b8b3878675873080528230b3a782b6b2a6a6b5ba7532708650))).map Grid.toRows)
private def box30328_0_gram238_run0 : Option (Grid 12) := box30328_0_gram238_run0Rows.map Grid.ofRows
private theorem box30328_0_gram238_run0_eq : (box30328_0_gram237_left.bind (run row30328Orientation.signs 14 0x763063b8b3878675873080528230b3a782b6b2a6a6b5ba7532708650)) = box30328_0_gram238_run0 := by decide +kernel

private theorem box30328_0_gram238_run : box30328_0_gram237_left.bind (run row30328Orientation.signs 14 0x763063b8b3878675873080528230b3a782b6b2a6a6b5ba7532708650) = box30328_0_gram238_run0 :=
  box30328_0_gram238_run0_eq

def box30328_0_gram238 : Tree 12 := .close 14 0x763063b8b3878675873080528230b3a782b6b2a6a6b5ba7532708650
private theorem box30328_0_gram238_checked : box30328_0_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram237_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram238_run (by decide +kernel)

private def box30328_0_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram237_right.bind (run row30328Orientation.signs 3 0xa7b6a6b5ba75))).map Grid.toRows)
private def box30328_0_gram239_run0 : Option (Grid 12) := box30328_0_gram239_run0Rows.map Grid.ofRows
private theorem box30328_0_gram239_run0_eq : (box30328_0_gram237_right.bind (run row30328Orientation.signs 3 0xa7b6a6b5ba75)) = box30328_0_gram239_run0 := by decide +kernel

private theorem box30328_0_gram239_run : box30328_0_gram237_right.bind (run row30328Orientation.signs 3 0xa7b6a6b5ba75) = box30328_0_gram239_run0 :=
  box30328_0_gram239_run0_eq

def box30328_0_gram239 : Tree 12 := .close 3 0xa7b6a6b5ba75
private theorem box30328_0_gram239_checked : box30328_0_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram237_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram239_run (by decide +kernel)

def box30328_0_gram237 : Tree 12 := .split 5 0x72a68073873080737230 5 7 (-68524970229673) box30328_0_gram238 box30328_0_gram239
private theorem box30328_0_gram237_checked : box30328_0_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram231_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram237_run box30328_0_gram237_left_eq box30328_0_gram237_right_eq box30328_0_gram238_checked box30328_0_gram239_checked

def box30328_0_gram231 : Tree 12 := .split 1 0x6052 0 7 (156381920337462) box30328_0_gram232 box30328_0_gram237
private theorem box30328_0_gram231_checked : box30328_0_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram230_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram231_run box30328_0_gram231_left_eq box30328_0_gram231_right_eq box30328_0_gram232_checked box30328_0_gram237_checked

private def box30328_0_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram230_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_0_gram240_run0 : Option (Grid 12) := box30328_0_gram240_run0Rows.map Grid.ofRows
private theorem box30328_0_gram240_run0_eq : (box30328_0_gram230_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_0_gram240_run0 := by decide +kernel

private theorem box30328_0_gram240_run : box30328_0_gram230_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_0_gram240_run0 :=
  box30328_0_gram240_run0_eq

private def box30328_0_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram240_run0 0 0 0 7 (156381920337462) false).map Grid.toRows)
private def box30328_0_gram240_left : Option (Grid 12) := box30328_0_gram240_leftRows.map Grid.ofRows
private theorem box30328_0_gram240_left_eq : splitChild? row30328Orientation.signs box30328_0_gram240_run0 0 0 0 7 (156381920337462) false = box30328_0_gram240_left := by decide +kernel

private def box30328_0_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram240_run0 0 0 0 7 (156381920337462) true).map Grid.toRows)
private def box30328_0_gram240_right : Option (Grid 12) := box30328_0_gram240_rightRows.map Grid.ofRows
private theorem box30328_0_gram240_right_eq : splitChild? row30328Orientation.signs box30328_0_gram240_run0 0 0 0 7 (156381920337462) true = box30328_0_gram240_right := by decide +kernel

private theorem box30328_0_gram241_run : box30328_0_gram240_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram240_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram240_left

private def box30328_0_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram240_left 0 0 5 7 (-68524970229673) false).map Grid.toRows)
private def box30328_0_gram241_left : Option (Grid 12) := box30328_0_gram241_leftRows.map Grid.ofRows
private theorem box30328_0_gram241_left_eq : splitChild? row30328Orientation.signs box30328_0_gram240_left 0 0 5 7 (-68524970229673) false = box30328_0_gram241_left := by decide +kernel

private def box30328_0_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram240_left 0 0 5 7 (-68524970229673) true).map Grid.toRows)
private def box30328_0_gram241_right : Option (Grid 12) := box30328_0_gram241_rightRows.map Grid.ofRows
private theorem box30328_0_gram241_right_eq : splitChild? row30328Orientation.signs box30328_0_gram240_left 0 0 5 7 (-68524970229673) true = box30328_0_gram241_right := by decide +kernel

private def box30328_0_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram241_left.bind (run row30328Orientation.signs 3 0x8073605265b7))).map Grid.toRows)
private def box30328_0_gram242_run0 : Option (Grid 12) := box30328_0_gram242_run0Rows.map Grid.ofRows
private theorem box30328_0_gram242_run0_eq : (box30328_0_gram241_left.bind (run row30328Orientation.signs 3 0x8073605265b7)) = box30328_0_gram242_run0 := by decide +kernel

private theorem box30328_0_gram242_run : box30328_0_gram241_left.bind (run row30328Orientation.signs 3 0x8073605265b7) = box30328_0_gram242_run0 :=
  box30328_0_gram242_run0_eq

private def box30328_0_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram242_run0 0 0 0 5 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram242_left : Option (Grid 12) := box30328_0_gram242_leftRows.map Grid.ofRows
private theorem box30328_0_gram242_left_eq : splitChild? row30328Orientation.signs box30328_0_gram242_run0 0 0 0 5 (180177260714721) false = box30328_0_gram242_left := by decide +kernel

private def box30328_0_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram242_run0 0 0 0 5 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram242_right : Option (Grid 12) := box30328_0_gram242_rightRows.map Grid.ofRows
private theorem box30328_0_gram242_right_eq : splitChild? row30328Orientation.signs box30328_0_gram242_run0 0 0 0 5 (180177260714721) true = box30328_0_gram242_right := by decide +kernel

private def box30328_0_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram242_left.bind (run row30328Orientation.signs 9 0x60b8b076b085807360528760865065206052))).map Grid.toRows)
private def box30328_0_gram243_run0 : Option (Grid 12) := box30328_0_gram243_run0Rows.map Grid.ofRows
private theorem box30328_0_gram243_run0_eq : (box30328_0_gram242_left.bind (run row30328Orientation.signs 9 0x60b8b076b085807360528760865065206052)) = box30328_0_gram243_run0 := by decide +kernel

private theorem box30328_0_gram243_run : box30328_0_gram242_left.bind (run row30328Orientation.signs 9 0x60b8b076b085807360528760865065206052) = box30328_0_gram243_run0 :=
  box30328_0_gram243_run0_eq

def box30328_0_gram243 : Tree 12 := .close 9 0x60b8b076b085807360528760865065206052
private theorem box30328_0_gram243_checked : box30328_0_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram243_run (by decide +kernel)

private def box30328_0_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram242_right.bind (run row30328Orientation.signs 8 0x60b8b076b08586758073876060526520))).map Grid.toRows)
private def box30328_0_gram244_run0 : Option (Grid 12) := box30328_0_gram244_run0Rows.map Grid.ofRows
private theorem box30328_0_gram244_run0_eq : (box30328_0_gram242_right.bind (run row30328Orientation.signs 8 0x60b8b076b08586758073876060526520)) = box30328_0_gram244_run0 := by decide +kernel

private theorem box30328_0_gram244_run : box30328_0_gram242_right.bind (run row30328Orientation.signs 8 0x60b8b076b08586758073876060526520) = box30328_0_gram244_run0 :=
  box30328_0_gram244_run0_eq

def box30328_0_gram244 : Tree 12 := .close 8 0x60b8b076b08586758073876060526520
private theorem box30328_0_gram244_checked : box30328_0_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram244_run (by decide +kernel)

def box30328_0_gram242 : Tree 12 := .split 3 0x8073605265b7 0 5 (180177260714721) box30328_0_gram243 box30328_0_gram244
private theorem box30328_0_gram242_checked : box30328_0_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram241_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram242_run box30328_0_gram242_left_eq box30328_0_gram242_right_eq box30328_0_gram243_checked box30328_0_gram244_checked

private def box30328_0_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram241_right.bind (run row30328Orientation.signs 3 0xa7b6a6b5ba75))).map Grid.toRows)
private def box30328_0_gram245_run0 : Option (Grid 12) := box30328_0_gram245_run0Rows.map Grid.ofRows
private theorem box30328_0_gram245_run0_eq : (box30328_0_gram241_right.bind (run row30328Orientation.signs 3 0xa7b6a6b5ba75)) = box30328_0_gram245_run0 := by decide +kernel

private theorem box30328_0_gram245_run : box30328_0_gram241_right.bind (run row30328Orientation.signs 3 0xa7b6a6b5ba75) = box30328_0_gram245_run0 :=
  box30328_0_gram245_run0_eq

def box30328_0_gram245 : Tree 12 := .close 3 0xa7b6a6b5ba75
private theorem box30328_0_gram245_checked : box30328_0_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram245_run (by decide +kernel)

def box30328_0_gram241 : Tree 12 := .split 0 0x0 5 7 (-68524970229673) box30328_0_gram242 box30328_0_gram245
private theorem box30328_0_gram241_checked : box30328_0_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram240_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram241_run box30328_0_gram241_left_eq box30328_0_gram241_right_eq box30328_0_gram242_checked box30328_0_gram245_checked

private def box30328_0_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram240_right.bind (run row30328Orientation.signs 9 0x20a5a073a370a320a07332a0a32032a0a073))).map Grid.toRows)
private def box30328_0_gram246_run0 : Option (Grid 12) := box30328_0_gram246_run0Rows.map Grid.ofRows
private theorem box30328_0_gram246_run0_eq : (box30328_0_gram240_right.bind (run row30328Orientation.signs 9 0x20a5a073a370a320a07332a0a32032a0a073)) = box30328_0_gram246_run0 := by decide +kernel

private theorem box30328_0_gram246_run : box30328_0_gram240_right.bind (run row30328Orientation.signs 9 0x20a5a073a370a320a07332a0a32032a0a073) = box30328_0_gram246_run0 :=
  box30328_0_gram246_run0_eq

def box30328_0_gram246 : Tree 12 := .close 9 0x20a5a073a370a320a07332a0a32032a0a073
private theorem box30328_0_gram246_checked : box30328_0_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram240_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram246_run (by decide +kernel)

def box30328_0_gram240 : Tree 12 := .split 1 0xa052 0 7 (156381920337462) box30328_0_gram241 box30328_0_gram246
private theorem box30328_0_gram240_checked : box30328_0_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram230_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram240_run box30328_0_gram240_left_eq box30328_0_gram240_right_eq box30328_0_gram241_checked box30328_0_gram246_checked

def box30328_0_gram230 : Tree 12 := .split 8 0xa8b7a6b7a3b787b5ba7575a665b765a7 0 5 (156381920337462) box30328_0_gram231 box30328_0_gram240
theorem box30328_0_gram230_checked : box30328_0_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram178_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram230_run box30328_0_gram230_left_eq box30328_0_gram230_right_eq box30328_0_gram231_checked box30328_0_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
