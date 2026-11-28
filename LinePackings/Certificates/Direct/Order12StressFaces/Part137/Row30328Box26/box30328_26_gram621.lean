module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_26_gram621_run : box30328_26_gram601_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram601_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram601_right

private def box30328_26_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram601_right 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram621_left : Option (Grid 12) := box30328_26_gram621_leftRows.map Grid.ofRows
private theorem box30328_26_gram621_left_eq : splitChild? row30328Orientation.signs box30328_26_gram601_right 0 0 0 7 (140865401964689) false = box30328_26_gram621_left := by decide +kernel

private def box30328_26_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram601_right 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram621_right : Option (Grid 12) := box30328_26_gram621_rightRows.map Grid.ofRows
private theorem box30328_26_gram621_right_eq : splitChild? row30328Orientation.signs box30328_26_gram601_right 0 0 0 7 (140865401964689) true = box30328_26_gram621_right := by decide +kernel

private def box30328_26_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram621_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_26_gram622_run0 : Option (Grid 12) := box30328_26_gram622_run0Rows.map Grid.ofRows
private theorem box30328_26_gram622_run0_eq : (box30328_26_gram621_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_26_gram622_run0 := by decide +kernel

private theorem box30328_26_gram622_run : box30328_26_gram621_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_26_gram622_run0 :=
  box30328_26_gram622_run0_eq

private def box30328_26_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram622_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram622_left : Option (Grid 12) := box30328_26_gram622_leftRows.map Grid.ofRows
private theorem box30328_26_gram622_left_eq : splitChild? row30328Orientation.signs box30328_26_gram622_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram622_left := by decide +kernel

private def box30328_26_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram622_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram622_right : Option (Grid 12) := box30328_26_gram622_rightRows.map Grid.ofRows
private theorem box30328_26_gram622_right_eq : splitChild? row30328Orientation.signs box30328_26_gram622_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram622_right := by decide +kernel

private def box30328_26_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram622_left.bind (run row30328Orientation.signs 12 0xb2a0a0b5b052b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_26_gram623_run0 : Option (Grid 12) := box30328_26_gram623_run0Rows.map Grid.ofRows
private theorem box30328_26_gram623_run0_eq : (box30328_26_gram622_left.bind (run row30328Orientation.signs 12 0xb2a0a0b5b052b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075)) = box30328_26_gram623_run0 := by decide +kernel

private theorem box30328_26_gram623_run : box30328_26_gram622_left.bind (run row30328Orientation.signs 12 0xb2a0a0b5b052b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075) = box30328_26_gram623_run0 :=
  box30328_26_gram623_run0_eq

private def box30328_26_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram623_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram623_left : Option (Grid 12) := box30328_26_gram623_leftRows.map Grid.ofRows
private theorem box30328_26_gram623_left_eq : splitChild? row30328Orientation.signs box30328_26_gram623_run0 0 0 0 5 (152183712950925) false = box30328_26_gram623_left := by decide +kernel

private def box30328_26_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram623_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram623_right : Option (Grid 12) := box30328_26_gram623_rightRows.map Grid.ofRows
private theorem box30328_26_gram623_right_eq : splitChild? row30328Orientation.signs box30328_26_gram623_run0 0 0 0 5 (152183712950925) true = box30328_26_gram623_right := by decide +kernel

private def box30328_26_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram623_left.bind (run row30328Orientation.signs 15 0x32a0a37232a0a372605232a071a56572a372a1b072a03120a0b5b0522150))).map Grid.toRows)
private def box30328_26_gram624_run0 : Option (Grid 12) := box30328_26_gram624_run0Rows.map Grid.ofRows
private theorem box30328_26_gram624_run0_eq : (box30328_26_gram623_left.bind (run row30328Orientation.signs 15 0x32a0a37232a0a372605232a071a56572a372a1b072a03120a0b5b0522150)) = box30328_26_gram624_run0 := by decide +kernel

private theorem box30328_26_gram624_run : box30328_26_gram623_left.bind (run row30328Orientation.signs 15 0x32a0a37232a0a372605232a071a56572a372a1b072a03120a0b5b0522150) = box30328_26_gram624_run0 :=
  box30328_26_gram624_run0_eq

private def box30328_26_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram624_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram624_left : Option (Grid 12) := box30328_26_gram624_leftRows.map Grid.ofRows
private theorem box30328_26_gram624_left_eq : splitChild? row30328Orientation.signs box30328_26_gram624_run0 0 0 0 7 (129547090978453) false = box30328_26_gram624_left := by decide +kernel

private def box30328_26_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram624_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram624_right : Option (Grid 12) := box30328_26_gram624_rightRows.map Grid.ofRows
private theorem box30328_26_gram624_right_eq : splitChild? row30328Orientation.signs box30328_26_gram624_run0 0 0 0 7 (129547090978453) true = box30328_26_gram624_right := by decide +kernel

private def box30328_26_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram624_left.bind (run row30328Orientation.signs 32 0x706360526370763063b8658386538652605282b66583825382305310321063b886a031707130a8b753b78073a8538753317265a032a0b37063707130531053b7a37231726052b3a032a0a6726572a37272a0))).map Grid.toRows)
private def box30328_26_gram625_run0 : Option (Grid 12) := box30328_26_gram625_run0Rows.map Grid.ofRows
private theorem box30328_26_gram625_run0_eq : (box30328_26_gram624_left.bind (run row30328Orientation.signs 32 0x706360526370763063b8658386538652605282b66583825382305310321063b886a031707130a8b753b78073a8538753317265a032a0b37063707130531053b7a37231726052b3a032a0a6726572a37272a0)) = box30328_26_gram625_run0 := by decide +kernel

private def box30328_26_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram625_run0.bind (run row30328Orientation.signs 9 0x706360526370763063b86583865386526052))).map Grid.toRows)
private def box30328_26_gram625_run32 : Option (Grid 12) := box30328_26_gram625_run32Rows.map Grid.ofRows
private theorem box30328_26_gram625_run32_eq : (box30328_26_gram625_run0.bind (run row30328Orientation.signs 9 0x706360526370763063b86583865386526052)) = box30328_26_gram625_run32 := by decide +kernel

private theorem box30328_26_gram625_run : box30328_26_gram624_left.bind (run row30328Orientation.signs 41 0x706360526370763063b8658386538652605282b66583825382305310321063b886a031707130a8b753b78073a8538753317265a032a0b37063707130531053b7a37231726052b3a032a0a6726572a37272a0) = box30328_26_gram625_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x706360526370763063b8658386538652605282b66583825382305310321063b886a031707130a8b753b78073a8538753317265a032a0b37063707130531053b7a37231726052b3a032a0a6726572a37272a0 box30328_26_gram625_run0_eq (box30328_26_gram625_run32_eq)

def box30328_26_gram625 : Tree 12 := .close 41 0x706360526370763063b8658386538652605282b66583825382305310321063b886a031707130a8b753b78073a8538753317265a032a0b37063707130531053b7a37231726052b3a032a0a6726572a37272a0
private theorem box30328_26_gram625_checked : box30328_26_gram625.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram624_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram625_run (by decide +kernel)

private def box30328_26_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram624_right.bind (run row30328Orientation.signs 23 0x763063b860b880b68073b052605287b086a0b3a0a8b7b2a7b0a5a0738073a8538753a6726572a372537072507230))).map Grid.toRows)
private def box30328_26_gram626_run0 : Option (Grid 12) := box30328_26_gram626_run0Rows.map Grid.ofRows
private theorem box30328_26_gram626_run0_eq : (box30328_26_gram624_right.bind (run row30328Orientation.signs 23 0x763063b860b880b68073b052605287b086a0b3a0a8b7b2a7b0a5a0738073a8538753a6726572a372537072507230)) = box30328_26_gram626_run0 := by decide +kernel

private theorem box30328_26_gram626_run : box30328_26_gram624_right.bind (run row30328Orientation.signs 23 0x763063b860b880b68073b052605287b086a0b3a0a8b7b2a7b0a5a0738073a8538753a6726572a372537072507230) = box30328_26_gram626_run0 :=
  box30328_26_gram626_run0_eq

def box30328_26_gram626 : Tree 12 := .close 23 0x763063b860b880b68073b052605287b086a0b3a0a8b7b2a7b0a5a0738073a8538753a6726572a372537072507230
private theorem box30328_26_gram626_checked : box30328_26_gram626.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram624_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram626_run (by decide +kernel)

def box30328_26_gram624 : Tree 12 := .split 15 0x32a0a37232a0a372605232a071a56572a372a1b072a03120a0b5b0522150 0 7 (129547090978453) box30328_26_gram625 box30328_26_gram626
private theorem box30328_26_gram624_checked : box30328_26_gram624.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram623_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram624_run box30328_26_gram624_left_eq box30328_26_gram624_right_eq box30328_26_gram625_checked box30328_26_gram626_checked

private def box30328_26_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram623_right.bind (run row30328Orientation.signs 22 0x763063b886b086a0b3a0a8b78073a853a372605287b032a0a0b5b0a580738753a6726572a372b05253707250))).map Grid.toRows)
private def box30328_26_gram627_run0 : Option (Grid 12) := box30328_26_gram627_run0Rows.map Grid.ofRows
private theorem box30328_26_gram627_run0_eq : (box30328_26_gram623_right.bind (run row30328Orientation.signs 22 0x763063b886b086a0b3a0a8b78073a853a372605287b032a0a0b5b0a580738753a6726572a372b05253707250)) = box30328_26_gram627_run0 := by decide +kernel

private theorem box30328_26_gram627_run : box30328_26_gram623_right.bind (run row30328Orientation.signs 22 0x763063b886b086a0b3a0a8b78073a853a372605287b032a0a0b5b0a580738753a6726572a372b05253707250) = box30328_26_gram627_run0 :=
  box30328_26_gram627_run0_eq

def box30328_26_gram627 : Tree 12 := .close 22 0x763063b886b086a0b3a0a8b78073a853a372605287b032a0a0b5b0a580738753a6726572a372b05253707250
private theorem box30328_26_gram627_checked : box30328_26_gram627.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram623_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram627_run (by decide +kernel)

def box30328_26_gram623 : Tree 12 := .split 12 0xb2a0a0b5b052b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075 0 5 (152183712950925) box30328_26_gram624 box30328_26_gram627
private theorem box30328_26_gram623_checked : box30328_26_gram623.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram622_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram623_run box30328_26_gram623_left_eq box30328_26_gram623_right_eq box30328_26_gram624_checked box30328_26_gram627_checked

private def box30328_26_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram622_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_26_gram628_run0 : Option (Grid 12) := box30328_26_gram628_run0Rows.map Grid.ofRows
private theorem box30328_26_gram628_run0_eq : (box30328_26_gram622_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75)) = box30328_26_gram628_run0 := by decide +kernel

private theorem box30328_26_gram628_run : box30328_26_gram622_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75) = box30328_26_gram628_run0 :=
  box30328_26_gram628_run0_eq

private def box30328_26_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram628_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram628_left : Option (Grid 12) := box30328_26_gram628_leftRows.map Grid.ofRows
private theorem box30328_26_gram628_left_eq : splitChild? row30328Orientation.signs box30328_26_gram628_run0 0 0 0 5 (152183712950925) false = box30328_26_gram628_left := by decide +kernel

private def box30328_26_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram628_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram628_right : Option (Grid 12) := box30328_26_gram628_rightRows.map Grid.ofRows
private theorem box30328_26_gram628_right_eq : splitChild? row30328Orientation.signs box30328_26_gram628_run0 0 0 0 5 (152183712950925) true = box30328_26_gram628_right := by decide +kernel

private def box30328_26_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram628_left.bind (run row30328Orientation.signs 8 0x71a5a1b072a0a0b5b0a5b052b2a62150))).map Grid.toRows)
private def box30328_26_gram629_run0 : Option (Grid 12) := box30328_26_gram629_run0Rows.map Grid.ofRows
private theorem box30328_26_gram629_run0_eq : (box30328_26_gram628_left.bind (run row30328Orientation.signs 8 0x71a5a1b072a0a0b5b0a5b052b2a62150)) = box30328_26_gram629_run0 := by decide +kernel

private theorem box30328_26_gram629_run : box30328_26_gram628_left.bind (run row30328Orientation.signs 8 0x71a5a1b072a0a0b5b0a5b052b2a62150) = box30328_26_gram629_run0 :=
  box30328_26_gram629_run0_eq

private def box30328_26_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram629_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram629_left : Option (Grid 12) := box30328_26_gram629_leftRows.map Grid.ofRows
private theorem box30328_26_gram629_left_eq : splitChild? row30328Orientation.signs box30328_26_gram629_run0 0 0 0 7 (129547090978453) false = box30328_26_gram629_left := by decide +kernel

private def box30328_26_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram629_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram629_right : Option (Grid 12) := box30328_26_gram629_rightRows.map Grid.ofRows
private theorem box30328_26_gram629_right_eq : splitChild? row30328Orientation.signs box30328_26_gram629_run0 0 0 0 7 (129547090978453) true = box30328_26_gram629_right := by decide +kernel

private def box30328_26_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram629_left.bind (run row30328Orientation.signs 32 0x6073605263b8658386738753637272a0b370321063b853b7a2b5b3a5b2758673b0738753a372637272a031705310321063b853b7a2b571a58675b275a1756572a072b052b271b3a072a031707130a2b5b1a571a5a372a1723172a072b052b27172a032a07130b1a571a5a372a1723172a07272a032a0b0a771a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_26_gram630_run0 : Option (Grid 12) := box30328_26_gram630_run0Rows.map Grid.ofRows
private theorem box30328_26_gram630_run0_eq : (box30328_26_gram629_left.bind (run row30328Orientation.signs 32 0x6073605263b8658386738753637272a0b370321063b853b7a2b5b3a5b2758673b0738753a372637272a031705310321063b853b7a2b571a58675b275a1756572a072b052b271b3a072a031707130a2b5b1a571a5a372a1723172a072b052b27172a032a07130b1a571a5a372a1723172a07272a032a0b0a771a5a372a172a07272a0327071203120)) = box30328_26_gram630_run0 := by decide +kernel

private def box30328_26_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram630_run0.bind (run row30328Orientation.signs 32 0x6073605263b8658386738753637272a0b370321063b853b7a2b5b3a5b2758673b0738753a372637272a031705310321063b853b7a2b571a58675b275a1756572a072b052b271b3a0))).map Grid.toRows)
private def box30328_26_gram630_run32 : Option (Grid 12) := box30328_26_gram630_run32Rows.map Grid.ofRows
private theorem box30328_26_gram630_run32_eq : (box30328_26_gram630_run0.bind (run row30328Orientation.signs 32 0x6073605263b8658386738753637272a0b370321063b853b7a2b5b3a5b2758673b0738753a372637272a031705310321063b853b7a2b571a58675b275a1756572a072b052b271b3a0)) = box30328_26_gram630_run32 := by decide +kernel

private def box30328_26_gram630_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram630_run32.bind (run row30328Orientation.signs 4 0x6073605263b86583))).map Grid.toRows)
private def box30328_26_gram630_run64 : Option (Grid 12) := box30328_26_gram630_run64Rows.map Grid.ofRows
private theorem box30328_26_gram630_run64_eq : (box30328_26_gram630_run32.bind (run row30328Orientation.signs 4 0x6073605263b86583)) = box30328_26_gram630_run64 := by decide +kernel

private theorem box30328_26_gram630_run : box30328_26_gram629_left.bind (run row30328Orientation.signs 68 0x6073605263b8658386738753637272a0b370321063b853b7a2b5b3a5b2758673b0738753a372637272a031705310321063b853b7a2b571a58675b275a1756572a072b052b271b3a072a031707130a2b5b1a571a5a372a1723172a072b052b27172a032a07130b1a571a5a372a1723172a07272a032a0b0a771a5a372a172a07272a0327071203120) = box30328_26_gram630_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x6073605263b8658386738753637272a0b370321063b853b7a2b5b3a5b2758673b0738753a372637272a031705310321063b853b7a2b571a58675b275a1756572a072b052b271b3a072a031707130a2b5b1a571a5a372a1723172a072b052b27172a032a07130b1a571a5a372a1723172a07272a032a0b0a771a5a372a172a07272a0327071203120 box30328_26_gram630_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x6073605263b8658386738753637272a0b370321063b853b7a2b5b3a5b2758673b0738753a372637272a031705310321063b853b7a2b571a58675b275a1756572a072b052b271b3a0 box30328_26_gram630_run32_eq (box30328_26_gram630_run64_eq))

def box30328_26_gram630 : Tree 12 := .close 68 0x6073605263b8658386738753637272a0b370321063b853b7a2b5b3a5b2758673b0738753a372637272a031705310321063b853b7a2b571a58675b275a1756572a072b052b271b3a072a031707130a2b5b1a571a5a372a1723172a072b052b27172a032a07130b1a571a5a372a1723172a07272a032a0b0a771a5a372a172a07272a0327071203120
private theorem box30328_26_gram630_checked : box30328_26_gram630.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram629_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram630_run (by decide +kernel)

private def box30328_26_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram629_right.bind (run row30328Orientation.signs 32 0x65206587876560738732653232a0637087308230531063b853b782b680b6a2b5b2756572a3723172a072b052605286a0b3a0b2a072a032a0b2a7a6726572a372a072b0526052a8b0b2a072a0a0b5b0a5a0738073657232707230))).map Grid.toRows)
private def box30328_26_gram631_run0 : Option (Grid 12) := box30328_26_gram631_run0Rows.map Grid.ofRows
private theorem box30328_26_gram631_run0_eq : (box30328_26_gram629_right.bind (run row30328Orientation.signs 32 0x65206587876560738732653232a0637087308230531063b853b782b680b6a2b5b2756572a3723172a072b052605286a0b3a0b2a072a032a0b2a7a6726572a372a072b0526052a8b0b2a072a0a0b5b0a5a0738073657232707230)) = box30328_26_gram631_run0 := by decide +kernel

private def box30328_26_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram631_run0.bind (run row30328Orientation.signs 13 0x65206587876560738732653232a0637087308230531063b853b7))).map Grid.toRows)
private def box30328_26_gram631_run32 : Option (Grid 12) := box30328_26_gram631_run32Rows.map Grid.ofRows
private theorem box30328_26_gram631_run32_eq : (box30328_26_gram631_run0.bind (run row30328Orientation.signs 13 0x65206587876560738732653232a0637087308230531063b853b7)) = box30328_26_gram631_run32 := by decide +kernel

private theorem box30328_26_gram631_run : box30328_26_gram629_right.bind (run row30328Orientation.signs 45 0x65206587876560738732653232a0637087308230531063b853b782b680b6a2b5b2756572a3723172a072b052605286a0b3a0b2a072a032a0b2a7a6726572a372a072b0526052a8b0b2a072a0a0b5b0a5a0738073657232707230) = box30328_26_gram631_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x65206587876560738732653232a0637087308230531063b853b782b680b6a2b5b2756572a3723172a072b052605286a0b3a0b2a072a032a0b2a7a6726572a372a072b0526052a8b0b2a072a0a0b5b0a5a0738073657232707230 box30328_26_gram631_run0_eq (box30328_26_gram631_run32_eq)

def box30328_26_gram631 : Tree 12 := .close 45 0x65206587876560738732653232a0637087308230531063b853b782b680b6a2b5b2756572a3723172a072b052605286a0b3a0b2a072a032a0b2a7a6726572a372a072b0526052a8b0b2a072a0a0b5b0a5a0738073657232707230
private theorem box30328_26_gram631_checked : box30328_26_gram631.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram629_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram631_run (by decide +kernel)

def box30328_26_gram629 : Tree 12 := .split 8 0x71a5a1b072a0a0b5b0a5b052b2a62150 0 7 (129547090978453) box30328_26_gram630 box30328_26_gram631
private theorem box30328_26_gram629_checked : box30328_26_gram629.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram628_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram629_run box30328_26_gram629_left_eq box30328_26_gram629_right_eq box30328_26_gram630_checked box30328_26_gram631_checked

private def box30328_26_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram628_right.bind (run row30328Orientation.signs 32 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0b3a0b2a072a05310a8b7a3b753b7a2b5b1a58073a67265723172b05287b0a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a580733172b05287b0a1b0b3a0b2a072a0a3b7a2b5a0b571a5b0a5b3a0b2a0b052a1b0b2a0a0b58073a372b05287b0b2a072a032a0a0b5b0a58073a372b05272a0b210a0b5b0a5b05271502150))).map Grid.toRows)
private def box30328_26_gram632_run0 : Option (Grid 12) := box30328_26_gram632_run0Rows.map Grid.ofRows
private theorem box30328_26_gram632_run0_eq : (box30328_26_gram628_right.bind (run row30328Orientation.signs 32 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0b3a0b2a072a05310a8b7a3b753b7a2b5b1a58073a67265723172b05287b0a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a580733172b05287b0a1b0b3a0b2a072a0a3b7a2b5a0b571a5b0a5b3a0b2a0b052a1b0b2a0a0b58073a372b05287b0b2a072a032a0a0b5b0a58073a372b05272a0b210a0b5b0a5b05271502150)) = box30328_26_gram632_run0 := by decide +kernel

private def box30328_26_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram632_run0.bind (run row30328Orientation.signs 32 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0b3a0b2a072a05310a8b7a3b753b7a2b5b1a58073a67265723172b05287b0a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a580733172b05287b0a1b0b3a0))).map Grid.toRows)
private def box30328_26_gram632_run32 : Option (Grid 12) := box30328_26_gram632_run32Rows.map Grid.ofRows
private theorem box30328_26_gram632_run32_eq : (box30328_26_gram632_run0.bind (run row30328Orientation.signs 32 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0b3a0b2a072a05310a8b7a3b753b7a2b5b1a58073a67265723172b05287b0a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a580733172b05287b0a1b0b3a0)) = box30328_26_gram632_run32 := by decide +kernel

private def box30328_26_gram632_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram632_run32.bind (run row30328Orientation.signs 14 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0))).map Grid.toRows)
private def box30328_26_gram632_run64 : Option (Grid 12) := box30328_26_gram632_run64Rows.map Grid.ofRows
private theorem box30328_26_gram632_run64_eq : (box30328_26_gram632_run32.bind (run row30328Orientation.signs 14 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0)) = box30328_26_gram632_run64 := by decide +kernel

private theorem box30328_26_gram632_run : box30328_26_gram628_right.bind (run row30328Orientation.signs 78 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0b3a0b2a072a05310a8b7a3b753b7a2b5b1a58073a67265723172b05287b0a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a580733172b05287b0a1b0b3a0b2a072a0a3b7a2b5a0b571a5b0a5b3a0b2a0b052a1b0b2a0a0b58073a372b05287b0b2a072a032a0a0b5b0a58073a372b05272a0b210a0b5b0a5b05271502150) = box30328_26_gram632_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0b3a0b2a072a05310a8b7a3b753b7a2b5b1a58073a67265723172b05287b0a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a580733172b05287b0a1b0b3a0b2a072a0a3b7a2b5a0b571a5b0a5b3a0b2a0b052a1b0b2a0a0b58073a372b05287b0b2a072a032a0a0b5b0a58073a372b05272a0b210a0b5b0a5b05271502150 box30328_26_gram632_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0b3a0b2a072a05310a8b7a3b753b7a2b5b1a58073a67265723172b05287b0a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a580733172b05287b0a1b0b3a0 box30328_26_gram632_run32_eq (box30328_26_gram632_run64_eq))

private def box30328_26_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram632_run64 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram632_left : Option (Grid 12) := box30328_26_gram632_leftRows.map Grid.ofRows
private theorem box30328_26_gram632_left_eq : splitChild? row30328Orientation.signs box30328_26_gram632_run64 0 0 0 7 (129547090978453) false = box30328_26_gram632_left := by decide +kernel

private def box30328_26_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram632_run64 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram632_right : Option (Grid 12) := box30328_26_gram632_rightRows.map Grid.ofRows
private theorem box30328_26_gram632_right_eq : splitChild? row30328Orientation.signs box30328_26_gram632_run64 0 0 0 7 (129547090978453) true = box30328_26_gram632_right := by decide +kernel

private def box30328_26_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram632_left.bind (run row30328Orientation.signs 32 0x807387628052763063b882b68765607386538253653232a063b853a786a0b3a0a0b582a38073a8538753a672a3726372b052605272a032a05310a8b753a7a2b5b2756572a372317287b072a032a082307130))).map Grid.toRows)
private def box30328_26_gram633_run0 : Option (Grid 12) := box30328_26_gram633_run0Rows.map Grid.ofRows
private theorem box30328_26_gram633_run0_eq : (box30328_26_gram632_left.bind (run row30328Orientation.signs 32 0x807387628052763063b882b68765607386538253653232a063b853a786a0b3a0a0b582a38073a8538753a672a3726372b052605272a032a05310a8b753a7a2b5b2756572a372317287b072a032a082307130)) = box30328_26_gram633_run0 := by decide +kernel

private def box30328_26_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram633_run0.bind (run row30328Orientation.signs 9 0x807387628052763063b882b6876560738653))).map Grid.toRows)
private def box30328_26_gram633_run32 : Option (Grid 12) := box30328_26_gram633_run32Rows.map Grid.ofRows
private theorem box30328_26_gram633_run32_eq : (box30328_26_gram633_run0.bind (run row30328Orientation.signs 9 0x807387628052763063b882b6876560738653)) = box30328_26_gram633_run32 := by decide +kernel

private theorem box30328_26_gram633_run : box30328_26_gram632_left.bind (run row30328Orientation.signs 41 0x807387628052763063b882b68765607386538253653232a063b853a786a0b3a0a0b582a38073a8538753a672a3726372b052605272a032a05310a8b753a7a2b5b2756572a372317287b072a032a082307130) = box30328_26_gram633_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x807387628052763063b882b68765607386538253653232a063b853a786a0b3a0a0b582a38073a8538753a672a3726372b052605272a032a05310a8b753a7a2b5b2756572a372317287b072a032a082307130 box30328_26_gram633_run0_eq (box30328_26_gram633_run32_eq)

def box30328_26_gram633 : Tree 12 := .close 41 0x807387628052763063b882b68765607386538253653232a063b853a786a0b3a0a0b582a38073a8538753a672a3726372b052605272a032a05310a8b753a7a2b5b2756572a372317287b072a032a082307130
private theorem box30328_26_gram633_checked : box30328_26_gram633.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram632_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram633_run (by decide +kernel)

private def box30328_26_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram632_right.bind (run row30328Orientation.signs 32 0x652060b880b6658380736073865365726372b052605287b086a053a0b2a072a032a0531063b8a8b7b2a7a0b5b0a58673a0738073a6726572a372317287b0b3a032a0637072307130))).map Grid.toRows)
private def box30328_26_gram634_run0 : Option (Grid 12) := box30328_26_gram634_run0Rows.map Grid.ofRows
private theorem box30328_26_gram634_run0_eq : (box30328_26_gram632_right.bind (run row30328Orientation.signs 32 0x652060b880b6658380736073865365726372b052605287b086a053a0b2a072a032a0531063b8a8b7b2a7a0b5b0a58673a0738073a6726572a372317287b0b3a032a0637072307130)) = box30328_26_gram634_run0 := by decide +kernel

private def box30328_26_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram634_run0.bind (run row30328Orientation.signs 4 0x652060b880b66583))).map Grid.toRows)
private def box30328_26_gram634_run32 : Option (Grid 12) := box30328_26_gram634_run32Rows.map Grid.ofRows
private theorem box30328_26_gram634_run32_eq : (box30328_26_gram634_run0.bind (run row30328Orientation.signs 4 0x652060b880b66583)) = box30328_26_gram634_run32 := by decide +kernel

private theorem box30328_26_gram634_run : box30328_26_gram632_right.bind (run row30328Orientation.signs 36 0x652060b880b6658380736073865365726372b052605287b086a053a0b2a072a032a0531063b8a8b7b2a7a0b5b0a58673a0738073a6726572a372317287b0b3a032a0637072307130) = box30328_26_gram634_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x652060b880b6658380736073865365726372b052605287b086a053a0b2a072a032a0531063b8a8b7b2a7a0b5b0a58673a0738073a6726572a372317287b0b3a032a0637072307130 box30328_26_gram634_run0_eq (box30328_26_gram634_run32_eq)

def box30328_26_gram634 : Tree 12 := .close 36 0x652060b880b6658380736073865365726372b052605287b086a053a0b2a072a032a0531063b8a8b7b2a7a0b5b0a58673a0738073a6726572a372317287b0b3a032a0637072307130
private theorem box30328_26_gram634_checked : box30328_26_gram634.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram632_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram634_run (by decide +kernel)

def box30328_26_gram632 : Tree 12 := .split 78 0x63b8a3b771a5a1b086a0b3a0a3b7a2b5b1a58073a853605287b0a1b0b3a0b2a072a05310a8b7a3b753b7a2b5b1a58073a67265723172b05287b0a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a580733172b05287b0a1b0b3a0b2a072a0a3b7a2b5a0b571a5b0a5b3a0b2a0b052a1b0b2a0a0b58073a372b05287b0b2a072a032a0a0b5b0a58073a372b05272a0b210a0b5b0a5b05271502150 0 7 (129547090978453) box30328_26_gram633 box30328_26_gram634
private theorem box30328_26_gram632_checked : box30328_26_gram632.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram628_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram632_run box30328_26_gram632_left_eq box30328_26_gram632_right_eq box30328_26_gram633_checked box30328_26_gram634_checked

def box30328_26_gram628 : Tree 12 := .split 5 0xa8b765a7b3a787b5ba75 0 5 (152183712950925) box30328_26_gram629 box30328_26_gram632
private theorem box30328_26_gram628_checked : box30328_26_gram628.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram622_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram628_run box30328_26_gram628_left_eq box30328_26_gram628_right_eq box30328_26_gram629_checked box30328_26_gram632_checked

def box30328_26_gram622 : Tree 12 := .split 2 0x63723270 5 7 (-147645824329605) box30328_26_gram623 box30328_26_gram628
private theorem box30328_26_gram622_checked : box30328_26_gram622.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram621_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram622_run box30328_26_gram622_left_eq box30328_26_gram622_right_eq box30328_26_gram623_checked box30328_26_gram628_checked

private def box30328_26_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram621_right.bind (run row30328Orientation.signs 12 0xb076a67265a0a0726052a85072a6a0738073a67265727230))).map Grid.toRows)
private def box30328_26_gram635_run0 : Option (Grid 12) := box30328_26_gram635_run0Rows.map Grid.ofRows
private theorem box30328_26_gram635_run0_eq : (box30328_26_gram621_right.bind (run row30328Orientation.signs 12 0xb076a67265a0a0726052a85072a6a0738073a67265727230)) = box30328_26_gram635_run0 := by decide +kernel

private theorem box30328_26_gram635_run : box30328_26_gram621_right.bind (run row30328Orientation.signs 12 0xb076a67265a0a0726052a85072a6a0738073a67265727230) = box30328_26_gram635_run0 :=
  box30328_26_gram635_run0_eq

private def box30328_26_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram635_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram635_left : Option (Grid 12) := box30328_26_gram635_leftRows.map Grid.ofRows
private theorem box30328_26_gram635_left_eq : splitChild? row30328Orientation.signs box30328_26_gram635_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram635_left := by decide +kernel

private def box30328_26_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram635_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram635_right : Option (Grid 12) := box30328_26_gram635_rightRows.map Grid.ofRows
private theorem box30328_26_gram635_right_eq : splitChild? row30328Orientation.signs box30328_26_gram635_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram635_right := by decide +kernel

private def box30328_26_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram635_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram636_run0 : Option (Grid 12) := box30328_26_gram636_run0Rows.map Grid.ofRows
private theorem box30328_26_gram636_run0_eq : (box30328_26_gram635_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram636_run0 := by decide +kernel

private theorem box30328_26_gram636_run : box30328_26_gram635_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram636_run0 :=
  box30328_26_gram636_run0_eq

def box30328_26_gram636 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram636_checked : box30328_26_gram636.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram635_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram636_run (by decide +kernel)

private def box30328_26_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram635_right.bind (run row30328Orientation.signs 16 0x7630632060b880b68073b05287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba758765))).map Grid.toRows)
private def box30328_26_gram637_run0 : Option (Grid 12) := box30328_26_gram637_run0Rows.map Grid.ofRows
private theorem box30328_26_gram637_run0_eq : (box30328_26_gram635_right.bind (run row30328Orientation.signs 16 0x7630632060b880b68073b05287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba758765)) = box30328_26_gram637_run0 := by decide +kernel

private theorem box30328_26_gram637_run : box30328_26_gram635_right.bind (run row30328Orientation.signs 16 0x7630632060b880b68073b05287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba758765) = box30328_26_gram637_run0 :=
  box30328_26_gram637_run0_eq

def box30328_26_gram637 : Tree 12 := .close 16 0x7630632060b880b68073b05287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba758765
private theorem box30328_26_gram637_checked : box30328_26_gram637.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram635_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram637_run (by decide +kernel)

def box30328_26_gram635 : Tree 12 := .split 12 0xb076a67265a0a0726052a85072a6a0738073a67265727230 5 7 (-147645824329605) box30328_26_gram636 box30328_26_gram637
private theorem box30328_26_gram635_checked : box30328_26_gram635.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram621_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram635_run box30328_26_gram635_left_eq box30328_26_gram635_right_eq box30328_26_gram636_checked box30328_26_gram637_checked

def box30328_26_gram621 : Tree 12 := .split 0 0x0 0 7 (140865401964689) box30328_26_gram622 box30328_26_gram635
theorem box30328_26_gram621_checked : box30328_26_gram621.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram601_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram621_run box30328_26_gram621_left_eq box30328_26_gram621_right_eq box30328_26_gram622_checked box30328_26_gram635_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
