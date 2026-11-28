module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_24_gram557_run : box30328_24_gram537_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram537_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram537_right

private def box30328_24_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram537_right 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram557_left : Option (Grid 12) := box30328_24_gram557_leftRows.map Grid.ofRows
private theorem box30328_24_gram557_left_eq : splitChild? row30328Orientation.signs box30328_24_gram537_right 0 0 0 7 (140224205541154) false = box30328_24_gram557_left := by decide +kernel

private def box30328_24_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram537_right 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram557_right : Option (Grid 12) := box30328_24_gram557_rightRows.map Grid.ofRows
private theorem box30328_24_gram557_right_eq : splitChild? row30328Orientation.signs box30328_24_gram537_right 0 0 0 7 (140224205541154) true = box30328_24_gram557_right := by decide +kernel

private def box30328_24_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram557_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_24_gram558_run0 : Option (Grid 12) := box30328_24_gram558_run0Rows.map Grid.ofRows
private theorem box30328_24_gram558_run0_eq : (box30328_24_gram557_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_24_gram558_run0 := by decide +kernel

private theorem box30328_24_gram558_run : box30328_24_gram557_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_24_gram558_run0 :=
  box30328_24_gram558_run0_eq

private def box30328_24_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram558_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram558_left : Option (Grid 12) := box30328_24_gram558_leftRows.map Grid.ofRows
private theorem box30328_24_gram558_left_eq : splitChild? row30328Orientation.signs box30328_24_gram558_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram558_left := by decide +kernel

private def box30328_24_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram558_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram558_right : Option (Grid 12) := box30328_24_gram558_rightRows.map Grid.ofRows
private theorem box30328_24_gram558_right_eq : splitChild? row30328Orientation.signs box30328_24_gram558_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram558_right := by decide +kernel

private def box30328_24_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram558_left.bind (run row30328Orientation.signs 9 0xa0b56572b052b2a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram559_run0 : Option (Grid 12) := box30328_24_gram559_run0Rows.map Grid.ofRows
private theorem box30328_24_gram559_run0_eq : (box30328_24_gram558_left.bind (run row30328Orientation.signs 9 0xa0b56572b052b2a0a0b5b052b2a5b0a5ba75)) = box30328_24_gram559_run0 := by decide +kernel

private theorem box30328_24_gram559_run : box30328_24_gram558_left.bind (run row30328Orientation.signs 9 0xa0b56572b052b2a0a0b5b052b2a5b0a5ba75) = box30328_24_gram559_run0 :=
  box30328_24_gram559_run0_eq

private def box30328_24_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram559_run0 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram559_left : Option (Grid 12) := box30328_24_gram559_leftRows.map Grid.ofRows
private theorem box30328_24_gram559_left_eq : splitChild? row30328Orientation.signs box30328_24_gram559_run0 0 0 0 5 (151587809946824) false = box30328_24_gram559_left := by decide +kernel

private def box30328_24_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram559_run0 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram559_right : Option (Grid 12) := box30328_24_gram559_rightRows.map Grid.ofRows
private theorem box30328_24_gram559_right_eq : splitChild? row30328Orientation.signs box30328_24_gram559_run0 0 0 0 5 (151587809946824) true = box30328_24_gram559_right := by decide +kernel

private def box30328_24_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram559_left.bind (run row30328Orientation.signs 22 0x53b7b3a032a0a37232a0a37272a032a0a0b571a5a372b052a1b0b2a032a03120a0b5a372b052b2a072a02150))).map Grid.toRows)
private def box30328_24_gram560_run0 : Option (Grid 12) := box30328_24_gram560_run0Rows.map Grid.ofRows
private theorem box30328_24_gram560_run0_eq : (box30328_24_gram559_left.bind (run row30328Orientation.signs 22 0x53b7b3a032a0a37232a0a37272a032a0a0b571a5a372b052a1b0b2a032a03120a0b5a372b052b2a072a02150)) = box30328_24_gram560_run0 := by decide +kernel

private theorem box30328_24_gram560_run : box30328_24_gram559_left.bind (run row30328Orientation.signs 22 0x53b7b3a032a0a37232a0a37272a032a0a0b571a5a372b052a1b0b2a032a03120a0b5a372b052b2a072a02150) = box30328_24_gram560_run0 :=
  box30328_24_gram560_run0_eq

private def box30328_24_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram560_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram560_left : Option (Grid 12) := box30328_24_gram560_leftRows.map Grid.ofRows
private theorem box30328_24_gram560_left_eq : splitChild? row30328Orientation.signs box30328_24_gram560_run0 0 0 0 7 (128860601135484) false = box30328_24_gram560_left := by decide +kernel

private def box30328_24_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram560_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram560_right : Option (Grid 12) := box30328_24_gram560_rightRows.map Grid.ofRows
private theorem box30328_24_gram560_right_eq : splitChild? row30328Orientation.signs box30328_24_gram560_run0 0 0 0 7 (128860601135484) true = box30328_24_gram560_right := by decide +kernel

private def box30328_24_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram560_left.bind (run row30328Orientation.signs 32 0x706360526370763063b8658386526052658363b882b6825386a08230a8b78073a853875363705310321053b76052b3a031707130a6726572a372317272a07120))).map Grid.toRows)
private def box30328_24_gram561_run0 : Option (Grid 12) := box30328_24_gram561_run0Rows.map Grid.ofRows
private theorem box30328_24_gram561_run0_eq : (box30328_24_gram560_left.bind (run row30328Orientation.signs 32 0x706360526370763063b8658386526052658363b882b6825386a08230a8b78073a853875363705310321053b76052b3a031707130a6726572a372317272a07120)) = box30328_24_gram561_run0 := by decide +kernel

private theorem box30328_24_gram561_run : box30328_24_gram560_left.bind (run row30328Orientation.signs 32 0x706360526370763063b8658386526052658363b882b6825386a08230a8b78073a853875363705310321053b76052b3a031707130a6726572a372317272a07120) = box30328_24_gram561_run0 :=
  box30328_24_gram561_run0_eq

def box30328_24_gram561 : Tree 12 := .close 32 0x706360526370763063b8658386526052658363b882b6825386a08230a8b78073a853875363705310321053b76052b3a031707130a6726572a372317272a07120
private theorem box30328_24_gram561_checked : box30328_24_gram561.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram560_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram561_run (by decide +kernel)

private def box30328_24_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram560_right.bind (run row30328Orientation.signs 24 0xb086807387b086b086a080b68073b052605287b086a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230))).map Grid.toRows)
private def box30328_24_gram562_run0 : Option (Grid 12) := box30328_24_gram562_run0Rows.map Grid.ofRows
private theorem box30328_24_gram562_run0_eq : (box30328_24_gram560_right.bind (run row30328Orientation.signs 24 0xb086807387b086b086a080b68073b052605287b086a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230)) = box30328_24_gram562_run0 := by decide +kernel

private theorem box30328_24_gram562_run : box30328_24_gram560_right.bind (run row30328Orientation.signs 24 0xb086807387b086b086a080b68073b052605287b086a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230) = box30328_24_gram562_run0 :=
  box30328_24_gram562_run0_eq

def box30328_24_gram562 : Tree 12 := .close 24 0xb086807387b086b086a080b68073b052605287b086a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230
private theorem box30328_24_gram562_checked : box30328_24_gram562.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram560_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram562_run (by decide +kernel)

def box30328_24_gram560 : Tree 12 := .split 22 0x53b7b3a032a0a37232a0a37272a032a0a0b571a5a372b052a1b0b2a032a03120a0b5a372b052b2a072a02150 0 7 (128860601135484) box30328_24_gram561 box30328_24_gram562
private theorem box30328_24_gram560_checked : box30328_24_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram559_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram560_run box30328_24_gram560_left_eq box30328_24_gram560_right_eq box30328_24_gram561_checked box30328_24_gram562_checked

private def box30328_24_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram559_right.bind (run row30328Orientation.signs 32 0x652060b8658780b6b08680736073805287b086b086708250873063b882b680b68073b05287b086a0b3a0b2a06370a8b782738073a853a372605287b065a032a0a0b5b0a5a6726572a372b0526052b2a053707250))).map Grid.toRows)
private def box30328_24_gram563_run0 : Option (Grid 12) := box30328_24_gram563_run0Rows.map Grid.ofRows
private theorem box30328_24_gram563_run0_eq : (box30328_24_gram559_right.bind (run row30328Orientation.signs 32 0x652060b8658780b6b08680736073805287b086b086708250873063b882b680b68073b05287b086a0b3a0b2a06370a8b782738073a853a372605287b065a032a0a0b5b0a5a6726572a372b0526052b2a053707250)) = box30328_24_gram563_run0 := by decide +kernel

private def box30328_24_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram563_run0.bind (run row30328Orientation.signs 10 0x652060b8658780b6b08680736073805287b086b0))).map Grid.toRows)
private def box30328_24_gram563_run32 : Option (Grid 12) := box30328_24_gram563_run32Rows.map Grid.ofRows
private theorem box30328_24_gram563_run32_eq : (box30328_24_gram563_run0.bind (run row30328Orientation.signs 10 0x652060b8658780b6b08680736073805287b086b0)) = box30328_24_gram563_run32 := by decide +kernel

private theorem box30328_24_gram563_run : box30328_24_gram559_right.bind (run row30328Orientation.signs 42 0x652060b8658780b6b08680736073805287b086b086708250873063b882b680b68073b05287b086a0b3a0b2a06370a8b782738073a853a372605287b065a032a0a0b5b0a5a6726572a372b0526052b2a053707250) = box30328_24_gram563_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x652060b8658780b6b08680736073805287b086b086708250873063b882b680b68073b05287b086a0b3a0b2a06370a8b782738073a853a372605287b065a032a0a0b5b0a5a6726572a372b0526052b2a053707250 box30328_24_gram563_run0_eq (box30328_24_gram563_run32_eq)

def box30328_24_gram563 : Tree 12 := .close 42 0x652060b8658780b6b08680736073805287b086b086708250873063b882b680b68073b05287b086a0b3a0b2a06370a8b782738073a853a372605287b065a032a0a0b5b0a5a6726572a372b0526052b2a053707250
private theorem box30328_24_gram563_checked : box30328_24_gram563.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram559_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram563_run (by decide +kernel)

def box30328_24_gram559 : Tree 12 := .split 9 0xa0b56572b052b2a0a0b5b052b2a5b0a5ba75 0 5 (151587809946824) box30328_24_gram560 box30328_24_gram563
private theorem box30328_24_gram559_checked : box30328_24_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram558_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram559_run box30328_24_gram559_left_eq box30328_24_gram559_right_eq box30328_24_gram560_checked box30328_24_gram563_checked

private def box30328_24_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram558_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_24_gram564_run0 : Option (Grid 12) := box30328_24_gram564_run0Rows.map Grid.ofRows
private theorem box30328_24_gram564_run0_eq : (box30328_24_gram558_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75)) = box30328_24_gram564_run0 := by decide +kernel

private theorem box30328_24_gram564_run : box30328_24_gram558_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75) = box30328_24_gram564_run0 :=
  box30328_24_gram564_run0_eq

private def box30328_24_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram564_run0 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram564_left : Option (Grid 12) := box30328_24_gram564_leftRows.map Grid.ofRows
private theorem box30328_24_gram564_left_eq : splitChild? row30328Orientation.signs box30328_24_gram564_run0 0 0 0 5 (151587809946824) false = box30328_24_gram564_left := by decide +kernel

private def box30328_24_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram564_run0 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram564_right : Option (Grid 12) := box30328_24_gram564_rightRows.map Grid.ofRows
private theorem box30328_24_gram564_right_eq : splitChild? row30328Orientation.signs box30328_24_gram564_run0 0 0 0 5 (151587809946824) true = box30328_24_gram564_right := by decide +kernel

private def box30328_24_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram564_left.bind (run row30328Orientation.signs 6 0x72a0a0b5b0a5b052b2a62150))).map Grid.toRows)
private def box30328_24_gram565_run0 : Option (Grid 12) := box30328_24_gram565_run0Rows.map Grid.ofRows
private theorem box30328_24_gram565_run0_eq : (box30328_24_gram564_left.bind (run row30328Orientation.signs 6 0x72a0a0b5b0a5b052b2a62150)) = box30328_24_gram565_run0 := by decide +kernel

private theorem box30328_24_gram565_run : box30328_24_gram564_left.bind (run row30328Orientation.signs 6 0x72a0a0b5b0a5b052b2a62150) = box30328_24_gram565_run0 :=
  box30328_24_gram565_run0_eq

private def box30328_24_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram565_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram565_left : Option (Grid 12) := box30328_24_gram565_leftRows.map Grid.ofRows
private theorem box30328_24_gram565_left_eq : splitChild? row30328Orientation.signs box30328_24_gram565_run0 0 0 0 7 (128860601135484) false = box30328_24_gram565_left := by decide +kernel

private def box30328_24_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram565_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram565_right : Option (Grid 12) := box30328_24_gram565_rightRows.map Grid.ofRows
private theorem box30328_24_gram565_right_eq : splitChild? row30328Orientation.signs box30328_24_gram565_run0 0 0 0 7 (128860601135484) true = box30328_24_gram565_right := by decide +kernel

private def box30328_24_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram565_left.bind (run row30328Orientation.signs 32 0x653263b8658386536372653272a0321063b853b7867387536372a07272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572a172b052b271b3a072a03170713071a5a372a1723172a072b052b27172a032a071a5b0a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_24_gram566_run0 : Option (Grid 12) := box30328_24_gram566_run0Rows.map Grid.ofRows
private theorem box30328_24_gram566_run0_eq : (box30328_24_gram565_left.bind (run row30328Orientation.signs 32 0x653263b8658386536372653272a0321063b853b7867387536372a07272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572a172b052b271b3a072a03170713071a5a372a1723172a072b052b27172a032a071a5b0a5a372a172a07272a0327071203120)) = box30328_24_gram566_run0 := by decide +kernel

private def box30328_24_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram566_run0.bind (run row30328Orientation.signs 23 0x653263b8658386536372653272a0321063b853b7867387536372a07272a0b3703170b3105310321063b853b7a2b5))).map Grid.toRows)
private def box30328_24_gram566_run32 : Option (Grid 12) := box30328_24_gram566_run32Rows.map Grid.ofRows
private theorem box30328_24_gram566_run32_eq : (box30328_24_gram566_run0.bind (run row30328Orientation.signs 23 0x653263b8658386536372653272a0321063b853b7867387536372a07272a0b3703170b3105310321063b853b7a2b5)) = box30328_24_gram566_run32 := by decide +kernel

private theorem box30328_24_gram566_run : box30328_24_gram565_left.bind (run row30328Orientation.signs 55 0x653263b8658386536372653272a0321063b853b7867387536372a07272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572a172b052b271b3a072a03170713071a5a372a1723172a072b052b27172a032a071a5b0a5a372a172a07272a0327071203120) = box30328_24_gram566_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x653263b8658386536372653272a0321063b853b7867387536372a07272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572a172b052b271b3a072a03170713071a5a372a1723172a072b052b27172a032a071a5b0a5a372a172a07272a0327071203120 box30328_24_gram566_run0_eq (box30328_24_gram566_run32_eq)

def box30328_24_gram566 : Tree 12 := .close 55 0x653263b8658386536372653272a0321063b853b7867387536372a07272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572a172b052b271b3a072a03170713071a5a372a1723172a072b052b27172a032a071a5b0a5a372a172a07272a0327071203120
private theorem box30328_24_gram566_checked : box30328_24_gram566.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram565_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram566_run (by decide +kernel)

private def box30328_24_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram565_right.bind (run row30328Orientation.signs 32 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a172a072b0526052a8b0b2a072a07120b2a7b0a5a07380736572a072327072303120))).map Grid.toRows)
private def box30328_24_gram567_run0 : Option (Grid 12) := box30328_24_gram567_run0Rows.map Grid.ofRows
private theorem box30328_24_gram567_run0_eq : (box30328_24_gram565_right.bind (run row30328Orientation.signs 32 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a172a072b0526052a8b0b2a072a07120b2a7b0a5a07380736572a072327072303120)) = box30328_24_gram567_run0 := by decide +kernel

private def box30328_24_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram567_run0.bind (run row30328Orientation.signs 22 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275))).map Grid.toRows)
private def box30328_24_gram567_run32 : Option (Grid 12) := box30328_24_gram567_run32Rows.map Grid.ofRows
private theorem box30328_24_gram567_run32_eq : (box30328_24_gram567_run0.bind (run row30328Orientation.signs 22 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275)) = box30328_24_gram567_run32 := by decide +kernel

private theorem box30328_24_gram567_run : box30328_24_gram565_right.bind (run row30328Orientation.signs 54 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a172a072b0526052a8b0b2a072a07120b2a7b0a5a07380736572a072327072303120) = box30328_24_gram567_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a172a072b0526052a8b0b2a072a07120b2a7b0a5a07380736572a072327072303120 box30328_24_gram567_run0_eq (box30328_24_gram567_run32_eq)

def box30328_24_gram567 : Tree 12 := .close 54 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a172a072b0526052a8b0b2a072a07120b2a7b0a5a07380736572a072327072303120
private theorem box30328_24_gram567_checked : box30328_24_gram567.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram565_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram567_run (by decide +kernel)

def box30328_24_gram565 : Tree 12 := .split 6 0x72a0a0b5b0a5b052b2a62150 0 7 (128860601135484) box30328_24_gram566 box30328_24_gram567
private theorem box30328_24_gram565_checked : box30328_24_gram565.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram564_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram565_run box30328_24_gram565_left_eq box30328_24_gram565_right_eq box30328_24_gram566_checked box30328_24_gram567_checked

private def box30328_24_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram564_right.bind (run row30328Orientation.signs 32 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a53172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5a1b0b3a0b2a0b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_24_gram568_run0 : Option (Grid 12) := box30328_24_gram568_run0Rows.map Grid.ofRows
private theorem box30328_24_gram568_run0_eq : (box30328_24_gram564_right.bind (run row30328Orientation.signs 32 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a53172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5a1b0b3a0b2a0b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150)) = box30328_24_gram568_run0 := by decide +kernel

private def box30328_24_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram568_run0.bind (run row30328Orientation.signs 32 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a53172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5))).map Grid.toRows)
private def box30328_24_gram568_run32 : Option (Grid 12) := box30328_24_gram568_run32Rows.map Grid.ofRows
private theorem box30328_24_gram568_run32_eq : (box30328_24_gram568_run0.bind (run row30328Orientation.signs 32 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a53172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5)) = box30328_24_gram568_run32 := by decide +kernel

private def box30328_24_gram568_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram568_run32.bind (run row30328Orientation.signs 27 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172))).map Grid.toRows)
private def box30328_24_gram568_run64 : Option (Grid 12) := box30328_24_gram568_run64Rows.map Grid.ofRows
private theorem box30328_24_gram568_run64_eq : (box30328_24_gram568_run32.bind (run row30328Orientation.signs 27 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172)) = box30328_24_gram568_run64 := by decide +kernel

private theorem box30328_24_gram568_run : box30328_24_gram564_right.bind (run row30328Orientation.signs 91 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a53172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5a1b0b3a0b2a0b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150) = box30328_24_gram568_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a53172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5a1b0b3a0b2a0b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150 box30328_24_gram568_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a53172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5 box30328_24_gram568_run32_eq (box30328_24_gram568_run64_eq))

private def box30328_24_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram568_run64 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram568_left : Option (Grid 12) := box30328_24_gram568_leftRows.map Grid.ofRows
private theorem box30328_24_gram568_left_eq : splitChild? row30328Orientation.signs box30328_24_gram568_run64 0 0 0 7 (128860601135484) false = box30328_24_gram568_left := by decide +kernel

private def box30328_24_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram568_run64 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram568_right : Option (Grid 12) := box30328_24_gram568_rightRows.map Grid.ofRows
private theorem box30328_24_gram568_right_eq : splitChild? row30328Orientation.signs box30328_24_gram568_run64 0 0 0 7 (128860601135484) true = box30328_24_gram568_right := by decide +kernel

private def box30328_24_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram568_left.bind (run row30328Orientation.signs 32 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a072a032a063b88673a3726372a072b052b3a072a032a0531063b853a7a2b58675b275876582a36572a372317272a032a08230))).map Grid.toRows)
private def box30328_24_gram569_run0 : Option (Grid 12) := box30328_24_gram569_run0Rows.map Grid.ofRows
private theorem box30328_24_gram569_run0_eq : (box30328_24_gram568_left.bind (run row30328Orientation.signs 32 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a072a032a063b88673a3726372a072b052b3a072a032a0531063b853a7a2b58675b275876582a36572a372317272a032a08230)) = box30328_24_gram569_run0 := by decide +kernel

private def box30328_24_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram569_run0.bind (run row30328Orientation.signs 9 0x76535382653232a063b853a782b6a2b5b275))).map Grid.toRows)
private def box30328_24_gram569_run32 : Option (Grid 12) := box30328_24_gram569_run32Rows.map Grid.ofRows
private theorem box30328_24_gram569_run32_eq : (box30328_24_gram569_run0.bind (run row30328Orientation.signs 9 0x76535382653232a063b853a782b6a2b5b275)) = box30328_24_gram569_run32 := by decide +kernel

private theorem box30328_24_gram569_run : box30328_24_gram568_left.bind (run row30328Orientation.signs 41 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a072a032a063b88673a3726372a072b052b3a072a032a0531063b853a7a2b58675b275876582a36572a372317272a032a08230) = box30328_24_gram569_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a072a032a063b88673a3726372a072b052b3a072a032a0531063b853a7a2b58675b275876582a36572a372317272a032a08230 box30328_24_gram569_run0_eq (box30328_24_gram569_run32_eq)

def box30328_24_gram569 : Tree 12 := .close 41 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a072a032a063b88673a3726372a072b052b3a072a032a0531063b853a7a2b58675b275876582a36572a372317272a032a08230
private theorem box30328_24_gram569_checked : box30328_24_gram569.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram568_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram569_run (by decide +kernel)

private def box30328_24_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram568_right.bind (run row30328Orientation.signs 32 0x87b08760865087307630652063b860b880b6b0a56583867380736372a072b052605287b0b3a0b2a072a032a0531063b8b2a7a0b5b0a58673a07380736572a3726372317287b0b3a032a07230))).map Grid.toRows)
private def box30328_24_gram570_run0 : Option (Grid 12) := box30328_24_gram570_run0Rows.map Grid.ofRows
private theorem box30328_24_gram570_run0_eq : (box30328_24_gram568_right.bind (run row30328Orientation.signs 32 0x87b08760865087307630652063b860b880b6b0a56583867380736372a072b052605287b0b3a0b2a072a032a0531063b8b2a7a0b5b0a58673a07380736572a3726372317287b0b3a032a07230)) = box30328_24_gram570_run0 := by decide +kernel

private def box30328_24_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram570_run0.bind (run row30328Orientation.signs 6 0x87b087608650873076306520))).map Grid.toRows)
private def box30328_24_gram570_run32 : Option (Grid 12) := box30328_24_gram570_run32Rows.map Grid.ofRows
private theorem box30328_24_gram570_run32_eq : (box30328_24_gram570_run0.bind (run row30328Orientation.signs 6 0x87b087608650873076306520)) = box30328_24_gram570_run32 := by decide +kernel

private theorem box30328_24_gram570_run : box30328_24_gram568_right.bind (run row30328Orientation.signs 38 0x87b08760865087307630652063b860b880b6b0a56583867380736372a072b052605287b0b3a0b2a072a032a0531063b8b2a7a0b5b0a58673a07380736572a3726372317287b0b3a032a07230) = box30328_24_gram570_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x87b08760865087307630652063b860b880b6b0a56583867380736372a072b052605287b0b3a0b2a072a032a0531063b8b2a7a0b5b0a58673a07380736572a3726372317287b0b3a032a07230 box30328_24_gram570_run0_eq (box30328_24_gram570_run32_eq)

def box30328_24_gram570 : Tree 12 := .close 38 0x87b08760865087307630652063b860b880b6b0a56583867380736372a072b052605287b0b3a0b2a072a032a0531063b8b2a7a0b5b0a58673a07380736572a3726372317287b0b3a032a07230
private theorem box30328_24_gram570_checked : box30328_24_gram570.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram568_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram570_run (by decide +kernel)

def box30328_24_gram568 : Tree 12 := .split 91 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a05310a3b753b7a2b571a5b0a5a67265723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a53172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5a1b0b3a0b2a0b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150 0 7 (128860601135484) box30328_24_gram569 box30328_24_gram570
private theorem box30328_24_gram568_checked : box30328_24_gram568.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram564_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram568_run box30328_24_gram568_left_eq box30328_24_gram568_right_eq box30328_24_gram569_checked box30328_24_gram570_checked

def box30328_24_gram564 : Tree 12 := .split 5 0xa8b765a7b3a787b5ba75 0 5 (151587809946824) box30328_24_gram565 box30328_24_gram568
private theorem box30328_24_gram564_checked : box30328_24_gram564.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram558_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram564_run box30328_24_gram564_left_eq box30328_24_gram564_right_eq box30328_24_gram565_checked box30328_24_gram568_checked

def box30328_24_gram558 : Tree 12 := .split 2 0x63723270 5 7 (-146494155052863) box30328_24_gram559 box30328_24_gram564
private theorem box30328_24_gram558_checked : box30328_24_gram558.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram557_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram558_run box30328_24_gram558_left_eq box30328_24_gram558_right_eq box30328_24_gram559_checked box30328_24_gram564_checked

private def box30328_24_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram557_right.bind (run row30328Orientation.signs 9 0xa072a85072a6b075a0738073a67265727230))).map Grid.toRows)
private def box30328_24_gram571_run0 : Option (Grid 12) := box30328_24_gram571_run0Rows.map Grid.ofRows
private theorem box30328_24_gram571_run0_eq : (box30328_24_gram557_right.bind (run row30328Orientation.signs 9 0xa072a85072a6b075a0738073a67265727230)) = box30328_24_gram571_run0 := by decide +kernel

private theorem box30328_24_gram571_run : box30328_24_gram557_right.bind (run row30328Orientation.signs 9 0xa072a85072a6b075a0738073a67265727230) = box30328_24_gram571_run0 :=
  box30328_24_gram571_run0_eq

private def box30328_24_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram571_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram571_left : Option (Grid 12) := box30328_24_gram571_leftRows.map Grid.ofRows
private theorem box30328_24_gram571_left_eq : splitChild? row30328Orientation.signs box30328_24_gram571_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram571_left := by decide +kernel

private def box30328_24_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram571_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram571_right : Option (Grid 12) := box30328_24_gram571_rightRows.map Grid.ofRows
private theorem box30328_24_gram571_right_eq : splitChild? row30328Orientation.signs box30328_24_gram571_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram571_right := by decide +kernel

private def box30328_24_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram571_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram572_run0 : Option (Grid 12) := box30328_24_gram572_run0Rows.map Grid.ofRows
private theorem box30328_24_gram572_run0_eq : (box30328_24_gram571_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram572_run0 := by decide +kernel

private theorem box30328_24_gram572_run : box30328_24_gram571_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram572_run0 :=
  box30328_24_gram572_run0_eq

def box30328_24_gram572 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram572_checked : box30328_24_gram572.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram571_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram572_run (by decide +kernel)

private def box30328_24_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram571_right.bind (run row30328Orientation.signs 26 0x8073805287b0825082b680b6b0a582738073b052605287b086a0b2a03270a8b7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0))).map Grid.toRows)
private def box30328_24_gram573_run0 : Option (Grid 12) := box30328_24_gram573_run0Rows.map Grid.ofRows
private theorem box30328_24_gram573_run0_eq : (box30328_24_gram571_right.bind (run row30328Orientation.signs 26 0x8073805287b0825082b680b6b0a582738073b052605287b086a0b2a03270a8b7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0)) = box30328_24_gram573_run0 := by decide +kernel

private theorem box30328_24_gram573_run : box30328_24_gram571_right.bind (run row30328Orientation.signs 26 0x8073805287b0825082b680b6b0a582738073b052605287b086a0b2a03270a8b7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0) = box30328_24_gram573_run0 :=
  box30328_24_gram573_run0_eq

def box30328_24_gram573 : Tree 12 := .close 26 0x8073805287b0825082b680b6b0a582738073b052605287b086a0b2a03270a8b7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0
private theorem box30328_24_gram573_checked : box30328_24_gram573.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram571_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram573_run (by decide +kernel)

def box30328_24_gram571 : Tree 12 := .split 9 0xa072a85072a6b075a0738073a67265727230 5 7 (-146494155052863) box30328_24_gram572 box30328_24_gram573
private theorem box30328_24_gram571_checked : box30328_24_gram571.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram557_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram571_run box30328_24_gram571_left_eq box30328_24_gram571_right_eq box30328_24_gram572_checked box30328_24_gram573_checked

def box30328_24_gram557 : Tree 12 := .split 0 0x0 0 7 (140224205541154) box30328_24_gram558 box30328_24_gram571
theorem box30328_24_gram557_checked : box30328_24_gram557.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram537_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram557_run box30328_24_gram557_left_eq box30328_24_gram557_right_eq box30328_24_gram558_checked box30328_24_gram571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
