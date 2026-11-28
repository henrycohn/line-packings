module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_28_gram707_run : box30328_28_gram685_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram685_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram685_right

private def box30328_28_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram685_right 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram707_left : Option (Grid 12) := box30328_28_gram707_leftRows.map Grid.ofRows
private theorem box30328_28_gram707_left_eq : splitChild? row30328Orientation.signs box30328_28_gram685_right 0 0 0 7 (141507325715165) false = box30328_28_gram707_left := by decide +kernel

private def box30328_28_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram685_right 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram707_right : Option (Grid 12) := box30328_28_gram707_rightRows.map Grid.ofRows
private theorem box30328_28_gram707_right_eq : splitChild? row30328Orientation.signs box30328_28_gram685_right 0 0 0 7 (141507325715165) true = box30328_28_gram707_right := by decide +kernel

private def box30328_28_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram707_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_28_gram708_run0 : Option (Grid 12) := box30328_28_gram708_run0Rows.map Grid.ofRows
private theorem box30328_28_gram708_run0_eq : (box30328_28_gram707_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_28_gram708_run0 := by decide +kernel

private theorem box30328_28_gram708_run : box30328_28_gram707_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_28_gram708_run0 :=
  box30328_28_gram708_run0_eq

private def box30328_28_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram708_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram708_left : Option (Grid 12) := box30328_28_gram708_leftRows.map Grid.ofRows
private theorem box30328_28_gram708_left_eq : splitChild? row30328Orientation.signs box30328_28_gram708_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram708_left := by decide +kernel

private def box30328_28_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram708_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram708_right : Option (Grid 12) := box30328_28_gram708_rightRows.map Grid.ofRows
private theorem box30328_28_gram708_right_eq : splitChild? row30328Orientation.signs box30328_28_gram708_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram708_right := by decide +kernel

private def box30328_28_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram708_left.bind (run row30328Orientation.signs 14 0xb2a0b052b2a0a0b56572a372b052b2a072a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_28_gram709_run0 : Option (Grid 12) := box30328_28_gram709_run0Rows.map Grid.ofRows
private theorem box30328_28_gram709_run0_eq : (box30328_28_gram708_left.bind (run row30328Orientation.signs 14 0xb2a0b052b2a0a0b56572a372b052b2a072a0b0a7a0b5b0a5ba75b075)) = box30328_28_gram709_run0 := by decide +kernel

private theorem box30328_28_gram709_run : box30328_28_gram708_left.bind (run row30328Orientation.signs 14 0xb2a0b052b2a0a0b56572a372b052b2a072a0b0a7a0b5b0a5ba75b075) = box30328_28_gram709_run0 :=
  box30328_28_gram709_run0_eq

private def box30328_28_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram709_run0 0 0 0 5 (152780222060810) false).map Grid.toRows)
private def box30328_28_gram709_left : Option (Grid 12) := box30328_28_gram709_leftRows.map Grid.ofRows
private theorem box30328_28_gram709_left_eq : splitChild? row30328Orientation.signs box30328_28_gram709_run0 0 0 0 5 (152780222060810) false = box30328_28_gram709_left := by decide +kernel

private def box30328_28_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram709_run0 0 0 0 5 (152780222060810) true).map Grid.toRows)
private def box30328_28_gram709_right : Option (Grid 12) := box30328_28_gram709_rightRows.map Grid.ofRows
private theorem box30328_28_gram709_right_eq : splitChild? row30328Orientation.signs box30328_28_gram709_run0 0 0 0 5 (152780222060810) true = box30328_28_gram709_right := by decide +kernel

private def box30328_28_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram709_left.bind (run row30328Orientation.signs 15 0x32a0a37232a072b571a5a3726052a1b0b2a072a032a03120a0b5b0522150))).map Grid.toRows)
private def box30328_28_gram710_run0 : Option (Grid 12) := box30328_28_gram710_run0Rows.map Grid.ofRows
private theorem box30328_28_gram710_run0_eq : (box30328_28_gram709_left.bind (run row30328Orientation.signs 15 0x32a0a37232a072b571a5a3726052a1b0b2a072a032a03120a0b5b0522150)) = box30328_28_gram710_run0 := by decide +kernel

private theorem box30328_28_gram710_run : box30328_28_gram709_left.bind (run row30328Orientation.signs 15 0x32a0a37232a072b571a5a3726052a1b0b2a072a032a03120a0b5b0522150) = box30328_28_gram710_run0 :=
  box30328_28_gram710_run0_eq

private def box30328_28_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram710_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram710_left : Option (Grid 12) := box30328_28_gram710_leftRows.map Grid.ofRows
private theorem box30328_28_gram710_left_eq : splitChild? row30328Orientation.signs box30328_28_gram710_run0 0 0 0 7 (130234429369519) false = box30328_28_gram710_left := by decide +kernel

private def box30328_28_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram710_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram710_right : Option (Grid 12) := box30328_28_gram710_rightRows.map Grid.ofRows
private theorem box30328_28_gram710_right_eq : splitChild? row30328Orientation.signs box30328_28_gram710_run0 0 0 0 7 (130234429369519) true = box30328_28_gram710_right := by decide +kernel

private def box30328_28_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram710_left.bind (run row30328Orientation.signs 32 0x65206587607387636370873063b880b68653605286a065a063b865838673a853a8b0531063b8a8b786738073317287b032a0873063b8a372805282b686a032a08230a8b78073a8538753a372531053b7b370637031726052b3a032a0a6726572a37272a0))).map Grid.toRows)
private def box30328_28_gram711_run0 : Option (Grid 12) := box30328_28_gram711_run0Rows.map Grid.ofRows
private theorem box30328_28_gram711_run0_eq : (box30328_28_gram710_left.bind (run row30328Orientation.signs 32 0x65206587607387636370873063b880b68653605286a065a063b865838673a853a8b0531063b8a8b786738073317287b032a0873063b8a372805282b686a032a08230a8b78073a8538753a372531053b7b370637031726052b3a032a0a6726572a37272a0)) = box30328_28_gram711_run0 := by decide +kernel

private def box30328_28_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram711_run0.bind (run row30328Orientation.signs 18 0x65206587607387636370873063b880b68653605286a065a063b865838673a853a8b05310))).map Grid.toRows)
private def box30328_28_gram711_run32 : Option (Grid 12) := box30328_28_gram711_run32Rows.map Grid.ofRows
private theorem box30328_28_gram711_run32_eq : (box30328_28_gram711_run0.bind (run row30328Orientation.signs 18 0x65206587607387636370873063b880b68653605286a065a063b865838673a853a8b05310)) = box30328_28_gram711_run32 := by decide +kernel

private theorem box30328_28_gram711_run : box30328_28_gram710_left.bind (run row30328Orientation.signs 50 0x65206587607387636370873063b880b68653605286a065a063b865838673a853a8b0531063b8a8b786738073317287b032a0873063b8a372805282b686a032a08230a8b78073a8538753a372531053b7b370637031726052b3a032a0a6726572a37272a0) = box30328_28_gram711_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x65206587607387636370873063b880b68653605286a065a063b865838673a853a8b0531063b8a8b786738073317287b032a0873063b8a372805282b686a032a08230a8b78073a8538753a372531053b7b370637031726052b3a032a0a6726572a37272a0 box30328_28_gram711_run0_eq (box30328_28_gram711_run32_eq)

def box30328_28_gram711 : Tree 12 := .close 50 0x65206587607387636370873063b880b68653605286a065a063b865838673a853a8b0531063b8a8b786738073317287b032a0873063b8a372805282b686a032a08230a8b78073a8538753a372531053b7b370637031726052b3a032a0a6726572a37272a0
private theorem box30328_28_gram711_checked : box30328_28_gram711.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram710_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram711_run (by decide +kernel)

private def box30328_28_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram710_right.bind (run row30328Orientation.signs 26 0xb08680736073b052605287b086b086a0b2a063b8a8b7b2a780b6b0a58673a0738073a853875365726372b3525370327072507230))).map Grid.toRows)
private def box30328_28_gram712_run0 : Option (Grid 12) := box30328_28_gram712_run0Rows.map Grid.ofRows
private theorem box30328_28_gram712_run0_eq : (box30328_28_gram710_right.bind (run row30328Orientation.signs 26 0xb08680736073b052605287b086b086a0b2a063b8a8b7b2a780b6b0a58673a0738073a853875365726372b3525370327072507230)) = box30328_28_gram712_run0 := by decide +kernel

private theorem box30328_28_gram712_run : box30328_28_gram710_right.bind (run row30328Orientation.signs 26 0xb08680736073b052605287b086b086a0b2a063b8a8b7b2a780b6b0a58673a0738073a853875365726372b3525370327072507230) = box30328_28_gram712_run0 :=
  box30328_28_gram712_run0_eq

def box30328_28_gram712 : Tree 12 := .close 26 0xb08680736073b052605287b086b086a0b2a063b8a8b7b2a780b6b0a58673a0738073a853875365726372b3525370327072507230
private theorem box30328_28_gram712_checked : box30328_28_gram712.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram710_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram712_run (by decide +kernel)

def box30328_28_gram710 : Tree 12 := .split 15 0x32a0a37232a072b571a5a3726052a1b0b2a072a032a03120a0b5b0522150 0 7 (130234429369519) box30328_28_gram711 box30328_28_gram712
private theorem box30328_28_gram710_checked : box30328_28_gram710.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram709_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram710_run box30328_28_gram710_left_eq box30328_28_gram710_right_eq box30328_28_gram711_checked box30328_28_gram712_checked

private def box30328_28_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram709_right.bind (run row30328Orientation.signs 24 0x763063b860b880b68073605287b086b086a0b3a0a8b7a0b5b0a58073a8538753a6726572a372b052605232a053707250))).map Grid.toRows)
private def box30328_28_gram713_run0 : Option (Grid 12) := box30328_28_gram713_run0Rows.map Grid.ofRows
private theorem box30328_28_gram713_run0_eq : (box30328_28_gram709_right.bind (run row30328Orientation.signs 24 0x763063b860b880b68073605287b086b086a0b3a0a8b7a0b5b0a58073a8538753a6726572a372b052605232a053707250)) = box30328_28_gram713_run0 := by decide +kernel

private theorem box30328_28_gram713_run : box30328_28_gram709_right.bind (run row30328Orientation.signs 24 0x763063b860b880b68073605287b086b086a0b3a0a8b7a0b5b0a58073a8538753a6726572a372b052605232a053707250) = box30328_28_gram713_run0 :=
  box30328_28_gram713_run0_eq

def box30328_28_gram713 : Tree 12 := .close 24 0x763063b860b880b68073605287b086b086a0b3a0a8b7a0b5b0a58073a8538753a6726572a372b052605232a053707250
private theorem box30328_28_gram713_checked : box30328_28_gram713.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram709_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram713_run (by decide +kernel)

def box30328_28_gram709 : Tree 12 := .split 14 0xb2a0b052b2a0a0b56572a372b052b2a072a0b0a7a0b5b0a5ba75b075 0 5 (152780222060810) box30328_28_gram710 box30328_28_gram713
private theorem box30328_28_gram709_checked : box30328_28_gram709.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram708_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram709_run box30328_28_gram709_left_eq box30328_28_gram709_right_eq box30328_28_gram710_checked box30328_28_gram713_checked

private def box30328_28_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram708_right.bind (run row30328Orientation.signs 8 0xb2a6a0b58073b3a7b0a787b5a0b5ba75))).map Grid.toRows)
private def box30328_28_gram714_run0 : Option (Grid 12) := box30328_28_gram714_run0Rows.map Grid.ofRows
private theorem box30328_28_gram714_run0_eq : (box30328_28_gram708_right.bind (run row30328Orientation.signs 8 0xb2a6a0b58073b3a7b0a787b5a0b5ba75)) = box30328_28_gram714_run0 := by decide +kernel

private theorem box30328_28_gram714_run : box30328_28_gram708_right.bind (run row30328Orientation.signs 8 0xb2a6a0b58073b3a7b0a787b5a0b5ba75) = box30328_28_gram714_run0 :=
  box30328_28_gram714_run0_eq

private def box30328_28_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram714_run0 0 0 0 5 (152780222060810) false).map Grid.toRows)
private def box30328_28_gram714_left : Option (Grid 12) := box30328_28_gram714_leftRows.map Grid.ofRows
private theorem box30328_28_gram714_left_eq : splitChild? row30328Orientation.signs box30328_28_gram714_run0 0 0 0 5 (152780222060810) false = box30328_28_gram714_left := by decide +kernel

private def box30328_28_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram714_run0 0 0 0 5 (152780222060810) true).map Grid.toRows)
private def box30328_28_gram714_right : Option (Grid 12) := box30328_28_gram714_rightRows.map Grid.ofRows
private theorem box30328_28_gram714_right_eq : splitChild? row30328Orientation.signs box30328_28_gram714_run0 0 0 0 5 (152780222060810) true = box30328_28_gram714_right := by decide +kernel

private def box30328_28_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram714_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150))).map Grid.toRows)
private def box30328_28_gram715_run0 : Option (Grid 12) := box30328_28_gram715_run0Rows.map Grid.ofRows
private theorem box30328_28_gram715_run0_eq : (box30328_28_gram714_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150)) = box30328_28_gram715_run0 := by decide +kernel

private theorem box30328_28_gram715_run : box30328_28_gram714_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150) = box30328_28_gram715_run0 :=
  box30328_28_gram715_run0_eq

private def box30328_28_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram715_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram715_left : Option (Grid 12) := box30328_28_gram715_leftRows.map Grid.ofRows
private theorem box30328_28_gram715_left_eq : splitChild? row30328Orientation.signs box30328_28_gram715_run0 0 0 0 7 (130234429369519) false = box30328_28_gram715_left := by decide +kernel

private def box30328_28_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram715_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram715_right : Option (Grid 12) := box30328_28_gram715_rightRows.map Grid.ofRows
private theorem box30328_28_gram715_right_eq : splitChild? row30328Orientation.signs box30328_28_gram715_run0 0 0 0 7 (130234429369519) true = box30328_28_gram715_right := by decide +kernel

private def box30328_28_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram715_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a031708230713053103210a8b753b7a2b5b1a571a58073a8538753a672a172a0726072b271b3a072a031707130531053b7a2b5b1a571a5a1723172b052b271b3a032a07130b1a571a5b073a372a1723172a072b052b271b3a072a032a07130b1a571a5a372a1723172a07272a032a071a5a372a172a07272a0a07272a0327071203120))).map Grid.toRows)
private def box30328_28_gram716_run0 : Option (Grid 12) := box30328_28_gram716_run0Rows.map Grid.ofRows
private theorem box30328_28_gram716_run0_eq : (box30328_28_gram715_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a031708230713053103210a8b753b7a2b5b1a571a58073a8538753a672a172a0726072b271b3a072a031707130531053b7a2b5b1a571a5a1723172b052b271b3a032a07130b1a571a5b073a372a1723172a072b052b271b3a072a032a07130b1a571a5a372a1723172a07272a032a071a5a372a172a07272a0a07272a0327071203120)) = box30328_28_gram716_run0 := by decide +kernel

private def box30328_28_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram716_run0.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a031708230713053103210a8b753b7a2b5b1a571a58073a8538753a672a172a0726072b271b3a072a031707130531053b7a2b5b1a571a5a1723172b052b271b3a032a0))).map Grid.toRows)
private def box30328_28_gram716_run32 : Option (Grid 12) := box30328_28_gram716_run32Rows.map Grid.ofRows
private theorem box30328_28_gram716_run32_eq : (box30328_28_gram716_run0.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a031708230713053103210a8b753b7a2b5b1a571a58073a8538753a672a172a0726072b271b3a072a031707130531053b7a2b5b1a571a5a1723172b052b271b3a032a0)) = box30328_28_gram716_run32 := by decide +kernel

private def box30328_28_gram716_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram716_run32.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a03170))).map Grid.toRows)
private def box30328_28_gram716_run64 : Option (Grid 12) := box30328_28_gram716_run64Rows.map Grid.ofRows
private theorem box30328_28_gram716_run64_eq : (box30328_28_gram716_run32.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a03170)) = box30328_28_gram716_run64 := by decide +kernel

private def box30328_28_gram716_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram716_run64.bind (run row30328Orientation.signs 7 0x76535382653263b853b782b68653))).map Grid.toRows)
private def box30328_28_gram716_run96 : Option (Grid 12) := box30328_28_gram716_run96Rows.map Grid.ofRows
private theorem box30328_28_gram716_run96_eq : (box30328_28_gram716_run64.bind (run row30328Orientation.signs 7 0x76535382653263b853b782b68653)) = box30328_28_gram716_run96 := by decide +kernel

private theorem box30328_28_gram716_run : box30328_28_gram715_left.bind (run row30328Orientation.signs 103 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a031708230713053103210a8b753b7a2b5b1a571a58073a8538753a672a172a0726072b271b3a072a031707130531053b7a2b5b1a571a5a1723172b052b271b3a032a07130b1a571a5b073a372a1723172a072b052b271b3a072a032a07130b1a571a5a372a1723172a07272a032a071a5a372a172a07272a0a07272a0327071203120) = box30328_28_gram716_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a031708230713053103210a8b753b7a2b5b1a571a58073a8538753a672a172a0726072b271b3a072a031707130531053b7a2b5b1a571a5a1723172b052b271b3a032a07130b1a571a5b073a372a1723172a072b052b271b3a072a032a07130b1a571a5a372a1723172a07272a032a071a5a372a172a07272a0a07272a0327071203120 box30328_28_gram716_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a031708230713053103210a8b753b7a2b5b1a571a58073a8538753a672a172a0726072b271b3a072a031707130531053b7a2b5b1a571a5a1723172b052b271b3a032a0 box30328_28_gram716_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a03170 box30328_28_gram716_run64_eq (box30328_28_gram716_run96_eq)))

def box30328_28_gram716 : Tree 12 := .close 103 0x76535382653263b853b782b6865382536372653272a0b37063b853b78673b073875365726372a07272a0b370b310321063b853b7a2b5b3a5b1a5b275a175b073a372b352b052b27186a072a031708230713053103210a8b753b7a2b5b1a571a58073a8538753a672a172a0726072b271b3a072a031707130531053b7a2b5b1a571a5a1723172b052b271b3a032a07130b1a571a5b073a372a1723172a072b052b271b3a072a032a07130b1a571a5a372a1723172a07272a032a071a5a372a172a07272a0a07272a0327071203120
private theorem box30328_28_gram716_checked : box30328_28_gram716.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram715_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram716_run (by decide +kernel)

private def box30328_28_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram715_right.bind (run row30328Orientation.signs 32 0x8563538263727632653272a032a0531063b853a782b6a2b5b2758253a3723172a07286a0b3a072a032a0825082305310a8b753a7b2a7a2b571a5b2758073a672a372a1723172a072b0526052a8b087b0b2a072a032a07120b2a7a0b5b0a5a07380736572a37232707230))).map Grid.toRows)
private def box30328_28_gram717_run0 : Option (Grid 12) := box30328_28_gram717_run0Rows.map Grid.ofRows
private theorem box30328_28_gram717_run0_eq : (box30328_28_gram715_right.bind (run row30328Orientation.signs 32 0x8563538263727632653272a032a0531063b853a782b6a2b5b2758253a3723172a07286a0b3a072a032a0825082305310a8b753a7b2a7a2b571a5b2758073a672a372a1723172a072b0526052a8b087b0b2a072a032a07120b2a7a0b5b0a5a07380736572a37232707230)) = box30328_28_gram717_run0 := by decide +kernel

private def box30328_28_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram717_run0.bind (run row30328Orientation.signs 21 0x8563538263727632653272a032a0531063b853a782b6a2b5b2758253a3723172a07286a0b3a072a032a0))).map Grid.toRows)
private def box30328_28_gram717_run32 : Option (Grid 12) := box30328_28_gram717_run32Rows.map Grid.ofRows
private theorem box30328_28_gram717_run32_eq : (box30328_28_gram717_run0.bind (run row30328Orientation.signs 21 0x8563538263727632653272a032a0531063b853a782b6a2b5b2758253a3723172a07286a0b3a072a032a0)) = box30328_28_gram717_run32 := by decide +kernel

private theorem box30328_28_gram717_run : box30328_28_gram715_right.bind (run row30328Orientation.signs 53 0x8563538263727632653272a032a0531063b853a782b6a2b5b2758253a3723172a07286a0b3a072a032a0825082305310a8b753a7b2a7a2b571a5b2758073a672a372a1723172a072b0526052a8b087b0b2a072a032a07120b2a7a0b5b0a5a07380736572a37232707230) = box30328_28_gram717_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x8563538263727632653272a032a0531063b853a782b6a2b5b2758253a3723172a07286a0b3a072a032a0825082305310a8b753a7b2a7a2b571a5b2758073a672a372a1723172a072b0526052a8b087b0b2a072a032a07120b2a7a0b5b0a5a07380736572a37232707230 box30328_28_gram717_run0_eq (box30328_28_gram717_run32_eq)

def box30328_28_gram717 : Tree 12 := .close 53 0x8563538263727632653272a032a0531063b853a782b6a2b5b2758253a3723172a07286a0b3a072a032a0825082305310a8b753a7b2a7a2b571a5b2758073a672a372a1723172a072b0526052a8b087b0b2a072a032a07120b2a7a0b5b0a5a07380736572a37232707230
private theorem box30328_28_gram717_checked : box30328_28_gram717.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram715_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram717_run (by decide +kernel)

def box30328_28_gram715 : Tree 12 := .split 4 0x72a0a0b5b0522150 0 7 (130234429369519) box30328_28_gram716 box30328_28_gram717
private theorem box30328_28_gram715_checked : box30328_28_gram715.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram714_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram715_run box30328_28_gram715_left_eq box30328_28_gram715_right_eq box30328_28_gram716_checked box30328_28_gram717_checked

private def box30328_28_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram714_right.bind (run row30328Orientation.signs 32 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052605286a065a0b3a032a063708250531063b853b782b6a2b5a0b58073a6726572a3723172b0526052a8b087b086a0b3a0b2a082a072a032a0823071303120a8b7a2b5a0b571a5b0a58073a6726572a372b0526052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a0b5b0a5a372b0522150))).map Grid.toRows)
private def box30328_28_gram718_run0 : Option (Grid 12) := box30328_28_gram718_run0Rows.map Grid.ofRows
private theorem box30328_28_gram718_run0_eq : (box30328_28_gram714_right.bind (run row30328Orientation.signs 32 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052605286a065a0b3a032a063708250531063b853b782b6a2b5a0b58073a6726572a3723172b0526052a8b087b086a0b3a0b2a082a072a032a0823071303120a8b7a2b5a0b571a5b0a58073a6726572a372b0526052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a0b5b0a5a372b0522150)) = box30328_28_gram718_run0 := by decide +kernel

private def box30328_28_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram718_run0.bind (run row30328Orientation.signs 32 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052605286a065a0b3a032a063708250531063b853b782b6a2b5a0b58073a6726572a3723172b0526052a8b087b086a0b3a0b2a082a072a032a0823071303120a8b7))).map Grid.toRows)
private def box30328_28_gram718_run32 : Option (Grid 12) := box30328_28_gram718_run32Rows.map Grid.ofRows
private theorem box30328_28_gram718_run32_eq : (box30328_28_gram718_run0.bind (run row30328Orientation.signs 32 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052605286a065a0b3a032a063708250531063b853b782b6a2b5a0b58073a6726572a3723172b0526052a8b087b086a0b3a0b2a082a072a032a0823071303120a8b7)) = box30328_28_gram718_run32 := by decide +kernel

private def box30328_28_gram718_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram718_run32.bind (run row30328Orientation.signs 21 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052))).map Grid.toRows)
private def box30328_28_gram718_run64 : Option (Grid 12) := box30328_28_gram718_run64Rows.map Grid.ofRows
private theorem box30328_28_gram718_run64_eq : (box30328_28_gram718_run32.bind (run row30328Orientation.signs 21 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052)) = box30328_28_gram718_run64 := by decide +kernel

private theorem box30328_28_gram718_run : box30328_28_gram714_right.bind (run row30328Orientation.signs 85 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052605286a065a0b3a032a063708250531063b853b782b6a2b5a0b58073a6726572a3723172b0526052a8b087b086a0b3a0b2a082a072a032a0823071303120a8b7a2b5a0b571a5b0a58073a6726572a372b0526052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a0b5b0a5a372b0522150) = box30328_28_gram718_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052605286a065a0b3a032a063708250531063b853b782b6a2b5a0b58073a6726572a3723172b0526052a8b087b086a0b3a0b2a082a072a032a0823071303120a8b7a2b5a0b571a5b0a58073a6726572a372b0526052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a0b5b0a5a372b0522150 box30328_28_gram718_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052605286a065a0b3a032a063708250531063b853b782b6a2b5a0b58073a6726572a3723172b0526052a8b087b086a0b3a0b2a082a072a032a0823071303120a8b7 box30328_28_gram718_run32_eq (box30328_28_gram718_run64_eq))

def box30328_28_gram718 : Tree 12 := .close 85 0x60526587876560738730652063b8867580736073805287b0b3a08730652063b882b660738253a3728052605286a065a0b3a032a063708250531063b853b782b6a2b5a0b58073a6726572a3723172b0526052a8b087b086a0b3a0b2a082a072a032a0823071303120a8b7a2b5a0b571a5b0a58073a6726572a372b0526052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a580736572a372b05287b0b2a072a032a0a0b5b0a5a372b0522150
private theorem box30328_28_gram718_checked : box30328_28_gram718.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram714_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram718_run (by decide +kernel)

def box30328_28_gram714 : Tree 12 := .split 8 0xb2a6a0b58073b3a7b0a787b5a0b5ba75 0 5 (152780222060810) box30328_28_gram715 box30328_28_gram718
private theorem box30328_28_gram714_checked : box30328_28_gram714.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram708_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram714_run box30328_28_gram714_left_eq box30328_28_gram714_right_eq box30328_28_gram715_checked box30328_28_gram718_checked

def box30328_28_gram708 : Tree 12 := .split 2 0x63723270 5 7 (-148820689048518) box30328_28_gram709 box30328_28_gram714
private theorem box30328_28_gram708_checked : box30328_28_gram708.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram707_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram708_run box30328_28_gram708_left_eq box30328_28_gram708_right_eq box30328_28_gram709_checked box30328_28_gram714_checked

private def box30328_28_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram707_right.bind (run row30328Orientation.signs 32 0x87608730763063b880b6b3768765867380736073652063b8b3768765607386a06370a850a8308730652063b880b6b376b0768073607363b8b37686a063b8b3768765807386a065a063708765a8738073a072605265a063b872a6b376b0a58765a6726572a372a072605286a065a06370327072a6a87360a2a6726572a3726372a0726052a85072a6a0738073a672657232707230))).map Grid.toRows)
private def box30328_28_gram719_run0 : Option (Grid 12) := box30328_28_gram719_run0Rows.map Grid.ofRows
private theorem box30328_28_gram719_run0_eq : (box30328_28_gram707_right.bind (run row30328Orientation.signs 32 0x87608730763063b880b6b3768765867380736073652063b8b3768765607386a06370a850a8308730652063b880b6b376b0768073607363b8b37686a063b8b3768765807386a065a063708765a8738073a072605265a063b872a6b376b0a58765a6726572a372a072605286a065a06370327072a6a87360a2a6726572a3726372a0726052a85072a6a0738073a672657232707230)) = box30328_28_gram719_run0 := by decide +kernel

private def box30328_28_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram719_run0.bind (run row30328Orientation.signs 32 0x87608730763063b880b6b3768765867380736073652063b8b3768765607386a06370a850a8308730652063b880b6b376b0768073607363b8b37686a063b8b3768765807386a065a063708765a8738073a0726052))).map Grid.toRows)
private def box30328_28_gram719_run32 : Option (Grid 12) := box30328_28_gram719_run32Rows.map Grid.ofRows
private theorem box30328_28_gram719_run32_eq : (box30328_28_gram719_run0.bind (run row30328Orientation.signs 32 0x87608730763063b880b6b3768765867380736073652063b8b3768765607386a06370a850a8308730652063b880b6b376b0768073607363b8b37686a063b8b3768765807386a065a063708765a8738073a0726052)) = box30328_28_gram719_run32 := by decide +kernel

private def box30328_28_gram719_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram719_run32.bind (run row30328Orientation.signs 10 0x87608730763063b880b6b3768765867380736073))).map Grid.toRows)
private def box30328_28_gram719_run64 : Option (Grid 12) := box30328_28_gram719_run64Rows.map Grid.ofRows
private theorem box30328_28_gram719_run64_eq : (box30328_28_gram719_run32.bind (run row30328Orientation.signs 10 0x87608730763063b880b6b3768765867380736073)) = box30328_28_gram719_run64 := by decide +kernel

private theorem box30328_28_gram719_run : box30328_28_gram707_right.bind (run row30328Orientation.signs 74 0x87608730763063b880b6b3768765867380736073652063b8b3768765607386a06370a850a8308730652063b880b6b376b0768073607363b8b37686a063b8b3768765807386a065a063708765a8738073a072605265a063b872a6b376b0a58765a6726572a372a072605286a065a06370327072a6a87360a2a6726572a3726372a0726052a85072a6a0738073a672657232707230) = box30328_28_gram719_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x87608730763063b880b6b3768765867380736073652063b8b3768765607386a06370a850a8308730652063b880b6b376b0768073607363b8b37686a063b8b3768765807386a065a063708765a8738073a072605265a063b872a6b376b0a58765a6726572a372a072605286a065a06370327072a6a87360a2a6726572a3726372a0726052a85072a6a0738073a672657232707230 box30328_28_gram719_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x87608730763063b880b6b3768765867380736073652063b8b3768765607386a06370a850a8308730652063b880b6b376b0768073607363b8b37686a063b8b3768765807386a065a063708765a8738073a0726052 box30328_28_gram719_run32_eq (box30328_28_gram719_run64_eq))

def box30328_28_gram719 : Tree 12 := .close 74 0x87608730763063b880b6b3768765867380736073652063b8b3768765607386a06370a850a8308730652063b880b6b376b0768073607363b8b37686a063b8b3768765807386a065a063708765a8738073a072605265a063b872a6b376b0a58765a6726572a372a072605286a065a06370327072a6a87360a2a6726572a3726372a0726052a85072a6a0738073a672657232707230
private theorem box30328_28_gram719_checked : box30328_28_gram719.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram707_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram719_run (by decide +kernel)

def box30328_28_gram707 : Tree 12 := .split 0 0x0 0 7 (141507325715165) box30328_28_gram708 box30328_28_gram719
theorem box30328_28_gram707_checked : box30328_28_gram707.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram685_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram707_run box30328_28_gram707_left_eq box30328_28_gram707_right_eq box30328_28_gram708_checked box30328_28_gram719_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
