module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_16_gram75_run0 : Option (Grid 12) := box30328_16_gram75_run0Rows.map Grid.ofRows
private theorem box30328_16_gram75_run0_eq : (box30328_16_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_16_gram75_run0 := by decide +kernel

private theorem box30328_16_gram75_run : box30328_16_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_16_gram75_run0 :=
  box30328_16_gram75_run0_eq

private def box30328_16_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram75_run0 0 0 0 5 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram75_left : Option (Grid 12) := box30328_16_gram75_leftRows.map Grid.ofRows
private theorem box30328_16_gram75_left_eq : splitChild? row30328Orientation.signs box30328_16_gram75_run0 0 0 0 5 (91492429629098) false = box30328_16_gram75_left := by decide +kernel

private def box30328_16_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram75_run0 0 0 0 5 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram75_right : Option (Grid 12) := box30328_16_gram75_rightRows.map Grid.ofRows
private theorem box30328_16_gram75_right_eq : splitChild? row30328Orientation.signs box30328_16_gram75_run0 0 0 0 5 (91492429629098) true = box30328_16_gram75_right := by decide +kernel

private def box30328_16_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram75_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_16_gram76_run0 : Option (Grid 12) := box30328_16_gram76_run0Rows.map Grid.ofRows
private theorem box30328_16_gram76_run0_eq : (box30328_16_gram75_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_16_gram76_run0 := by decide +kernel

private theorem box30328_16_gram76_run : box30328_16_gram75_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_16_gram76_run0 :=
  box30328_16_gram76_run0_eq

private def box30328_16_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram76_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram76_left : Option (Grid 12) := box30328_16_gram76_leftRows.map Grid.ofRows
private theorem box30328_16_gram76_left_eq : splitChild? row30328Orientation.signs box30328_16_gram76_run0 0 0 0 7 (137666693116435) false = box30328_16_gram76_left := by decide +kernel

private def box30328_16_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram76_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram76_right : Option (Grid 12) := box30328_16_gram76_rightRows.map Grid.ofRows
private theorem box30328_16_gram76_right_eq : splitChild? row30328Orientation.signs box30328_16_gram76_run0 0 0 0 7 (137666693116435) true = box30328_16_gram76_right := by decide +kernel

private def box30328_16_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram76_left.bind (run row30328Orientation.signs 21 0xa1b753a771a5a372a07272a03270a1b7a07272a07120a07272a071a5a07272a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_16_gram77_run0 : Option (Grid 12) := box30328_16_gram77_run0Rows.map Grid.ofRows
private theorem box30328_16_gram77_run0_eq : (box30328_16_gram76_left.bind (run row30328Orientation.signs 21 0xa1b753a771a5a372a07272a03270a1b7a07272a07120a07272a071a5a07272a0a07272a0a07272a0a072)) = box30328_16_gram77_run0 := by decide +kernel

private theorem box30328_16_gram77_run : box30328_16_gram76_left.bind (run row30328Orientation.signs 21 0xa1b753a771a5a372a07272a03270a1b7a07272a07120a07272a071a5a07272a0a07272a0a07272a0a072) = box30328_16_gram77_run0 :=
  box30328_16_gram77_run0_eq

private def box30328_16_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram77_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram77_left : Option (Grid 12) := box30328_16_gram77_leftRows.map Grid.ofRows
private theorem box30328_16_gram77_left_eq : splitChild? row30328Orientation.signs box30328_16_gram77_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram77_left := by decide +kernel

private def box30328_16_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram77_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram77_right : Option (Grid 12) := box30328_16_gram77_rightRows.map Grid.ofRows
private theorem box30328_16_gram77_right_eq : splitChild? row30328Orientation.signs box30328_16_gram77_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram77_right := by decide +kernel

private def box30328_16_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram77_left.bind (run row30328Orientation.signs 16 0x537075305320321053b731b7b3a5a372327053203120721071a5a1b771a5ba75))).map Grid.toRows)
private def box30328_16_gram78_run0 : Option (Grid 12) := box30328_16_gram78_run0Rows.map Grid.ofRows
private theorem box30328_16_gram78_run0_eq : (box30328_16_gram77_left.bind (run row30328Orientation.signs 16 0x537075305320321053b731b7b3a5a372327053203120721071a5a1b771a5ba75)) = box30328_16_gram78_run0 := by decide +kernel

private theorem box30328_16_gram78_run : box30328_16_gram77_left.bind (run row30328Orientation.signs 16 0x537075305320321053b731b7b3a5a372327053203120721071a5a1b771a5ba75) = box30328_16_gram78_run0 :=
  box30328_16_gram78_run0_eq

def box30328_16_gram78 : Tree 12 := .close 16 0x537075305320321053b731b7b3a5a372327053203120721071a5a1b771a5ba75
private theorem box30328_16_gram78_checked : box30328_16_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram77_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram78_run (by decide +kernel)

private def box30328_16_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram77_right.bind (run row30328Orientation.signs 14 0x75305320321053b731b7b3a7b3a571a5ba75a37272a0327053203120))).map Grid.toRows)
private def box30328_16_gram79_run0 : Option (Grid 12) := box30328_16_gram79_run0Rows.map Grid.ofRows
private theorem box30328_16_gram79_run0_eq : (box30328_16_gram77_right.bind (run row30328Orientation.signs 14 0x75305320321053b731b7b3a7b3a571a5ba75a37272a0327053203120)) = box30328_16_gram79_run0 := by decide +kernel

private theorem box30328_16_gram79_run : box30328_16_gram77_right.bind (run row30328Orientation.signs 14 0x75305320321053b731b7b3a7b3a571a5ba75a37272a0327053203120) = box30328_16_gram79_run0 :=
  box30328_16_gram79_run0_eq

def box30328_16_gram79 : Tree 12 := .close 14 0x75305320321053b731b7b3a7b3a571a5ba75a37272a0327053203120
private theorem box30328_16_gram79_checked : box30328_16_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram77_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram79_run (by decide +kernel)

def box30328_16_gram77 : Tree 12 := .split 21 0xa1b753a771a5a372a07272a03270a1b7a07272a07120a07272a071a5a07272a0a07272a0a07272a0a072 5 7 (-142113432226200) box30328_16_gram78 box30328_16_gram79
private theorem box30328_16_gram77_checked : box30328_16_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram76_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram77_run box30328_16_gram77_left_eq box30328_16_gram77_right_eq box30328_16_gram78_checked box30328_16_gram79_checked

private def box30328_16_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram76_right.bind (run row30328Orientation.signs 32 0x70636372607232707260762063b8b3a56073a372607272a0865032506520532063b853b7b3a56073805386503250532063b853b7b3a580536572a372a072607272a0637032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230))).map Grid.toRows)
private def box30328_16_gram80_run0 : Option (Grid 12) := box30328_16_gram80_run0Rows.map Grid.ofRows
private theorem box30328_16_gram80_run0_eq : (box30328_16_gram76_right.bind (run row30328Orientation.signs 32 0x70636372607232707260762063b8b3a56073a372607272a0865032506520532063b853b7b3a56073805386503250532063b853b7b3a580536572a372a072607272a0637032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230)) = box30328_16_gram80_run0 := by decide +kernel

private def box30328_16_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram80_run0.bind (run row30328Orientation.signs 29 0x70636372607232707260762063b8b3a56073a372607272a0865032506520532063b853b7b3a56073805386503250532063b853b7b3a580536572))).map Grid.toRows)
private def box30328_16_gram80_run32 : Option (Grid 12) := box30328_16_gram80_run32Rows.map Grid.ofRows
private theorem box30328_16_gram80_run32_eq : (box30328_16_gram80_run0.bind (run row30328Orientation.signs 29 0x70636372607232707260762063b8b3a56073a372607272a0865032506520532063b853b7b3a56073805386503250532063b853b7b3a580536572)) = box30328_16_gram80_run32 := by decide +kernel

private theorem box30328_16_gram80_run : box30328_16_gram76_right.bind (run row30328Orientation.signs 61 0x70636372607232707260762063b8b3a56073a372607272a0865032506520532063b853b7b3a56073805386503250532063b853b7b3a580536572a372a072607272a0637032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230) = box30328_16_gram80_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x70636372607232707260762063b8b3a56073a372607272a0865032506520532063b853b7b3a56073805386503250532063b853b7b3a580536572a372a072607272a0637032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230 box30328_16_gram80_run0_eq (box30328_16_gram80_run32_eq)

def box30328_16_gram80 : Tree 12 := .close 61 0x70636372607232707260762063b8b3a56073a372607272a0865032506520532063b853b7b3a56073805386503250532063b853b7b3a580536572a372a072607272a0637032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a0a07272a6a073a672637232707230
private theorem box30328_16_gram80_checked : box30328_16_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram76_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram80_run (by decide +kernel)

def box30328_16_gram76 : Tree 12 := .split 1 0x2150 0 7 (137666693116435) box30328_16_gram77 box30328_16_gram80
private theorem box30328_16_gram76_checked : box30328_16_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram75_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram76_run box30328_16_gram76_left_eq box30328_16_gram76_right_eq box30328_16_gram77_checked box30328_16_gram80_checked

private def box30328_16_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram75_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_16_gram81_run0 : Option (Grid 12) := box30328_16_gram81_run0Rows.map Grid.ofRows
private theorem box30328_16_gram81_run0_eq : (box30328_16_gram75_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_16_gram81_run0 := by decide +kernel

private theorem box30328_16_gram81_run : box30328_16_gram75_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_16_gram81_run0 :=
  box30328_16_gram81_run0_eq

private def box30328_16_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram81_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram81_left : Option (Grid 12) := box30328_16_gram81_leftRows.map Grid.ofRows
private theorem box30328_16_gram81_left_eq : splitChild? row30328Orientation.signs box30328_16_gram81_run0 0 0 0 7 (137666693116435) false = box30328_16_gram81_left := by decide +kernel

private def box30328_16_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram81_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram81_right : Option (Grid 12) := box30328_16_gram81_rightRows.map Grid.ofRows
private theorem box30328_16_gram81_right_eq : splitChild? row30328Orientation.signs box30328_16_gram81_run0 0 0 0 7 (137666693116435) true = box30328_16_gram81_right := by decide +kernel

private def box30328_16_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram81_left.bind (run row30328Orientation.signs 15 0xa07272a0a07272a0a07272a0a1b771a5a07272a0a1b7a07272a0a0727120))).map Grid.toRows)
private def box30328_16_gram82_run0 : Option (Grid 12) := box30328_16_gram82_run0Rows.map Grid.ofRows
private theorem box30328_16_gram82_run0_eq : (box30328_16_gram81_left.bind (run row30328Orientation.signs 15 0xa07272a0a07272a0a07272a0a1b771a5a07272a0a1b7a07272a0a0727120)) = box30328_16_gram82_run0 := by decide +kernel

private theorem box30328_16_gram82_run : box30328_16_gram81_left.bind (run row30328Orientation.signs 15 0xa07272a0a07272a0a07272a0a1b771a5a07272a0a1b7a07272a0a0727120) = box30328_16_gram82_run0 :=
  box30328_16_gram82_run0_eq

private def box30328_16_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram82_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram82_left : Option (Grid 12) := box30328_16_gram82_leftRows.map Grid.ofRows
private theorem box30328_16_gram82_left_eq : splitChild? row30328Orientation.signs box30328_16_gram82_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram82_left := by decide +kernel

private def box30328_16_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram82_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram82_right : Option (Grid 12) := box30328_16_gram82_rightRows.map Grid.ofRows
private theorem box30328_16_gram82_right_eq : splitChild? row30328Orientation.signs box30328_16_gram82_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram82_right := by decide +kernel

private def box30328_16_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram82_left.bind (run row30328Orientation.signs 4 0x71a5a1b771a5ba75))).map Grid.toRows)
private def box30328_16_gram83_run0 : Option (Grid 12) := box30328_16_gram83_run0Rows.map Grid.ofRows
private theorem box30328_16_gram83_run0_eq : (box30328_16_gram82_left.bind (run row30328Orientation.signs 4 0x71a5a1b771a5ba75)) = box30328_16_gram83_run0 := by decide +kernel

private theorem box30328_16_gram83_run : box30328_16_gram82_left.bind (run row30328Orientation.signs 4 0x71a5a1b771a5ba75) = box30328_16_gram83_run0 :=
  box30328_16_gram83_run0_eq

private def box30328_16_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram83_run0 0 0 0 5 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram83_left : Option (Grid 12) := box30328_16_gram83_leftRows.map Grid.ofRows
private theorem box30328_16_gram83_left_eq : splitChild? row30328Orientation.signs box30328_16_gram83_run0 0 0 0 5 (103035995500932) false = box30328_16_gram83_left := by decide +kernel

private def box30328_16_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram83_run0 0 0 0 5 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram83_right : Option (Grid 12) := box30328_16_gram83_rightRows.map Grid.ofRows
private theorem box30328_16_gram83_right_eq : splitChild? row30328Orientation.signs box30328_16_gram83_run0 0 0 0 5 (103035995500932) true = box30328_16_gram83_right := by decide +kernel

private def box30328_16_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram83_left.bind (run row30328Orientation.signs 32 0xb08780b68675b075b0735073875370536072b352b052b271537053207210321053b731b7b3a571a5a372327053207210a1b753a771a5a372a1723270712072102150))).map Grid.toRows)
private def box30328_16_gram84_run0 : Option (Grid 12) := box30328_16_gram84_run0Rows.map Grid.ofRows
private theorem box30328_16_gram84_run0_eq : (box30328_16_gram83_left.bind (run row30328Orientation.signs 32 0xb08780b68675b075b0735073875370536072b352b052b271537053207210321053b731b7b3a571a5a372327053207210a1b753a771a5a372a1723270712072102150)) = box30328_16_gram84_run0 := by decide +kernel

private def box30328_16_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram84_run0.bind (run row30328Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30328_16_gram84_run32 : Option (Grid 12) := box30328_16_gram84_run32Rows.map Grid.ofRows
private theorem box30328_16_gram84_run32_eq : (box30328_16_gram84_run0.bind (run row30328Orientation.signs 1 0xb087)) = box30328_16_gram84_run32 := by decide +kernel

private theorem box30328_16_gram84_run : box30328_16_gram83_left.bind (run row30328Orientation.signs 33 0xb08780b68675b075b0735073875370536072b352b052b271537053207210321053b731b7b3a571a5a372327053207210a1b753a771a5a372a1723270712072102150) = box30328_16_gram84_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xb08780b68675b075b0735073875370536072b352b052b271537053207210321053b731b7b3a571a5a372327053207210a1b753a771a5a372a1723270712072102150 box30328_16_gram84_run0_eq (box30328_16_gram84_run32_eq)

def box30328_16_gram84 : Tree 12 := .close 33 0xb08780b68675b075b0735073875370536072b352b052b271537053207210321053b731b7b3a571a5a372327053207210a1b753a771a5a372a1723270712072102150
private theorem box30328_16_gram84_checked : box30328_16_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram83_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram84_run (by decide +kernel)

private def box30328_16_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram83_right.bind (run row30328Orientation.signs 32 0x836286526352853282306520321063b860b8658782b68675b073807387538053657231505320b210321053b731b7b3a571a5a175b073a372b3a05320321053a771a5b073b3a2a372a1723172a0726072b052b2713270721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_16_gram85_run0 : Option (Grid 12) := box30328_16_gram85_run0Rows.map Grid.ofRows
private theorem box30328_16_gram85_run0_eq : (box30328_16_gram83_right.bind (run row30328Orientation.signs 32 0x836286526352853282306520321063b860b8658782b68675b073807387538053657231505320b210321053b731b7b3a571a5a175b073a372b3a05320321053a771a5b073b3a2a372a1723172a0726072b052b2713270721071a5a1b7712031202150)) = box30328_16_gram85_run0 := by decide +kernel

private def box30328_16_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram85_run0.bind (run row30328Orientation.signs 17 0x836286526352853282306520321063b860b8658782b68675b0738073875380536572))).map Grid.toRows)
private def box30328_16_gram85_run32 : Option (Grid 12) := box30328_16_gram85_run32Rows.map Grid.ofRows
private theorem box30328_16_gram85_run32_eq : (box30328_16_gram85_run0.bind (run row30328Orientation.signs 17 0x836286526352853282306520321063b860b8658782b68675b0738073875380536572)) = box30328_16_gram85_run32 := by decide +kernel

private theorem box30328_16_gram85_run : box30328_16_gram83_right.bind (run row30328Orientation.signs 49 0x836286526352853282306520321063b860b8658782b68675b073807387538053657231505320b210321053b731b7b3a571a5a175b073a372b3a05320321053a771a5b073b3a2a372a1723172a0726072b052b2713270721071a5a1b7712031202150) = box30328_16_gram85_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x836286526352853282306520321063b860b8658782b68675b073807387538053657231505320b210321053b731b7b3a571a5a175b073a372b3a05320321053a771a5b073b3a2a372a1723172a0726072b052b2713270721071a5a1b7712031202150 box30328_16_gram85_run0_eq (box30328_16_gram85_run32_eq)

def box30328_16_gram85 : Tree 12 := .close 49 0x836286526352853282306520321063b860b8658782b68675b073807387538053657231505320b210321053b731b7b3a571a5a175b073a372b3a05320321053a771a5b073b3a2a372a1723172a0726072b052b2713270721071a5a1b7712031202150
private theorem box30328_16_gram85_checked : box30328_16_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram83_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram85_run (by decide +kernel)

def box30328_16_gram83 : Tree 12 := .split 4 0x71a5a1b771a5ba75 0 5 (103035995500932) box30328_16_gram84 box30328_16_gram85
private theorem box30328_16_gram83_checked : box30328_16_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram83_run box30328_16_gram83_left_eq box30328_16_gram83_right_eq box30328_16_gram84_checked box30328_16_gram85_checked

private def box30328_16_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram82_right.bind (run row30328Orientation.signs 22 0x537075305320321053b731b7b3a5a37232705320721053a7b1a571a5a175a3723270a1b7b3a771a5ba7572a0))).map Grid.toRows)
private def box30328_16_gram86_run0 : Option (Grid 12) := box30328_16_gram86_run0Rows.map Grid.ofRows
private theorem box30328_16_gram86_run0_eq : (box30328_16_gram82_right.bind (run row30328Orientation.signs 22 0x537075305320321053b731b7b3a5a37232705320721053a7b1a571a5a175a3723270a1b7b3a771a5ba7572a0)) = box30328_16_gram86_run0 := by decide +kernel

private theorem box30328_16_gram86_run : box30328_16_gram82_right.bind (run row30328Orientation.signs 22 0x537075305320321053b731b7b3a5a37232705320721053a7b1a571a5a175a3723270a1b7b3a771a5ba7572a0) = box30328_16_gram86_run0 :=
  box30328_16_gram86_run0_eq

def box30328_16_gram86 : Tree 12 := .close 22 0x537075305320321053b731b7b3a5a37232705320721053a7b1a571a5a175a3723270a1b7b3a771a5ba7572a0
private theorem box30328_16_gram86_checked : box30328_16_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram86_run (by decide +kernel)

def box30328_16_gram82 : Tree 12 := .split 15 0xa07272a0a07272a0a07272a0a1b771a5a07272a0a1b7a07272a0a0727120 5 7 (-142113432226200) box30328_16_gram83 box30328_16_gram86
private theorem box30328_16_gram82_checked : box30328_16_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram82_run box30328_16_gram82_left_eq box30328_16_gram82_right_eq box30328_16_gram83_checked box30328_16_gram86_checked

private def box30328_16_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram81_right.bind (run row30328Orientation.signs 28 0xa072607272a03270a07272a06572a07272a0a07272a0a07272a0a07272a0712053a7a372a07272a06372a07272a03270a0738073a0727230))).map Grid.toRows)
private def box30328_16_gram87_run0 : Option (Grid 12) := box30328_16_gram87_run0Rows.map Grid.ofRows
private theorem box30328_16_gram87_run0_eq : (box30328_16_gram81_right.bind (run row30328Orientation.signs 28 0xa072607272a03270a07272a06572a07272a0a07272a0a07272a0a07272a0712053a7a372a07272a06372a07272a03270a0738073a0727230)) = box30328_16_gram87_run0 := by decide +kernel

private theorem box30328_16_gram87_run : box30328_16_gram81_right.bind (run row30328Orientation.signs 28 0xa072607272a03270a07272a06572a07272a0a07272a0a07272a0a07272a0712053a7a372a07272a06372a07272a03270a0738073a0727230) = box30328_16_gram87_run0 :=
  box30328_16_gram87_run0_eq

private def box30328_16_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram87_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram87_left : Option (Grid 12) := box30328_16_gram87_leftRows.map Grid.ofRows
private theorem box30328_16_gram87_left_eq : splitChild? row30328Orientation.signs box30328_16_gram87_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram87_left := by decide +kernel

private def box30328_16_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram87_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram87_right : Option (Grid 12) := box30328_16_gram87_rightRows.map Grid.ofRows
private theorem box30328_16_gram87_right_eq : splitChild? row30328Orientation.signs box30328_16_gram87_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram87_right := by decide +kernel

private def box30328_16_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram87_left.bind (run row30328Orientation.signs 22 0x7620607363b8b3a063708650652060738053b0525320b21063b853b7b073b3a2a3728650b2a7b0a7ba756572))).map Grid.toRows)
private def box30328_16_gram88_run0 : Option (Grid 12) := box30328_16_gram88_run0Rows.map Grid.ofRows
private theorem box30328_16_gram88_run0_eq : (box30328_16_gram87_left.bind (run row30328Orientation.signs 22 0x7620607363b8b3a063708650652060738053b0525320b21063b853b7b073b3a2a3728650b2a7b0a7ba756572)) = box30328_16_gram88_run0 := by decide +kernel

private theorem box30328_16_gram88_run : box30328_16_gram87_left.bind (run row30328Orientation.signs 22 0x7620607363b8b3a063708650652060738053b0525320b21063b853b7b073b3a2a3728650b2a7b0a7ba756572) = box30328_16_gram88_run0 :=
  box30328_16_gram88_run0_eq

def box30328_16_gram88 : Tree 12 := .close 22 0x7620607363b8b3a063708650652060738053b0525320b21063b853b7b073b3a2a3728650b2a7b0a7ba756572
private theorem box30328_16_gram88_checked : box30328_16_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram87_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram88_run (by decide +kernel)

private def box30328_16_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram87_right.bind (run row30328Orientation.signs 30 0x32a7728682767685867587656583726387538653825363726532325082305320321063b8a3b753b731b765a7b3a7b3a571a5ba75a37286505320a120))).map Grid.toRows)
private def box30328_16_gram89_run0 : Option (Grid 12) := box30328_16_gram89_run0Rows.map Grid.ofRows
private theorem box30328_16_gram89_run0_eq : (box30328_16_gram87_right.bind (run row30328Orientation.signs 30 0x32a7728682767685867587656583726387538653825363726532325082305320321063b8a3b753b731b765a7b3a7b3a571a5ba75a37286505320a120)) = box30328_16_gram89_run0 := by decide +kernel

private theorem box30328_16_gram89_run : box30328_16_gram87_right.bind (run row30328Orientation.signs 30 0x32a7728682767685867587656583726387538653825363726532325082305320321063b8a3b753b731b765a7b3a7b3a571a5ba75a37286505320a120) = box30328_16_gram89_run0 :=
  box30328_16_gram89_run0_eq

def box30328_16_gram89 : Tree 12 := .close 30 0x32a7728682767685867587656583726387538653825363726532325082305320321063b8a3b753b731b765a7b3a7b3a571a5ba75a37286505320a120
private theorem box30328_16_gram89_checked : box30328_16_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram87_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram89_run (by decide +kernel)

def box30328_16_gram87 : Tree 12 := .split 28 0xa072607272a03270a07272a06572a07272a0a07272a0a07272a0a07272a0712053a7a372a07272a06372a07272a03270a0738073a0727230 5 7 (-142113432226200) box30328_16_gram88 box30328_16_gram89
private theorem box30328_16_gram87_checked : box30328_16_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram87_run box30328_16_gram87_left_eq box30328_16_gram87_right_eq box30328_16_gram88_checked box30328_16_gram89_checked

def box30328_16_gram81 : Tree 12 := .split 2 0x31202150 0 7 (137666693116435) box30328_16_gram82 box30328_16_gram87
private theorem box30328_16_gram81_checked : box30328_16_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram75_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram81_run box30328_16_gram81_left_eq box30328_16_gram81_right_eq box30328_16_gram82_checked box30328_16_gram87_checked

def box30328_16_gram75 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (91492429629098) box30328_16_gram76 box30328_16_gram81
theorem box30328_16_gram75_checked : box30328_16_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram59_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram75_run box30328_16_gram75_left_eq box30328_16_gram75_right_eq box30328_16_gram76_checked box30328_16_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
